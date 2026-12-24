/**
 * Isolated MJR job indexing pilot. Never routes production traffic.
 * Live publishing deliberately locked in this version.
 */
const HOST = 'https://jobs.mediajobsreport.com';
const ROOT = HOST + '/sitemap.xml';
const STATE_KEY = 'pilot-v1';
const MAX = 150; // below Google's default 200/day; reserve headroom
const MAX_CHECKS = 8; // bounded outbound requests and HTML parsing
const LIVE_BUILD_APPROVED = false;
const jobPattern = /^https:\/\/jobs\.mediajobsreport\.com\/jobs\/\d+-[a-z0-9][a-z0-9-]*$/i;
const mapPattern = /^https:\/\/jobs\.mediajobsreport\.com\/sitemap-jobs-\d+\.xml$/;
const safeURL = u => jobPattern.test(u);
const unescapeXML = s => s.trim().replace(/&amp;/g,'&').replace(/&lt;/g,'<').replace(/&gt;/g,'>').replace(/&quot;/g,'"').replace(/&apos;/g,"'");
function tag(xml, name) {
  const m = xml.match(new RegExp('<'+name+'(?:\\s[^>]*)?>([\\s\\S]*?)<\\/'+name+'>','i'));
  return m ? unescapeXML(m[1]) : '';
}
function blocks(xml, name) {
  return Array.from(xml.matchAll(new RegExp('<'+name+'(?:\\s[^>]*)?>[\\s\\S]*?<\\/'+name+'>','gi')), m=>m[0]);
}
function validXml(xml, root) {
  if (/<!DOCTYPE|<!ENTITY/i.test(xml) || !new RegExp('<'+root+'(?:\\s|>)','i').test(xml) ||
      !new RegExp('</'+root+'>\\s*$','i').test(xml)) throw Error('invalid sitemap XML');
}
export function parseIndex(xml) {
  validXml(xml, 'sitemapindex');
  const entries=blocks(xml,'sitemap').map(b=>tag(b,'loc')).filter(u=>mapPattern.test(u));
  if(!entries.length || entries.length>15 || new Set(entries).size!==entries.length) throw Error('unexpected job sitemap set');
  return entries.sort((a,b)=>Number(a.match(/(\d+)\.xml$/)[1])-Number(b.match(/(\d+)\.xml$/)[1]));
}
export function parseJobs(xml) {
  validXml(xml,'urlset');
  const urls = blocks(xml,'url');
  if (!urls.length || urls.length>50000) throw Error('empty/oversized job sitemap');
  const jobs = {};
  for (const block of urls) {
    const url=tag(block,'loc'), changed=tag(block,'lastmod');
    if (!safeURL(url) || Object.hasOwn(jobs,url)) throw Error('invalid or duplicate job URL');
    jobs[url] = /^\d{4}-\d{2}-\d{2}(?:T[^<>]+)?$/.test(changed) ? changed : '';
  }
  return jobs;
}
async function getText(fetcher,url,limit) {
  const res=await fetcher(url,{redirect:'manual',headers:{'User-Agent':'MJR-Indexing-Pilot/1.0 (sitemap audit)'}});
  if (!res.ok || res.status!==200) throw Error('fetch failed: '+res.status);
  const declared=Number(res.headers.get('content-length')||0);
  if(declared>limit) throw Error('response too large');
  const txt=await res.text();
  if(txt.length>limit) throw Error('response too large');
  return txt;
}
export async function scan(fetcher=fetch) {
  const maps=parseIndex(await getText(fetcher,ROOT,2_000_000));
  const jobs={};
  for(const url of maps) {
    const part=parseJobs(await getText(fetcher,url,5_000_000));
    for(const [key,value] of Object.entries(part)) {
      if(Object.hasOwn(jobs,key)) throw Error('cross-sitemap duplicate');
      jobs[key]=value;
    }
  }
  return jobs;
}
function jobSchema(html) {
  let found=[];
  const walk= v => {
    if(!v||typeof v!=='object') return;
    if(Array.isArray(v)){v.forEach(walk);return;}
    if(v['@type']==='JobPosting'||(Array.isArray(v['@type'])&&v['@type'].includes('JobPosting'))) found.push(v);
    if(v['@graph'])walk(v['@graph']);
  };
  for(const m of html.matchAll(/<script\b([^>]*type\s*=\s*["']application\/ld\+json["'][^>]*)>([\s\S]*?)<\/script>/gi)){
    try{walk(JSON.parse(m[2]));}catch{}
  }
  return found;
}
function attr(tag, name) {
  const m=tag.match(new RegExp('\\b'+name+'\\s*=\\s*(?:"([^"]*)"|\'([^\']*)\'|([^\\s>]+))','i'));
  return m ? (m[1]??m[2]??m[3]) : '';
}
export function eligible(html, headers, url, now=Date.now()) {
  if (!safeURL(url)) return 'wrong-host';
  if (/\bnoindex\b/i.test(headers.get('x-robots-tag')||'')) return 'noindex-header';
  for(const m of html.matchAll(/<meta\b[^>]*>/gi)){
    if(/^(robots|googlebot)$/i.test(attr(m[0],'name')) && /\bnoindex\b/i.test(attr(m[0],'content'))) return 'noindex-meta';
  }
  const canon=[...html.matchAll(/<link\b[^>]*>/gi)].filter(m=>attr(m[0],'rel').toLowerCase()==='canonical');
  if(canon.length!==1 || attr(canon[0][0],'href')!==url) return 'canonical-mismatch-or-missing';
  const list=jobSchema(html);
  if(list.length!==1) return 'missing-or-multiple-job-schema';
  const j=list[0];
  if(!j.title||!j.description||!j.datePosted||!j.hiringOrganization?.name||
      !(j.jobLocation||j.jobLocationType==='TELECOMMUTE')) return 'incomplete-job-schema';
  if(!Number.isFinite(Date.parse(j.datePosted))||Date.parse(j.datePosted)>now) return 'invalid-datePosted';
  if(j.validThrough && (!Number.isFinite(Date.parse(j.validThrough))||Date.parse(j.validThrough)<=now)) return 'expired-or-invalid-date';
  if(j.jobLocationType==='TELECOMMUTE' && !j.applicantLocationRequirements) return 'remote-location-missing';
  if(j.applicantLocationRequirements) {
    const locs=Array.isArray(j.applicantLocationRequirements)?j.applicantLocationRequirements:[j.applicantLocationRequirements];
    if(!locs.length||locs.some(x=>!x||typeof x!=='object'||!['Country','State','AdministrativeArea'].includes(x['@type'])||!x.name))return 'remote-location-invalid';
  }
  return 'eligible';
}
export async function check(fetcher,url,type,now) {
  if(!safeURL(url)) return 'wrong-host';
  try {
    const res=await fetcher(url,{redirect:'manual'});
    if(type==='URL_DELETED')return [404,410].includes(res.status)?'eligible':'removal-not-confirmed';
    if(res.status!==200)return 'http-'+res.status;
    if(Number(res.headers.get('content-length')||0)>2_000_000)return 'page-too-large';
    const html=await res.text();
    if(html.length>2_000_000)return 'page-too-large';
    return eligible(html,res.headers,url,now);
  }catch{return 'network-error';}
}
export function newState(){return {version:1,baseline:null,missing:{},queue:{},observations:[],day:null,attempted:0,paused:false};}
function add(state,url,type,revision,priority,now) {
  const old=state.queue[url];
  if(old?.type===type && old?.revision===revision) return;
  state.queue[url]={url,type,revision,priority,queuedAt:now,checkedAt:0,result:'pending'};
}
export function reconcile(state,current,now=Date.now(),backlog=[]) {
  if(state.version!==1)throw Error('unknown state version');
  if(state.baseline && Object.keys(current).length < Object.keys(state.baseline).length*0.8)throw Error('sitemap dropped over 20%; no changes accepted');
  const prior=state.baseline;
  for(const [url,revision] of Object.entries(current)){
    if(!safeURL(url))throw Error('untrusted URL');
    delete state.missing[url];
    if(state.queue[url]?.type==='URL_DELETED')delete state.queue[url];
    if(prior && !Object.hasOwn(prior,url))add(state,url,'URL_UPDATED',revision,3,now);
    else if(prior && revision && revision!==prior[url])add(state,url,'URL_UPDATED',revision,2,now);
  }
  // Track missing URLs separately until a second complete scan confirms absence.
  if(prior) for(const [url,rev] of Object.entries(prior)){
    if(!Object.hasOwn(current,url)){
      if(state.queue[url]?.type==='URL_UPDATED')delete state.queue[url];
      state.missing[url] ??= {count:0,revision:rev,first:now};
    }
  }
  for(const [url,v] of Object.entries(state.missing)){
    if(Object.hasOwn(current,url))continue;
    v.count++;
    if(v.count>=2 && now-v.first>=20*60*1000)add(state,url,'URL_DELETED',v.revision,4,now);
  }
  for(const url of backlog){
    if(safeURL(url)&&Object.hasOwn(current,url)&&!state.queue[url])add(state,url,'URL_UPDATED',current[url],1,now);
  }
  state.baseline=current;
  return state;
}
function pacificDay(now){return new Intl.DateTimeFormat('en-CA',{timeZone:'America/Los_Angeles',year:'numeric',month:'2-digit',day:'2-digit'}).format(new Date(now));}
export async function runPilot(env,fetcher=fetch,now=Date.now()) {
  if(!env.STATE)throw Error('missing isolated STATE KV binding');
  if(env.PAUSED==='true')return {mode:'paused'};
  if(env.LIVE==='true'||LIVE_BUILD_APPROVED)throw Error('live publishing locked in pilot build');
  const raw=await env.STATE.get(STATE_KEY);
  const state=raw ? JSON.parse(raw):newState();
  if(state.paused)return {mode:'paused'};
  if(state.day!==pacificDay(now)){state.day=pacificDay(now);state.attempted=0;}
  const current=await scan(fetcher);
  const backlog=(env.BACKLOG_URLS||'').split(/\s+/).filter(Boolean);
  reconcile(state,current,now,backlog);
  const eligibleCandidates=Object.values(state.queue).filter(x=>x.checkedAt===0||now-x.checkedAt>=24*3600_000)
    .sort((a,b)=>b.priority-a.priority||a.queuedAt-b.queuedAt||a.url.localeCompare(b.url));
  const attempted=Math.min(MAX_CHECKS,MAX-state.attempted,eligibleCandidates.length);
  const results=[];
  for(const item of eligibleCandidates.slice(0,Math.max(0,attempted))){
    const result=await check(fetcher,item.url,item.type,now);
    item.checkedAt=now;item.result=result;
    state.attempted++; // simulation budget only, never a Google API request
    const event={at:new Date(now).toISOString(),url:item.url,type:item.type,result,mode:'dry-run'};
    results.push(event);state.observations.push(event);
  }
  state.observations=state.observations.slice(-500);
  await env.STATE.put(STATE_KEY,JSON.stringify(state));
  const report={mode:'dry-run',liveSubmissions:0,active:Object.keys(current).length,queued:Object.keys(state.queue).length,simulatedAttemptsToday:state.attempted,cap:MAX,results};
  console.log(JSON.stringify(report));return report;
}
export default {
  async scheduled(_event,env,ctx){ctx.waitUntil(runPilot(env));},
  async fetch(){return new Response('MJR jobs indexing pilot: no public operations',{status:404});}
};

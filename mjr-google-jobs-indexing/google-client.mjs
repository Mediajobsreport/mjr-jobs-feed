// Standalone Google client for the isolated indexing pilot.
// Deployment cannot publish: worker.mjs does not import this module and
// production publishing remains hard-locked pending a separate approval.
const TOKEN_URL='https://oauth2.googleapis.com/token';
const API='https://indexing.googleapis.com/v3/urlNotifications';
const SCOPE='https://www.googleapis.com/auth/indexing';
const SAFE=/^https:\/\/jobs\.mediajobsreport\.com\/jobs\/\d+-[a-z0-9][a-z0-9-]*$/i;
const encoder=new TextEncoder();
function b64url(bytes){return btoa(String.fromCharCode(...bytes)).replace(/=/g,'').replace(/\+/g,'-').replace(/\//g,'_');}
function encoded(value){return b64url(encoder.encode(JSON.stringify(value)));}
function assertJob(url,type){if(!SAFE.test(url)||!['URL_UPDATED','URL_DELETED'].includes(type))throw Error('rejected notification URL or type');}
export async function assertion(account,now=Date.now()){
 if(!account||account.type!=='service_account'||!/^[-a-z0-9_.]+@[-a-z0-9.]+\.iam\.gserviceaccount\.com$/i.test(account.client_email||'')||typeof account.private_key!=='string')throw Error('invalid service account');
 const match=account.private_key.match(/^-----BEGIN PRIVATE KEY-----\s+([A-Za-z0-9+/=\s]+)-----END PRIVATE KEY-----\s*$/);
 if(!match)throw Error('invalid service account key format');
 const raw=Uint8Array.from(atob(match[1].replace(/\s/g,'')),c=>c.charCodeAt(0));
 const key=await crypto.subtle.importKey('pkcs8',raw,{name:'RSASSA-PKCS1-v1_5',hash:'SHA-256'},false,['sign']);
 const iat=Math.floor(now/1000);
 const payload={iss:account.client_email,scope:SCOPE,aud:TOKEN_URL,iat,exp:iat+3600};
 const unsigned=encoded({alg:'RS256',typ:'JWT'})+'.'+encoded(payload);
 const sig=await crypto.subtle.sign('RSASSA-PKCS1-v1_5',key,encoder.encode(unsigned));
 return unsigned+'.'+b64url(new Uint8Array(sig));
}
export function makeGoogleClient(account,transport=fetch,{now=()=>Date.now(),allowMockPublish=false}={}){
 let cached=null;
 async function token(){
  if(cached && now()<cached.expires)return cached.value;
  const jwt=await assertion(account,now());
  const response=await transport(TOKEN_URL,{method:'POST',redirect:'error',
   headers:{'content-type':'application/x-www-form-urlencoded'},
   body:new URLSearchParams({grant_type:'urn:ietf:params:oauth:grant-type:jwt-bearer',assertion:jwt})});
  if(!response.ok)throw Error('Google token endpoint HTTP '+response.status);
  const data=await response.json();
  if(typeof data.access_token!=='string'||!data.access_token||String(data.token_type).toLowerCase()!=='bearer'||!Number.isFinite(Number(data.expires_in))||Number(data.expires_in)<=60)throw Error('invalid Google token response');
  cached={value:data.access_token,expires:now()+(Math.min(3600,Number(data.expires_in))-60)*1000};
  return cached.value;
 }
 async function metadata(url){
  assertJob(url,'URL_UPDATED');
  const res=await transport(API+'/metadata?'+new URLSearchParams({url}),{redirect:'error',headers:{authorization:'Bearer '+await token()}});
  if(!res.ok)throw Error('Google metadata HTTP '+res.status);
  const data=await res.json();
  return {url,latestUpdate:data.latestUpdate?.notifyTime??null,latestRemoval:data.latestRemove?.notifyTime??null};
 }
 // This path is for isolated mocked tests only, not wired into a Worker.
 async function publishMock(url,type){
  assertJob(url,type);
  if(!allowMockPublish||transport===fetch)throw Error('live publish locked');
  const res=await transport(API+':publish',{method:'POST',redirect:'error',headers:{authorization:'Bearer '+await token(),'content-type':'application/json'},body:JSON.stringify({url,type})});
  if(!res.ok)return {accepted:false,status:res.status,ambiguous:res.status>=500};
  return {accepted:true,status:res.status};
 }
 return Object.freeze({metadata,publishMock});
}

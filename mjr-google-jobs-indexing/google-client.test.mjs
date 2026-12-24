import test from 'node:test';
import assert from 'node:assert/strict';
import {generateKeyPairSync,createPublicKey,verify} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {DatabaseSync} from 'node:sqlite';
import {assertion,makeGoogleClient} from './google-client.mjs';
import {CLAIM_SQL,claimArgs,pacificDay} from './ledger.mjs';
const {privateKey,publicKey}=generateKeyPairSync('rsa',{modulusLength:2048});
const account={type:'service_account',client_email:'pilot@example-project.iam.gserviceaccount.com',private_key:privateKey.export({type:'pkcs8',format:'pem'})};
const now=Date.parse('2026-12-23T15:00:00Z');
const job=n=>'https://jobs.mediajobsreport.com/jobs/'+n+'-test';
const decode=s=>JSON.parse(Buffer.from(s,'base64url').toString());
test('JWT cryptographically verifies with correct Google audience and scope',async()=>{
 const [head,body,sig]=(await assertion(account,now)).split('.');
 assert.equal(decode(head).alg,'RS256');assert.equal(decode(body).aud,'https://oauth2.googleapis.com/token');
 assert.equal(decode(body).scope,'https://www.googleapis.com/auth/indexing');
 assert.equal(decode(body).exp-decode(body).iat,3600);
 assert.ok(verify('RSA-SHA256',Buffer.from(head+'.'+body),publicKey,Buffer.from(sig,'base64url')));
});
test('malformed account safely rejected',async()=>assert.rejects(assertion({...account,client_email:'fake@example.com'},now),/invalid service account/));
test('fake token cached, metadata only returns selected notification timestamps',async()=>{
 let calls=[];const mock=async(url,opts)=>{calls.push([url,opts]);return new Response(JSON.stringify(url.includes('oauth2')?{access_token:'test-only-fake',token_type:'Bearer',expires_in:3600}:{latestUpdate:{notifyTime:'2026-12-23T00:00:00Z'}}));};
 const c=makeGoogleClient(account,mock,{now:()=>now});
 assert.equal((await c.metadata(job(1))).latestUpdate,'2026-12-23T00:00:00Z');await c.metadata(job(2));
 assert.equal(calls.filter(([u])=>u.includes('oauth2')).length,1);
 assert.equal(calls[1][1].headers.authorization,'Bearer test-only-fake');
});
test('live publish default locked, bad URL rejected before network',async()=>{
 const never=()=>{throw Error('network attempted')};const c=makeGoogleClient(account,never);
 await assert.rejects(c.publishMock(job(1),'URL_UPDATED'),/locked/);
 await assert.rejects(c.metadata('https://other.example/jobs/1-test'),/rejected/);
});
test('mock transport builds notification payload and classifies success/5xx',async()=>{
 let payload,status=200;
 const fake=async(url,opts)=>{if(url.includes('oauth2'))return new Response(JSON.stringify({access_token:'test-only-fake',token_type:'Bearer',expires_in:3600}));payload=JSON.parse(opts.body);return new Response('{}',{status});};
 const c=makeGoogleClient(account,fake,{allowMockPublish:true,now:()=>now});
 assert.deepEqual(await c.publishMock(job(1),'URL_UPDATED'),{accepted:true,status:200});assert.deepEqual(payload,{url:job(1),type:'URL_UPDATED'});
 status=503;assert.deepEqual(await c.publishMock(job(1),'URL_DELETED'),{accepted:false,status:503,ambiguous:true});
});
test('default real fetch cannot publish even with mock switch',async()=>assert.rejects(makeGoogleClient(account,fetch,{allowMockPublish:true}).publishMock(job(1),'URL_UPDATED'),/locked/));
const e=(n,rev='r1')=>({id:'event-'+n+'-'+rev,url:job(n),type:'URL_UPDATED',revision:rev});
test('atomic ledger enforces cap and deduplicates revision even after day rollover',()=>{
 const db=new DatabaseSync(':memory:');db.exec(readFileSync(new URL('./ledger.sql',import.meta.url),'utf8'));
 const stmt=db.prepare(CLAIM_SQL),claim=(v,t=now)=>Number(stmt.run(...claimArgs(v,t,2)).changes);
 assert.equal(claim(e(1)),1);assert.equal(claim(e(1)),0);assert.equal(claim(e(2)),1);assert.equal(claim(e(3)),0);
 assert.equal(claim(e(1),now+86400000),0);assert.equal(claim(e(3),now+86400000),1);assert.equal(claim(e(1,'r2'),now+86400000),1);
 db.close();
});
test('quota uses Pacific midnight, not UTC midnight',()=>{assert.equal(pacificDay(Date.parse('2026-12-24T07:59:00Z')),'2026-12-23');assert.equal(pacificDay(Date.parse('2026-12-24T08:00:00Z')),'2026-12-24');});
test('ledger rejects excessive quota, external URL and unsupported type',()=>{assert.throws(()=>claimArgs(e(1),now,201));assert.throws(()=>claimArgs({...e(1),url:'https://example.com/jobs/1-test'},now));assert.throws(()=>claimArgs({...e(1),type:'OTHER'},now));});

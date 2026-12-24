// D1 and SQLite compatible atomic claim. Reserve before any Google publish.
const SAFE=/^https:\/\/jobs\.mediajobsreport\.com\/jobs\/\d+-[a-z0-9][a-z0-9-]*$/i;
export const DAILY_CAP=150;
export function pacificDay(now){
 return new Intl.DateTimeFormat('en-CA',{timeZone:'America/Los_Angeles',year:'numeric',month:'2-digit',day:'2-digit'}).format(new Date(now));
}
export const CLAIM_SQL=`INSERT OR IGNORE INTO notification_attempts
(id,url,type,revision,daily_bucket,claimed_at,status)
SELECT ?,?,?,?,?,?,'claimed'
WHERE (SELECT COUNT(*) FROM notification_attempts WHERE daily_bucket=?) < ?`;
export function claimArgs(event,now=Date.now(),cap=DAILY_CAP){
 if(!event||!SAFE.test(event.url)||!['URL_UPDATED','URL_DELETED'].includes(event.type)||typeof event.revision!=='string'||!event.revision||event.revision.length>200||typeof event.id!=='string'||!event.id||event.id.length>200)throw Error('invalid event');
 if(!Number.isInteger(cap)||cap<1||cap>DAILY_CAP)throw Error('invalid cap');
 const day=pacificDay(now);
 return [event.id,event.url,event.type,event.revision,day,new Date(now).toISOString(),day,cap];
}
export async function reserve(db,event,now=Date.now(),cap=DAILY_CAP){
 const result=await db.prepare(CLAIM_SQL).bind(...claimArgs(event,now,cap)).run();
 return result.meta.changes===1;
}
export async function finish(db,id,status,httpStatus=null){
 if(!['accepted','rejected','unknown'].includes(status))throw Error('invalid status');
 const r=await db.prepare("UPDATE notification_attempts SET status=?,http_status=? WHERE id=? AND status='claimed'").bind(status,httpStatus,id).run();
 return r.meta.changes===1;
}

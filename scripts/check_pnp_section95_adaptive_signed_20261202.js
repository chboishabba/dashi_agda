// Section95: matched adaptive signed continuation campaign.
function campaign(K,M){
 let seed=940369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},ck=(x,m)=>{if(!x)throw Error(m||"check")},seq=n=>Array.from({length:n},(_,i)=>i),counts={},checks=0;
 for(let n=1;n<=5;n++)for(let trial=0;trial<12;trial++){
  let F=seq(rnd(7)).map(()=>{let I=new Set(),s=1+rnd(Math.min(n,3));while(I.size<s)I.add(1+rnd(n));return [...I].map(i=>rnd(2)?i:-i)}),k=1+rnd(3),p=seq(n+k-1).map(()=>rnd(3)),b=seq(rnd(k)).map(()=>rnd(3)),L=BigInt(n+2*k-1);
  for(let [a,t] of [[p.slice(0,rnd(p.length)),[]],[p,b]]){let ref=K.values(F,n,k,a,t);
   for(let cap of [0,1,4,16,128]){
    let B=new M.Work(200000000),z=K.adaptiveObserve(F,n,k,a,t,cap,B);ck(z.den===ref.den);
    for(let d=0;d<3;d++){ck(z.lower[d]<=ref.v[d]&&ref.v[d]<=z.upper[d],"contrast "+JSON.stringify([F,n,k,a,t,d,String(z.lower[d]),String(ref.v[d]),String(z.upper[d])]));checks++}
    for(let d of z.choose)ck(8n*L*ref.v[d]>=-ref.den);
    let c=counts[cap]??(counts[cap]={admit:0,work:0,splits:0,rankHits:0,exact:0});c.admit+=Number(z.choose.length>0);c.work+=B.cap-B.left;c.splits+=z.stats.splits;c.rankHits+=z.stats.rankHits;c.exact+=z.stats.exact
   }
  }
 }
 let small={tested:0,inhabited:0,old:0,new:0,newUnknown:0,oldWork:0,newWork:0},large=[];seed=941369;
 for(let n=1;n<=7;n++)for(let t=0;t<12;t++){
  let F=seq(rnd(12)).map(()=>{let I=new Set(),s=1+rnd(Math.min(n,3));while(I.size<s)I.add(1+rnd(n));return [...I].map(i=>rnd(2)?i:-i)}),truth=seq(2**n).filter(x=>M.valid(F,BigInt(x)));
  let a=K.portfolio(F,n,16,new M.Work(20000000)),b=K.portfolio(F,n,16,new M.Work(20000000),true);
  for(let q of [a,b])if(q.status==="WITNESS")ck(truth.includes(Number(q.witness)));
  small.tested++;small.inhabited+=Number(truth.length>0);small.old+=Number(a.status==="WITNESS");small.new+=Number(b.status==="WITNESS");small.newUnknown+=Number(truth.length>0&&b.status==="UNKNOWN");small.oldWork+=a.work;small.newWork+=b.work
 }
 for(let n of [12,20,32,48]){let F=seq(Math.round(4.26*n)).map(()=>{let I=new Set();while(I.size<3)I.add(1+rnd(n));let c=[...I].map(i=>rnd(2)?i:-i);if(c.every(x=>x<0))c[0]=-c[0];return c});
  let a=K.portfolio(F,n,4,new M.Work(2000000)),b=K.portfolio(F,n,4,new M.Work(2000000),true);for(let q of [a,b])if(q.status==="WITNESS")ck(M.valid(F,BigInt(q.witness)));
  large.push({n,old:a.status,new:b.status,oldWork:a.work,newWork:b.work,oldSteps:a.steps,newSteps:b.steps,oldTrials:a.trials.length,newTrials:b.trials.length})
 }
 return {checks,counts,small,large}
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_section94_weighted_sector_20261202.js'),require('./check_pnp_mixed_source_certificate_20261129.js')),null,2));

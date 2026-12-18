// Section95: independently RUP-checked sparse conflict reuse.
function campaign(K,old){
 const ck=(v,m)=>{if(!v)throw Error(m||"check")};let seed=950369;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let points=0,checks=0,witness=0,empty=0,learned=0,tamper=0;
 for(let n of [4,5,6,7,8,9])for(let t=0;t<28;t++){
  let F=Array.from({length:Math.round(4.26*n)},()=>{let I=new Set();while(I.size<3)I.add(1+rnd(n));return [...I].map(i=>rnd(2)?i:-i)}),truth=[];
  if(t%4===0)F.push(...K.clauses([1,2,3],rnd(2)));
  for(let x=0n;x<1n<<BigInt(n);x++){points++;if(K.valid(F,x))truth.push(x)}
  let q=K.watchedSolve(n,F,20000000,true);ck(q.status===(truth.length?"WITNESS":"EMPTY"),"status");
  if(q.status==="WITNESS"){ck(truth.includes(BigInt(q.witness)));witness++}else{ck(K.verify(n,F,q.receipt,new K.Work(20000000)));empty++;if(q.receipt.rup.length){let p=JSON.parse(JSON.stringify(q.receipt));p.rup[0]=[n+1];ck(!K.verify(n,F,p,new K.Work(20000000)));tamper++}}
  learned+=q.stats.learned;checks++
 }
 let factors=[];for(let f of old.rows){let z=K.factor(f.bits/2,BigInt(f.N)),q=K.unitGeometrySolve(z.n,z.F,2000000,"learned");ck(q.status!=="EMPTY");
  if(q.status==="WITNESS"){let x=BigInt(q.witness),w=BigInt(f.bits/2),mask=(1n<<w)-1n;ck(K.valid(z.F,x)&&(x&mask)*((x>>w)&mask)===BigInt(f.N))}
  factors.push({bits:f.bits,N:f.N,old:f.status,new:q.status,oldWork:f.work,newWork:q.work,stats:q.stats?.innerStats})
 }
 seed=930369;
 for(let i=0;i<240;i++){let n=1+rnd(9);Array.from({length:rnd(22)},()=>Array.from({length:rnd(5)},()=>{let j=1+rnd(n);return rnd(2)?j:-j}));if(n>=3&&i%3===0)rnd(2)}
 let random=[];for(let n of [12,20,32,48,72,96])for(let trial=0;trial<3;trial++){let w=Array.from({length:n},()=>rnd(2)),F=Array.from({length:Math.round(4.26*n)},()=>{let I=new Set();while(I.size<3)I.add(1+rnd(n));let c=[...I].map(j=>rnd(2)?j:-j);if(trial===0&&!c.some(l=>w[Math.abs(l)-1]===Number(l>0)))c[0]=-c[0];return c});
  let a=old.random.find(x=>x.n===n&&x.trial===trial),q=K.unitGeometrySolve(n,F,2000000,"learned");if(trial===0)ck(q.status!=="EMPTY");if(q.status==="WITNESS")ck(K.valid(F,BigInt(q.witness)));if(q.status==="EMPTY")ck(K.verifyUnit(n,F,q.receipt,new K.Work(20000000)));
  random.push({n,trial,old:a.new,new:q.status,oldWork:a.newWork,newWork:q.work,stats:q.stats?.innerStats})
 }
 return {checks,points,witness,empty,learned,tamper,factors,random}
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_mixed_source_certificate_20261129.js'),require('./receipts/pnp_section93_watched_solver_20261202.json')),null,2));

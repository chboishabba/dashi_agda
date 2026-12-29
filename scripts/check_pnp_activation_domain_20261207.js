'use strict';
// JMD / DASHI; original projected domain, exact source and Work replay.
function campaign(K){
 let seed=123456,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 let checks=0,positive=0,negative=0,work={sparse:0,restricted:0},sameWitness=0,domainChecks=0,refusals=0;
 for(let n=1;n<=7;n++)for(let t=0;t<60;t++){
  let F=Array.from({length:rnd(4*n+1)},()=>Array.from({length:rnd(5)},()=> (rnd(2)?1:-1)*(1+rnd(n)))),x=BigInt(rnd(1<<n));
  let a=K.exactProductiveAcquire(n,F,100000000,x,"support-projected-sparse"),b=K.exactProductiveAcquire(n,F,100000000,x,"support-projected-restricted");
  if(a.status!==b.status||!!a.stats.empty!==!!b.stats.empty)throw Error("policy mismatch");
  if(b.status==="WITNESS"&&!K.valid(F,BigInt(b.witness)))throw Error("witness");
  checks++;positive+=Number(b.status==="WITNESS");negative+=Number(b.stats.empty);sameWitness+=Number(a.witness===b.witness);work.sparse+=a.work;work.restricted+=b.work;
 }
 for(let n=1;n<=6;n++)for(let t=0;t<20;t++){
  let F=Array.from({length:1+rnd(3*n)},()=>Array.from({length:1+rnd(3)},()=> (rnd(2)?1:-1)*(1+rnd(n)))),x=BigInt(rnd(1<<n)),H=F.filter(c=>K.valid([c],x)),S=Array.from({length:n},(_,i)=>i+1).filter(()=>rnd(2)),mask=S.reduce((m,v)=>m|(1n<<BigInt(v-1)),0n),B=new K.Work(100000000),order=Array.from({length:n},(_,i)=>i+1);
  let P=K.supportObstructionProjection(n,H,x,B,order,S),Q=K.supportObstructionProjection(n,H,x,B);
  for(let m=0n;m<1n<<BigInt(n);m++){
   if(m&~mask){let refused=false;try{P.obstruct(m)}catch(e){refused=true}if(!refused)throw Error("outside domain");refusals++;continue}
   let a=P.obstruct(m),b=Q.obstruct(m);if(a!==b)throw Error("restricted projection mismatch");
   if(!a){let y=P.reopen(m);if(!K.valid(H,y)||((x^y)&m)!==m)throw Error("original reopen")}
   domainChecks++;
  }
 }
 if(K.exactProductiveAcquire(1,[[1]],0,0n,"support-projected-restricted").status!=="UNKNOWN")throw Error("zero budget");
 return {checks,positive,negative,sameWitness,work,domainChecks,refusals};
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_mixed_source_certificate_20261129.js'))));

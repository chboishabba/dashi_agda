'use strict';
// JMD/DASHI exact singleton consumer on original source; logical Work, not timing.
function campaign(K){
 let seed=369721,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n,checks=0,work={packed:0,sparse:0},policies=0,positive=0,negative=0,policyWork={packed:0,sparse:0};
 for(let n of [1,2,4,8,32,96])for(let t=0;t<48;t++){
  let B=new K.Work(100000000),G=K.factorDAG(n,B),g=[1,-1,...Array.from({length:n},(_,i)=>i+2)];
  for(let j=0;j<100;j++){let a=g[rnd(g.length)]*(rnd(2)?1:-1),b=g[rnd(g.length)]*(rnd(2)?1:-1);g.push(G.and(a,b))}
  let S=Array.from({length:rnd(n+4)},()=>1+rnd(n));
  for(let r of g.slice(-12)){
   let w=B.left,p=G.singletonBatch(r,S);work.packed+=w-B.left;w=B.left;let s=G.singletonSparse(r,S,true);
   for(let j=0;j<S.length;j++){if(s(S[j])!==Boolean(p&(1n<<BigInt(j))))throw Error("sparse mismatch");checks++}
   work.sparse+=w-B.left;
   for(let j=0;j<S.length;j++)if(s(S[j])!==G.evaluator(1n<<BigInt(S[j]-1))(r))throw Error("scalar mismatch")
  }
 }
 for(let n=1;n<=6;n++)for(let t=0;t<40;t++){
  let F=Array.from({length:rnd(4*n+1)},()=>Array.from({length:rnd(5)},()=> (rnd(2)?1:-1)*(1+rnd(n)))),x=BigInt(rnd(1<<n)),a=K.exactProductiveAcquire(n,F,100000000,x,"support-projected-packed"),b=K.exactProductiveAcquire(n,F,100000000,x,"support-projected-sparse");
  if(a.status!==b.status||a.witness!==b.witness||!!a.stats.empty!==!!b.stats.empty)throw Error("policy mismatch");
  policies++;positive+=Number(a.status==="WITNESS");negative+=Number(a.stats.empty);policyWork.packed+=a.work;policyWork.sparse+=b.work;
 }
 if(K.exactProductiveAcquire(1,[[1]],0,0n,"support-projected-sparse").status!=="UNKNOWN")throw Error("budget refusal");
 return {checks,work,policies,positive,negative,policyWork};
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_mixed_source_certificate_20261129.js'))));

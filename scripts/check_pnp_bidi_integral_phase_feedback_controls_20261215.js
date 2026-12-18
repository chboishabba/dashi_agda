"use strict";
function controls(F,O,E){
 const ck=(x,m)=>{if(!x)throw Error(m)};let seed=369091,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};let T={sources:0,subsets:0,comparisons:0,returned:0,exactRefusals:0,exactWitnesses:0,exactNodes:0,partialDemands:0,partialReturns:0,crossings:0};
 for(let t=0;t<250;t++){
  const n=[6,9,12][rnd(3)],C=Array.from({length:6+rnd(9)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]}),X=[];for(let r=0;r<n-3;r+=3){X.push(C.length);C.push([r,r+1,r+2]);}if(t%3===0)C.push([n-3,n-2,n-1]);let yes=false;
  for(let b=0;b<2**C.length;b++){T.subsets++;const a=C.map((_,j)=>j).filter(j=>b>>j&1);if(a.length===n/3&&new Set(a.flatMap(j=>C[j])).size===n)yes=true;}
  for(const cap of [2,100]){
   const q=F.solve(C,n,X,[],{nodes:10000,endpointWeld:E,weldMin:t%2,weldEvery:1,weldTotal:10000,weldCap:1000,weldDemandWork:1000000,weldPhase:true,weldPhaseExact:true,weldPhaseNodes:cap,weldPhaseWork:1000000,weldPhaseRetainCubes:true,weldPhaseCubeExportWork:1000000});F.replay(C,n,X,q,E);
   ck(q.status!=="UNKNOWN"&&(q.status==="WITNESS")===yes,"forward oracle");
   T.comparisons++;T.exactRefusals+=q.T.weldPhaseRefusals;T.exactWitnesses+=q.T.weldPhaseWitnesses;T.exactNodes+=q.T.weldPhaseExactNodes;T.partialDemands+=q.T.weldPhasePartialDemands;T.crossings+=q.T.weldDemandCrossings;
   if(q.proofs.some(g=>g.endpoint?.demand?.phase?.length)){
    const facade={replay:(c,n,x,o)=>F.replay(c,n,x,o,E)},z=O.solve(C,n,X,q.proofs,facade,{nodes:10000,escape:true,escapeOnly:true});O.replay(C,n,X,q.proofs,facade,z);ck(z.status===(yes?"WITNESS":"REFUSED"),"return");T.returned++;
    if(q.proofs.some(g=>g.endpoint?.demand?.phase?.some(a=>a.cert.kind==="integral-cube")))T.partialReturns++;
   }
  }T.sources++;
 }return T;
}
module.exports={controls};
if(require.main===module){const F=require("./check_pnp_bidi_persistent_exchange_20261215.js"),W=require("./check_pnp_bidi_watched_requirements_20261214.js"),O=require("./check_pnp_bidi_endpoint_guard_weld_20261215.js"),H=require("./check_pnp_bidi_implicit_hall_payment_20261215.js"),P=require("./check_pnp_bidi_exact_phase_demand_20261215.js"),M=require("./check_pnp_bidi_prime_power_payment_20261215.js"),E=require("./check_pnp_bidi_global_payment_demands_20261215.js").engine(W,O,H,P,M);console.log(JSON.stringify(controls(F,O,E)));}

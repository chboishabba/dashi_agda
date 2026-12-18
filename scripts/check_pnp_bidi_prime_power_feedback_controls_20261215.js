"use strict";
function controls(F,O,E){
 const ck=(x,m)=>{if(!x)throw Error(m)};let seed=369418,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};let T={sources:0,subsets:0,comparisons:0,returned:0,modularRefusals:0,modularWitnesses:0,crossings:0};
 for(let t=0;t<250;t++){
  const n=[6,9,12][rnd(3)],C=Array.from({length:1+rnd(11)},()=>{let a=new Set;while(a.size<3)a.add(rnd(n));return [...a]}),X=[];for(let r=0;r<n-3;r+=3){X.push(C.length);C.push([r,r+1,r+2]);}if(t%3===0)C.push([n-3,n-2,n-1]);let yes=false;for(let b=0;b<2**C.length;b++){const a=C.map((_,j)=>j).filter(j=>b>>j&1);T.subsets++;if(a.length===n/3&&new Set(a.flatMap(j=>C[j])).size===n)yes=true;}
  for(const min of [0,1]){
   const q=F.solve(C,n,X,[],{nodes:10000,endpointWeld:E,weldMin:min,weldEvery:1,weldTotal:10000,weldCap:1000,weldDemandWork:100000,weldHallCharts:t%2?8:0,weldPhase:t%2===1,weldModular:true});F.replay(C,n,X,q,E);ck(q.status!=="UNKNOWN"&&(q.status==="WITNESS")===yes,"forward oracle");T.comparisons++;T.modularRefusals+=q.T.weldModularRefusals;T.modularWitnesses+=q.T.weldModularWitnesses;T.crossings+=q.T.weldDemandCrossings;
   if(q.proofs.some(g=>g.endpoint?.demand?.modular?.length)){const facade={replay:(c,n,x,o)=>F.replay(c,n,x,o,E)},z=O.solve(C,n,X,q.proofs,facade,{nodes:10000,escape:true,escapeOnly:true});O.replay(C,n,X,q.proofs,facade,z);ck(z.status===(yes?"WITNESS":"REFUSED"),"return");T.returned++;}
  }T.sources++;
 }
 const C=Array.from({length:16},(_,j)=>{const a=j>>2,b=j&3;return [a,4+b,8+((a+b)%4)];}),X=[0,5,11];ck(new Set(X.flatMap(j=>C[j])).size===9,"cyclic incumbent");
 const q=F.solve(C,12,X,[],{nodes:100,endpointWeld:E,weldMin:0,weldEvery:1,weldTotal:100,weldCap:100,weldHallCharts:16,weldPhase:true,weldModular:true,weldModuli:[2,4]});const v=F.replay(C,12,X,q,E);ck(q.status==="REFUSED_AT_DEPTH"&&q.T.weldModularRefusals===1,"strict prime-power feedback");
 const facade={replay:(c,n,x,o)=>F.replay(c,n,x,o,E)},z=O.solve(C,12,X,q.proofs,facade,{nodes:100,escape:true,escapeOnly:true});const w=O.replay(C,12,X,q.proofs,facade,z);ck(z.status==="REFUSED","strict return");
 return {T,strict:{status:q.status,T:q.T,replay:v,returned:z.status,returnedT:z.T,returnedReplay:w,certificate:q.proofs.find(p=>p.endpoint?.demand?.modular?.length)?.endpoint.demand.modular}};
}
module.exports={controls};
if(require.main===module){const F=require("./check_pnp_bidi_persistent_exchange_20261215.js"),O=require("./check_pnp_bidi_endpoint_guard_weld_20261215.js"),W=require("./check_pnp_bidi_watched_requirements_20261214.js"),H=require("./check_pnp_bidi_implicit_hall_payment_20261215.js"),P=require("./check_pnp_bidi_exact_phase_demand_20261215.js"),M=require("./check_pnp_bidi_prime_power_payment_20261215.js"),E=require("./check_pnp_bidi_global_payment_demands_20261215.js").engine(W,O,H,P,M);console.log(JSON.stringify(controls(F,O,E)));}

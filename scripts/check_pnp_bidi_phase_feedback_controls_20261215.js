"use strict";
function controls(F,O,E,H,P){
 const ck=(x,m)=>{if(!x)throw Error(m)};let seed=369735,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};let T={sources:0,subsets:0,comparisons:0,returned:0,phaseRefusals:0,phaseWitnesses:0,hallDeficits:0,crossings:0};
 for(let t=0;t<250;t++){
  const n=[6,9,12][rnd(3)],C=Array.from({length:1+rnd(11)},()=>{let a=new Set;while(a.size<3)a.add(rnd(n));return [...a]}),X=[];for(let r=0;r<n-3;r+=3){X.push(C.length);C.push([r,r+1,r+2]);}if(t%3===0)C.push([n-3,n-2,n-1]);let yes=false;for(let b=0;b<2**C.length;b++){T.subsets++;const a=C.map((_,j)=>j).filter(j=>b>>j&1);if(a.length===n/3&&new Set(a.flatMap(j=>C[j])).size===n)yes=true;}
  for(const min of [0,1]){
   const q=F.solve(C,n,X,[],{nodes:10000,endpointWeld:E,weldMin:min,weldEvery:1,weldTotal:10000,weldCap:1000,weldDemandWork:100000,weldHallCharts:t%2?8:0,weldPhase:true});F.replay(C,n,X,q,E);ck(q.status!=="UNKNOWN"&&(q.status==="WITNESS")===yes,"forward oracle");T.comparisons++;T.phaseRefusals+=q.T.weldPhaseRefusals;T.phaseWitnesses+=q.T.weldPhaseWitnesses;T.hallDeficits+=q.T.weldHallDeficits;T.crossings+=q.T.weldDemandCrossings;
   if(q.proofs.some(g=>g.endpoint?.demand?.phase?.length)){const facade={replay:(c,n,x,o)=>F.replay(c,n,x,o,E)},z=O.solve(C,n,X,q.proofs,facade,{nodes:10000,escape:true,escapeOnly:true});O.replay(C,n,X,q.proofs,facade,z);ck(z.status===(yes?"WITNESS":"REFUSED"),"return");T.returned++;}
  }T.sources++;
 }
 const C=Array.from({length:16},(_,j)=>{const a=j>>2,b=j&3;return [a,4+b,8+((a+b)%4)];}),bank=C.map((_,j)=>j),h=H.acquire(C,12,[],bank,{charts:16}),p=P.acquire(C,12,[],bank),sum=Array.from({length:12},(_,r)=>r<8?r%4:(4-r%4)%4);
 let valid=0;for(let b=0;b<2**C.length;b++){const a=bank.filter(j=>b>>j&1);if(a.length===4&&new Set(a.flatMap(j=>C[j])).size===12)valid++;}
 ck(h.status==="UNKNOWN"&&p.status==="UNKNOWN"&&valid===0&&C.every(a=>a.reduce((s,r)=>s+sum[r],0)%4===0)&&sum.reduce((s,r)=>s+r,0)%4!==0,"strict coupled gap");
 return {T,gap:{n:12,C,exactCovers:valid,Hall:h,phase:p,mod4:sum}};
}
module.exports={controls};
if(require.main===module){const F=require("./check_pnp_bidi_persistent_exchange_20261215.js"),O=require("./check_pnp_bidi_endpoint_guard_weld_20261215.js"),W=require("./check_pnp_bidi_watched_requirements_20261214.js"),H=require("./check_pnp_bidi_implicit_hall_payment_20261215.js"),P=require("./check_pnp_bidi_exact_phase_demand_20261215.js"),E=require("./check_pnp_bidi_global_payment_demands_20261215.js").engine(W,O,H,P);console.log(JSON.stringify(controls(F,O,E,H,P)));}

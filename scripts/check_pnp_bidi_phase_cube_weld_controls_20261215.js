"use strict";
function controls(F,E){
 const ck=(x,m)=>{if(!x)throw Error(m)};let seed=369701,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};let T={sources:0,subsets:0,queries:0,partialDemands:0,aliases:0,restores:0,tamper:0,partialProofs:0};
 for(let t=0;t<250;t++){
  const n=[6,9,12][rnd(3)],C=Array.from({length:8+rnd(9)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]}),X=[];for(let r=0;r<n-3;r+=3){X.push(C.length);C.push([r,r+1,r+2]);}if(t%3===0)C.push([n-3,n-2,n-1]);const Ws=[];
  for(let b=0;b<2**C.length;b++){const a=C.map((_,j)=>j).filter(j=>b>>j&1);T.subsets++;if(a.length===n/3&&new Set(a.flatMap(j=>C[j])).size===n)Ws.push(a);}
  let S=E.session(C,n,X,[],F);
  for(let k=0;k<3;k++){
   const bank=C.map((_,j)=>j).filter(()=>rnd(5)!==0),pins=k&&bank.length?[bank[rnd(bank.length)]]:[],z=S.solve({bank,pins,nodes:10000,work:1000000,phase:true,phaseExact:true,phaseNodes:2,phaseWork:1000000,phaseRetainCubes:true,phaseCubeExportWork:1000000});E.replay(C,n,X,[],F,z);
   ck(z.status===(Ws.some(w=>w.every(j=>bank.includes(j))&&pins.every(j=>w.includes(j)))?"WITNESS":"REFUSED"),"oracle");
   T.queries++;T.partialDemands+=z.T.phasePartialDemands||0;T.aliases+=z.T.phasePartialAliases||0;T.partialProofs+=z.T.phasePartialProofNodes||0;
   if(k===0){S=E.session(C,n,X,[],F,JSON.parse(JSON.stringify(S.checkpoint())));T.restores++;}
   if(!T.tamper&&z.demand.phase.some(a=>a.cert.kind==="integral-cube")){const bad=JSON.parse(JSON.stringify(z));bad.demand.phase.find(a=>a.cert.kind==="integral-cube").cert.lifts[0].j=C.length;let rejected=false;try{E.replay(C,n,X,[],F,bad)}catch(e){rejected=true;}ck(rejected,"tamper");T.tamper++;}
  }T.sources++;
 }return T;
}
module.exports={controls};
if(require.main===module){const F=require("./check_pnp_bidi_persistent_exchange_20261215.js"),W=require("./check_pnp_bidi_watched_requirements_20261214.js"),O=require("./check_pnp_bidi_endpoint_guard_weld_20261215.js"),H=require("./check_pnp_bidi_implicit_hall_payment_20261215.js"),P=require("./check_pnp_bidi_exact_phase_demand_20261215.js"),M=require("./check_pnp_bidi_prime_power_payment_20261215.js"),E=require("./check_pnp_bidi_global_payment_demands_20261215.js").engine(W,O,H,P,M);console.log(JSON.stringify(controls(F,E)));}

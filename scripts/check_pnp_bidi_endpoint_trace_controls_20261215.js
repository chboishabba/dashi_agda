"use strict";
function controls(E){
 let seed=369167,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,targets:0,moves:0,introduced:0,released:0,tamper:0};
 for(let t=0;t<200;t++){
 const n=[6,9,12][rnd(3)],C=Array.from({length:5+rnd(10)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);
 const Y=C.map((_,j)=>j).filter(()=>rnd(3)===0).slice(0,n/3+1);
 for(let b=0;b<2**C.length;b++){T.subsets++;const W=C.map((_,j)=>j).filter(j=>b>>j&1);if(W.length!==n/3||new Set(W.flatMap(j=>C[j])).size!==n)continue;const q=E.witnessTrace(C,n,Y,W),v=E.replayWitnessTrace(C,n,Y,W,q);T.targets++;T.moves+=v.moves;T.introduced+=v.introduced;T.released+=v.released;
 if(!T.tamper&&q.steps.length){const x=JSON.parse(JSON.stringify(q));x.steps[0].r=n;let reject=false;try{E.replayWitnessTrace(C,n,Y,W,x)}catch(e){reject=true;}if(!reject)throw Error("trace tamper");T.tamper++;}}
 T.sources++;
 }return T;
}
module.exports={controls};
if(require.main===module)console.log(JSON.stringify(controls(require("./check_pnp_bidi_signed_component_exchange_20261215.js").engine(require("./check_pnp_bidi_exact_phase_demand_20261215.js")))));

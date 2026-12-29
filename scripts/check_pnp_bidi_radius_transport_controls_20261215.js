"use strict";
function controls(E){
 let seed=369526,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,queries:0,transported:0,refusals:0,witnesses:0,subsets:0,tamper:0};
 for(let t=0;t<160;t++){
  const n=[6,9][rnd(2)],C=Array.from({length:4+rnd(8)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);
  const Y=C.map((_,j)=>j).filter(()=>rnd(3)===0).slice(0,n/3+1),Ws=[];for(let b=0;b<2**C.length;b++){T.subsets++;const W=C.map((_,j)=>j).filter(j=>b>>j&1);if(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n)Ws.push(W);}
  const q=E.solve(C,n,Y,{radius:Math.min(1,Y.length),nodes:100000,phaseWork:1000000});E.replay(C,n,Y,q);
  if(q.status!=="REFUSED_AT_RADIUS")continue;T.sources++;
  for(let k=0;k<3;k++){
   const Z=Y.filter(()=>rnd(4)!==0);if(k&&Z.length<C.length){const j=C.map((_,j)=>j).filter(j=>!Z.includes(j));Z.push(j[rnd(j.length)]);}
   const radius=Math.min(k,Z.length),z=E.solve(C,n,Z,{radius,nodes:100000,phaseWork:1000000,radiusInventory:[{anchor:Y,certificate:q}]});const v=E.replay(C,n,Z,z);const yes=Ws.some(w=>Z.filter(j=>!w.includes(j)).length<=radius);
   if(z.status!==(yes?"WITNESS":"REFUSED_AT_RADIUS"))throw Error("transport oracle");T.queries++;T.transported+=v.transported;T.witnesses+=yes;T.refusals+=!yes;
   if(!T.tamper&&z.proof.some(p=>p.kind==="transport")){const bad=JSON.parse(JSON.stringify(z));bad.proof.find(p=>p.kind==="transport").prior=1;let rejected=false;try{E.replay(C,n,Z,bad)}catch(e){rejected=true;}if(!rejected)throw Error("transport tamper");T.tamper++;}
  }
 }return T;
}
module.exports={controls};
if(require.main===module)console.log(JSON.stringify(controls(require("./check_pnp_bidi_collective_release_20261215.js").engine(require("./check_pnp_bidi_exact_phase_demand_20261215.js")))));

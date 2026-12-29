"use strict";
function controls(E){
 let seed=369812,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,queries:0,witnesses:0,refusals:0,cores:0,proofNodes:0,alternatives:0,caps:0,tamper:0};
 for(let t=0;t<300;t++){
  const n=[6,9,12][rnd(3)],C=Array.from({length:3+rnd(11)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);const Y=C.map((_,j)=>j).filter(()=>rnd(3)===0).slice(0,n/3+1),Ws=[];
  for(let b=0;b<2**C.length;b++){T.subsets++;const a=C.map((_,j)=>j).filter(j=>b>>j&1);if(a.length===n/3&&new Set(a.flatMap(j=>C[j])).size===n)Ws.push(a);}
  let inventory=[];
  for(const radius of [...new Set([0,1,Math.min(2,Y.length),Y.length])].filter(r=>r<=Y.length)){
   const q=E.solve(C,n,Y,{radius,nodes:100000,phaseWork:1000000,inventory}),v=E.replay(C,n,Y,q),yes=Ws.some(w=>Y.filter(j=>!w.includes(j)).length<=radius);
   if(q.status!==(yes?"WITNESS":"REFUSED_AT_RADIUS"))throw Error("oracle");inventory=q.cores;
   T.queries++;T.witnesses+=yes;T.refusals+=!yes;T.cores+=v.cores;T.proofNodes+=v.nodes;T.alternatives+=v.alternatives;
   if(!T.tamper&&q.status==="REFUSED_AT_RADIUS"&&q.proof[q.root].children.length){const bad=JSON.parse(JSON.stringify(q));bad.proof[bad.root].children=[];let rejected=false;try{E.replay(C,n,Y,bad)}catch(e){rejected=true;}if(!rejected)throw Error("tamper");T.tamper++;}
  }
  const q=E.solve(C,n,Y,{radius:Y.length,nodes:0});E.replay(C,n,Y,q);if(q.status!=="UNKNOWN")throw Error("cap");T.caps++;T.sources++;
 }return T;
}
module.exports={controls};
if(require.main===module)console.log(JSON.stringify(controls(require("./check_pnp_bidi_collective_release_20261215.js").engine(require("./check_pnp_bidi_exact_phase_demand_20261215.js")))));

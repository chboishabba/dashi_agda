"use strict";
function controls(Q){
 let seed=369526,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,queries:0,witnesses:0,unknown:0,anchors:0,caps:0};
 for(let t=0;t<160;t++){
  const n=[6,9,12][rnd(3)],C=Array.from({length:4+rnd(10)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);let X=[],used=new Set();
  for(let j=0;j<C.length;j++)if(C[j].every(r=>!used.has(r))){X.push(j);for(const r of C[j])used.add(r);}
  for(const moves of [0,200]){
   const z=Q.packingRepair(C,n,X,[],{moves,seed:t+369,anchorLimit:4});if(z.T.moves>moves||z.anchors.length>4)throw Error("cap");
   for(const a of z.anchors){if(a.length!==z.T.best||new Set(a).size!==a.length||a.some(j=>j<0||j>=C.length)||new Set(a.flatMap(j=>C[j])).size!==3*a.length)throw Error("anchor invariant");T.anchors++;}
   if(z.status==="WITNESS"){if(z.W.length!==n/3||new Set(z.W.flatMap(j=>C[j])).size!==n)throw Error("witness");T.witnesses++;}else if(z.status==="UNKNOWN")T.unknown++;else throw Error("heuristic scope");
   if(moves===0)T.caps++;T.queries++;
  }T.sources++;
 }return T;
}
module.exports={controls};
if(require.main===module)console.log(JSON.stringify(controls(require("./check_pnp_bidi_original_repair_20261215.js"))));

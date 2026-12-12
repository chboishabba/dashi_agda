#!/usr/bin/env node
"use strict";
// Exhaustive bounded binary chart/weight/normalized-gap differential fixture.
function check(log){
 const assert=(x)=>{if(!x)throw Error("normalized gap")},P=[[0,1],[1,0]],a=[[0,0],[0,1],[1,0],[1,1]];
 let checks=0,controls=0;
 const score=(es,x)=>es.reduce((s,e)=>s+(e.p[x[0]]===x[1]?e.w:0n),0n);
 for(const p of P)for(const q of P)for(const g of P)for(const h of P)for(let w=0n;w<=3n;w++)for(let v=0n;v<=3n;v++){
  const es=[{p,w},{p:q,w:v}],W=w+v;if(W===0n){controls++;continue}
  const tr=es.map(e=>({p:g.map((_,i)=>h[e.p[g.indexOf(i)]]),w:e.w}));
  for(const x of a){const y=[g[x[0]],h[x[1]]];for(let low=0n;low<4n;low++)for(let high=low+1n;high<=4n;high++){
   const before=score(es,x),after=score(tr,y);
   assert(before===after&&((4n*before>=high*W)===(4n*after>=high*W))&&((4n*before<=low*W)===(4n*after<=low*W)));checks++;
  }}
 }
 log({checks,zeroTotalExcluded:controls});
}
check(console.log);

'use strict';
// Johl Brown / DASHI, agent-assisted. Classical Grassmann–Plücker,
// Zhou arXiv:2611.38525v1 Lemma 2.28, Hongmin Li rStation paper 2 v4,
// CHMY DOI 10.4230/LIPIcs.STACS.2021.23. Exact bounded entry and
// arithmetic controls; not arbitrary tensor restriction or PRG execution.
function campaign(){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 const bit=(z,i)=>(z>>i)&1;
 const br=(z,a,b)=>bit(z,b)-bit(z,a);
 const value=(z,edges)=>edges.reduce((v,[a,b])=>v*br(z,a,b),1);
 const target=[[0,1],[2,3],[4,5],[6,7]];
 const cross=[[[0,4],[1,5],[2,6],[3,7]],[[0,4],[1,5],[2,7],[3,6]],[[0,5],[1,4],[2,6],[3,7]],[[0,5],[1,4],[2,7],[3,6]]];
 const signs=[1,-1,-1,1];
 function perms(a){return a.length===0?[[]]:a.flatMap((v,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[v,...p]))}
 const supported=Array.from({length:256},(_,i)=>i).filter(z=>value(z,target)!==0);
 let entries=0,modChecks=0,maxOverlap=0,matchings=0,cutChecks=0,minCut=Infinity;
 for(let z=0;z<256;z++){
   const t=value(z,target),s=cross.reduce((v,e,i)=>v+signs[i]*value(z,e),0);
   ck(t===s,"eight-party integer array");entries++;
   for(const p of [2,3,5,7]){ck(((t-s)%p+p)%p===0,"modular array");modChecks++}
   if(z!==0&&z!==255){let cut=0;for(let i=0;i<4;i++)for(let j=4;j<8;j++)cut+=Number(bit(z,i)!==bit(z,j));ck(cut>=4,"mincut");minCut=Math.min(minCut,cut);cutChecks++}
 }
 for(const p of perms([4,5,6,7])){
   const e=p.map((j,i)=>[i,j]),overlap=supported.filter(z=>value(z,e)!==0).length;
   ck(overlap<=4,"fixed coordinate cover support");maxOverlap=Math.max(maxOverlap,overlap);matchings++;
 }
 ck(supported.length===16&&maxOverlap===4,"optimal fixed-coordinate four term count");
 let signedChecks=0,positiveChecks=0,seed=71002;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 // All expectations in units of 1/16, all weights integers.
 // For arbitrary sums, |G-U|≤delta*sum abs(w).
 for(let t=0;t<4096;t++){
   let w=Array.from({length:1+rnd(12)},()=>rnd(9)-4),g=w.map(()=>rnd(17)),u=w.map(()=>rnd(17));
   let delta=Math.max(...g.map((v,i)=>Math.abs(v-u[i]))),G=w.reduce((s,v,i)=>s+v*g[i],0),U=w.reduce((s,v,i)=>s+v*u[i],0),W=w.reduce((s,v)=>s+Math.abs(v),0);
   ck(Math.abs(G-U)<=delta*W,"weighted error");signedChecks++;
   w=w.map(Math.abs);G=w.reduce((s,v,i)=>s+v*g[i],0);U=w.reduce((s,v,i)=>s+v*u[i],0);
   ck(G-U<=delta*W,"nonnegative overlap error");positiveChecks++;
 }
 return {entries,modChecks,matchings,targetSupport:supported.length,maxOverlap,cutChecks,minCut,signedChecks,positiveChecks};
}
module.exports={campaign};
if(require.main===module)console.log(JSON.stringify(campaign()));

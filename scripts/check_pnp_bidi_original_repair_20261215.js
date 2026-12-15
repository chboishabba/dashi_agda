"use strict";
// Bounded weighted local repair comparator. Only a replayed exact cover is evidence.
function repair(C,n,X,R,opts={}){
 const post=Array.from({length:n},()=>[]);for(let j=0;j<C.length;j++)for(const r of C[j])post[r].push(j);
 let seed=opts.seed??369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const T={moves:0,flips:0,weightUpdates:0,restarts:0,bestDefect:n,cap:opts.moves??2000000};
 const active=new Uint8Array(C.length),count=new Int16Array(n),weight=new Int32Array(n),bad=[],index=new Int32Array(n);
 function update(r){const i=index[r];if(count[r]!==1&&i<0){index[r]=bad.length;bad.push(r);}else if(count[r]===1&&i>=0){const q=bad.pop();if(i<bad.length){bad[i]=q;index[q]=i;}index[r]=-1;}}
 function reset(Y){active.fill(0);count.fill(0);weight.fill(1);bad.length=0;index.fill(-1);for(const j of Y){active[j]=1;for(const r of C[j])count[r]++;}for(let r=0;r<n;r++)update(r);}
 function flip(j){const d=active[j]?-1:1;active[j]^=1;for(const r of C[j]){count[r]+=d;update(r);}T.flips++;}
 function cost(j){let d=active[j]?-1:1,v=0;for(const r of C[j])v+=weight[r]*(Math.abs(count[r]+d-1)-Math.abs(count[r]-1));return v;}
 let bestAnchor=null;
 const period=opts.period??100000;
 while(T.moves<T.cap){
  if(T.moves%period===0){reset(T.restarts%2?R:X);T.restarts++;}
  if(bad.length===0){let W=C.map((_,j)=>j).filter(j=>active[j]);if(W.length!==n/3||new Set(W.flatMap(j=>C[j])).size!==n)throw Error("original replay");return {status:"WITNESS",W,T};}
  const defect=bad.reduce((v,r)=>v+Math.abs(count[r]-1),0);if(defect<T.bestDefect||bestAnchor===null){T.bestDefect=defect;bestAnchor=C.map((_,j)=>j).filter(j=>active[j]);}
  const r=bad[rnd(bad.length)],candidates=post[r].filter(j=>count[r]===0?!active[j]:!!active[j]);
  let min=Infinity,best=[];
  for(const j of candidates){const q=cost(j);if(q<min){min=q;best=[j];}else if(q===min)best.push(j);}
  if(min>=0&&rnd(10)<4){for(const r of bad){weight[r]++;T.weightUpdates++;}if(rnd(100)<2)for(let r=0;r<n;r++)weight[r]=Math.max(1,weight[r]-1);}
  else {const q=rnd(100)<8?candidates:best;flip(q[rnd(q.length)]);}
  T.moves++;
 }
 if(!bad.length&&T.moves>0){const W=C.map((_,j)=>j).filter(j=>active[j]);if(W.length!==n/3||new Set(W.flatMap(j=>C[j])).size!==n)throw Error("original replay");return {status:"WITNESS",W,T};}
 return {status:"UNKNOWN",T,...(opts.retainAnchor?{anchor:bestAnchor}: {})};
}
module.exports={repair};

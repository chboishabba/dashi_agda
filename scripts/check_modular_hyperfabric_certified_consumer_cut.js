#!/usr/bin/env node
"use strict";
function regression(){
 let checks=0;const ck=b=>{if(!b)throw Error("check "+checks);checks++};
 // Synthetic 3-state weighted transition system; no search or unknown inputs.
 // Each transition has multiplicity 1, either sign; each terminal accepts
 // or discards the path. The frontier bound follows from binary branching.
 function graph(h,seed){
   const steps=[];let s=seed;
   const rnd=n=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return s%n};
   for(let t=0;t<h;t++)steps.push(Array.from({length:3},()=>Array.from({length:2},()=>({to:rnd(3),neg:!!rnd(2)}))));
   return {h,steps,accept:[true,false,true]};
 }
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], swap=a=>[a[1],a[0]];
 function exact(g){const memo=new Map();function f(t,s){const k=t*3+s;if(memo.has(k))return memo.get(k);let x;if(t===g.h)x=g.accept[s]?[1n,0n]:[0n,0n];else{x=[0n,0n];for(const e of g.steps[t][s]){let y=f(t+1,e.to);x=add(x,e.neg?swap(y):y)}}memo.set(k,x);return x}return {v:f(0,0),visits:memo.size}}
 function cut(g,depth){const memo=new Map();let stopped=0;
  function f(t,s){const k=t*3+s;if(memo.has(k))return memo.get(k);let x;
    if(t===g.h){let z=g.accept[s]?1n:0n;x=[[z,z],[0n,0n]]}
    else if(t===depth){let cap=1n<<BigInt(g.h-t);x=[[0n,cap],[0n,cap]];stopped++;}
    else{x=[[0n,0n],[0n,0n]];for(const e of g.steps[t][s]){let y=f(t+1,e.to);if(e.neg)y=swap(y);x=[add(x[0],y[0]),add(x[1],y[1])]}}
    memo.set(k,x);return x
  }return {v:f(0,0),visits:memo.size,stopped}
 }
 function enumerate(g){let p=0n,n=0n;function walk(t,s,neg){if(t===g.h){if(g.accept[s]){if(neg)n++;else p++}return}for(const e of g.steps[t][s])walk(t+1,e.to,neg!==e.neg)}walk(0,0,false);return [p,n]}
 for(let h=0;h<=12;h++)for(let s=1;s<=24;s++){
  const g=graph(h,s),e=exact(g),truth=enumerate(g);ck(e.v[0]===truth[0]&&e.v[1]===truth[1]);let old=null;
  for(let d=0;d<=h;d++){const c=cut(g,d);for(let j=0;j<2;j++){ck(c.v[j][0]<=truth[j]&&truth[j]<=c.v[j][1]);if(old)ck(old.v[j][0]<=c.v[j][0]&&c.v[j][1]<=old.v[j][1])}ck(c.v[0][0]-c.v[1][1]<=truth[0]-truth[1]&&truth[0]-truth[1]<=c.v[0][1]-c.v[1][0]);ck(c.visits<=e.visits);old=c;}
  ck(old.v[0][0]===old.v[0][1]&&old.v[1][0]===old.v[1][1]);
 }
 const g=graph(128,121),e=exact(g),c=cut(g,4);ck(c.visits<e.visits);ck(c.stopped>0);ck(c.v.every((b,j)=>b[0]<=e.v[j]&&e.v[j]<=b[1]));
 return {checks,large:{horizon:g.h,cutVisits:c.visits,fullVisits:e.visits,frontier:c.stopped}};
}
console.log(JSON.stringify(regression()));

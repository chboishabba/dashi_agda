#!/usr/bin/env node
"use strict";
// Synthetic graph-native dynamic program; no recovery/search of unknown inputs.
const assert=require("node:assert/strict");
let checks=0;
function check(x){assert.ok(x);checks++;}
const mod=(x,q)=>((x%q)+q)%q;
const center=(x,q)=>mod(x+q/2n,q)-q/2n;
function atom(a){return {r:a,m:a,w:0n,p:0n,z:0n,l:1n,n:1n,e:a*a};}
function merge(a,b,q){
 const r=center(a.r+b.r,q),w=(a.r+b.r-r)/q;
 return {r,m:a.m+b.m,w:a.w+b.w+w,p:a.p+b.p+(w>0n?1n:0n),
 z:a.z+b.z+(w<0n?1n:0n),l:a.l+b.l,n:1n+a.n+b.n,e:a.e+b.e};
}
function table(g,q){
 const t=[];let updates=0,reads=0;
 for(const c of g){
  if("a"in c)t.push(atom(c.a));
  else{assert.ok(Number.isInteger(c.l)&&Number.isInteger(c.r)&&c.l>=0&&c.r>=0&&c.l<t.length&&c.r<t.length);
   t.push(merge(t[c.l],t[c.r],q));reads+=2;}
  updates++;
 }
 return {t,updates,reads};
}
// Independent occurrence enumeration: no calls to the memo merge.
function expand(g,i,q){
 const c=g[i];if("a"in c)return {r:c.a,m:c.a,w:0n,p:0n,z:0n,l:1n,n:1n,e:c.a*c.a};
 const a=expand(g,c.l,q),b=expand(g,c.r,q);
 const s=a.r+b.r,h=q/2n;
 const w=s>h?1n:s< -h?-1n:0n;
 return {r:s-q*w,m:a.m+b.m,w:a.w+b.w+w,p:a.p+b.p+(w===1n?1n:0n),
 z:a.z+b.z+(w===-1n?1n:0n),l:a.l+b.l,n:a.n+b.n+1n,e:a.e+b.e};
}
let seed=123456789;
function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
for(const q of [5n,7n,11n,17n]){
 for(let k=0;k<250;k++){
  const g=[{a:BigInt(rand(Number(q)))-q/2n}];let forks=0;
  for(let i=1;i<18;i++){
   if(rand(3)===0)g.push({a:BigInt(rand(Number(q)))-q/2n});
   else{g.push({l:rand(i),r:rand(i)});forks++;}
  }
  const {t,updates,reads}=table(g,q);
  check(updates===g.length);check(reads===2*forks);
  for(let i=0;i<g.length;i++){
   const a=t[i],b=expand(g,i,q);
   check(Object.keys(a).every(k=>a[k]===b[k]));
   check(a.m===a.r+q*a.w);check(a.w===a.p-a.z);
   check(a.n===2n*a.l-1n);
  }
 }
}
// No occurrence expansion here; closed-form comparison only.
const g=[{a:2n}];
for(let i=1;i<=256;i++)g.push({l:i-1,r:i-1});
const deep=table(g,5n);
for(let d=0;d<=256;d++){
 const x=deep.t[d],m=1n<<BigInt(d);
 check(x.l===m);check(x.n===2n*m-1n);check(x.m===2n*m);
 check(x.e===4n*m);check(x.m===x.r+5n*x.w);
}
check(deep.updates===257);check(deep.reads===512);
for(const bad of [[{l:0,r:0}],[{a:0n},{l:-1,r:0}],[{a:0n},{l:0,r:2}]]){
 let refused=false;try{table(bad,5n);}catch(e){refused=true;}check(refused);
}
console.log("PASS",checks,"assertions; 1000 finite graphs; depth 256 compact only");

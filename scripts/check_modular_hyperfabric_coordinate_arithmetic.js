#!/usr/bin/env node
"use strict";
// Synthetic ring arithmetic and coordinate provenance only. No search.
function regression(){
 let checks=0;const check=x=>{if(!x)throw Error("assertion "+checks);checks++};
 const center=(x,q)=>((x+Math.floor(q/2))%q+q)%q-Math.floor(q/2);
 const join=(a,b,q)=>{const r=center(a+b,q);return {r,w:(a+b-r)/q};};
 function product(a,b,q){const d=a.length;const raw=Array(d).fill(0),res=Array(d).fill(0),carry=Array(d).fill(0);
  const terms=[];for(let i=0;i<d;i++)for(let j=0;j<d;j++){
   const k=(i+j)%d,sign=i+j>=d?-1:1,x=sign*a[i]*b[j],r=center(x,q),w=(x-r)/q;
   const z=join(res[k],r,q);raw[k]+=x;res[k]=z.r;carry[k]+=w+z.w;
   terms.push({i,j,k,sign,x,r,w,addCarry:z.w});}
  return {raw,res,carry,terms};}
 function independent(a,b,q){let d=a.length,t=Array(2*d-1).fill(0);for(let i=0;i<d;i++)for(let j=0;j<d;j++)t[i+j]+=a[i]*b[j];return Array.from({length:d},(_,k)=>center(t[k]-(t[k+d]||0),q));}
 const eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
 let seed=3123;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 for(const q of [5,7,11,17])for(const d of [2,3,4,8])for(let t=0;t<120;t++){
   const a=Array.from({length:d},()=>rand(q)-Math.floor(q/2)),b=Array.from({length:d},()=>rand(q)-Math.floor(q/2)),c=Array.from({length:d},()=>rand(q)-Math.floor(q/2));
   const p=product(a,b,q);check(eq(p.res,independent(a,b,q)));check(eq(p.res,product(b,a,q).res));
   check(eq(product(p.res,c,q).res,product(a,product(b,c,q).res,q).res));
   check(eq(product(a,b.map((v,i)=>center(v+c[i],q)),q).res,p.res.map((v,i)=>center(v+product(a,c,q).res[i],q))));
   check(p.terms.length===d*d);
   for(let k=0;k<d;k++)check(p.raw[k]===p.res[k]+q*p.carry[k]);
   for(const t of p.terms){check(t.x===t.r+q*t.w);check(t.sign===(t.i+t.j>=d?-1:1));}
 }
 return checks;
}
if(require.main===module)console.log("PASS",regression());

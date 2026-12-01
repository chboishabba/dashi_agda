#!/usr/bin/env node
"use strict";
// Supplied smooth synthetic triangular products; bounded explicit reopen.
function regression(){
 let checks=0;const ck=x=>{if(!x)throw Error("assert "+checks);checks++};
 const primes=[2n,3n,5n,7n,11n],zero=()=>primes.map(()=>0n);
 const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 const add=(a,b)=>a.map((x,i)=>x+b[i]);
 const bits=x=>BigInt((x<0n?-x:x).toString(2).length);
 const product=e=>e.reduce((x,k,i)=>x*primes[i]**k,1n);
 const factor=x=>{if(x<0n)x=-x;if(x===0n)throw Error("zero");let e=primes.map(p=>{let k=0n;while(x%p===0n){x/=p;k++}return k});if(x!==1n)throw Error("outside atlas");return e;};
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b){[a,b]=[b,a%b]}return a};
 const merge=(a,b)=>[a[0]*b[0],a[1]*b[1],a[2]*b[1]+a[0]*b[2]];
 const scale=(s,t)=>t.map(x=>s*x);
 const ratio=(a,b)=>a[1]>0n&&b[1]>0n&&a[0]*b[1]===b[0]*a[1]&&a[2]*b[1]===b[2]*a[1];
 function evaluate(g){
   const t=[];let localFactors=0,lookups=0;
   for(const c of g){if(c.a){t.push({v:c.a,e:zero(),local:zero()});}
    else {const l=t[c.l],r=t[c.r];lookups+=2;const a=factor(l.v[0]),b=factor(r.v[1]),f=a.map((x,i)=>x<b[i]?x:b[i]),k=product(f);
      if(l.v[0]%k||r.v[1]%k)throw Error("nonexact");
      t.push({v:merge([l.v[0]/k,l.v[1],l.v[2]],[r.v[0],r.v[1]/k,r.v[2]]),e:add(add(l.e,r.e),f),local:f});localFactors++;
    }}
   return {t,localFactors,lookups};
 }
 // Conservative output magnitude preflight. No prime powers allocated
 // when the requested output exceeds the caller's declared bit limit.
 function reopen(x,cap){
   const upper=x.e.reduce((s,k,i)=>s+k*bits(primes[i]),0n);
   const coord=x.v.reduce((m,z)=>bits(z)>m?bits(z):m,0n);
   if(upper+coord>cap)throw Error("reopen budget");
   return scale(product(x.e),x.v);
 }
 let seed=127531;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 for(let k=0;k<150;k++){
   const g=[];for(let j=0;j<6;j++){let p=product(primes.map(()=>BigInt(rand(4)))),q=product(primes.map(()=>BigInt(rand(4))));if(rand(2))p=-p;g.push({a:[p,q,BigInt(rand(101)-50)]});}
   for(let j=6;j<24;j++)g.push({l:rand(j),r:rand(j)});
   const t=evaluate(g),fine=[];
   for(let j=0;j<g.length;j++){const c=g[j],x=t.t[j];fine.push(c.a??merge(fine[c.l],fine[c.r]));ck(eq(reopen(x,100000n),fine[j]));ck(ratio(fine[j],x.v));if(!c.a){const l=t.t[c.l],r=t.t[c.r];ck(product(x.local)===gcd(l.v[0],r.v[1]));ck(eq(x.e,add(add(l.e,r.e),x.local)));}}
   ck(t.lookups===36&&t.localFactors===18);
 }
 const g=[{a:[2n,2n,0n]}];for(let i=1;i<=256;i++)g.push({l:i-1,r:i-1});
 const {t,lookups,localFactors}=evaluate(g);for(let d=0;d<=256;d++){ck(eq(t[d].v,[2n,2n,0n]));ck(t[d].e[0]===(1n<<BigInt(d))-1n);ck(t[d].e.slice(1).every(x=>x===0n));}
 let refused=false;try{reopen(t[256],1000000n)}catch(e){refused=true}ck(refused);ck(eq(reopen(t[8],1000n),[1n<<256n,1n<<256n,0n]));
 return {checks,deep:{nodes:g.length,lookups,localFactors,exponentBits:bits(t[256].e[0]).toString(),scaleBits:(1n<<256n).toString(),compactBits:t[256].v.reduce((s,x)=>s+bits(x),0n).toString()}};
}
console.log(JSON.stringify(regression()));

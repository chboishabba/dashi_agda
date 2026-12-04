#!/usr/bin/env node
"use strict";
// Supplied synthetic triangular products, not recovery or factor search on unknown sources.
function regression(){
 let checks=0;const ck=x=>{if(!x)throw Error("assert "+checks);checks++};
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b){[a,b]=[b,a%b]}return a};
 const merge=(a,b)=>[a[0]*b[0],a[1]*b[1],a[2]*b[1]+a[0]*b[2]];
 const scale=(g,t)=>t.map(x=>g*x),eq=(a,b)=>a.every((x,i)=>x===b[i]);
 const cut=(l,r)=>{const g=gcd(l[0],r[1]);if(g===0n)throw Error("zero factor");return {g,t:merge([l[0]/g,l[1],l[2]],[r[0],r[1]/g,r[2]])}};
 // Independent prime-coordinate intersection for bounded source factors.
 const primes=[2n,3n,5n,7n,11n];
 const factor=(x)=>{if(x<0n)x=-x;return primes.map(p=>{let k=0;while(x%p===0n){x/=p;k++}return k})};
 const prod=f=>f.reduce((z,e,i)=>z*primes[i]**BigInt(e),1n);
 let seed=986123;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const leaf=()=>{let p=prod(primes.map(()=>rand(4))),q=prod(primes.map(()=>rand(4)));if(rand(2))p=-p;return [p,q,BigInt(rand(101)-50)]};
 for(let k=0;k<1000;k++){const a=leaf(),b=leaf(),c=cut(a,b);ck(eq(merge(a,b),scale(c.g,c.t)));ck(c.g===prod(factor(a[0]).map((e,i)=>Math.min(e,factor(b[1])[i]))));ck(eq(merge(scale(7n,a),scale(11n,b)),scale(77n,merge(a,b))))}
 let largest={raw:0,compact:0,nodes:0};
 for(let k=0;k<160;k++){
  const g=[];for(let i=0;i<8;i++)g.push({a:leaf()});
  for(let i=8;i<32;i++)g.push({l:rand(i),r:rand(i)});
  const raw=[],tab=[];for(const c of g){if(c.a){raw.push(c.a);tab.push({t:c.a,w:1n})}else{const l=tab[c.l],r=tab[c.r],v=cut(l.t,r.t);raw.push(merge(raw[c.l],raw[c.r]));tab.push({t:v.t,w:l.w*r.w*v.g});}let n=raw.length-1;ck(eq(raw[n],scale(tab[n].w,tab[n].t)));ck(tab[n].w>0n)}
  // Reverse topological scheduling of independent recursive children,
  // always preserving left/right at the join.
  function read(i,m){if(m.has(i))return m.get(i);const c=g[i];let v;if(c.a)v={t:c.a,w:1n};else{const r=read(c.r,m),l=read(c.l,m),z=cut(l.t,r.t);v={t:z.t,w:l.w*r.w*z.g}}m.set(i,v);return v}
  const last=read(31,new Map());ck(eq(last.t,tab[31].t)&&last.w===tab[31].w);
  const bits=t=>t.reduce((s,x)=>s+(x<0n?-x:x).toString(2).length,0);
  const rawBits=bits(raw[31]),compactBits=bits(last.t);if(rawBits>largest.raw)largest={raw:rawBits,compact:compactBits,nodes:g.length};
 }
 ck(!eq(merge([2n,3n,1n],[5n,7n,4n]),merge([5n,7n,4n],[2n,3n,1n])));
 return {checks,largest};
}
console.log(JSON.stringify(regression()));

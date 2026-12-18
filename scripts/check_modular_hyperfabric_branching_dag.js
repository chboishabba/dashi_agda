#!/usr/bin/env node
// Synthetic modular DAG structure and path controls; no cryptanalytic search.
"use strict";
const assert = require("node:assert/strict");
let checks=0;
const check=x=>{assert.ok(x); checks++;};
const mod=(x,q)=>((x%q)+q)%q;
const center=(x,q)=>mod(x+Math.floor(q/2),q)-Math.floor(q/2);
function leaf(g,a){g.push({a});return g.length-1;}
function join(g,l,r){assert.ok(l<g.length&&r<g.length);g.push({l,r});return g.length-1;}
function expand(g,i,p=""){const x=g[i];return "a"in x?[[p,i,x.a]]:[...expand(g,x.l,p+"L"),...expand(g,x.r,p+"R")];}
function read(g,i,q){const x=g[i];if("a"in x)return {r:x.a,w:0,m:x.a,n:1};
 const l=read(g,x.l,q),r=read(g,x.r,q),v=center(l.r+r.r,q),w=(l.r+r.r-v)/q;
 return {r:v,w:l.w+r.w+w,m:l.m+r.m,n:1+l.n+r.n};}
for(const q of [5,7,11,17]){
 const h=Math.floor(q/2);
 for(let a=-h;a<=h;a++)for(let b=-h;b<=h;b++){
  const g=[],u=leaf(g,a),v=leaf(g,b),x=join(g,u,v),y=join(g,v,u),z=join(g,x,x);
  const A=read(g,x,q),B=read(g,y,q),C=read(g,z,q);
  check(A.r===B.r&&A.m===B.m&&A.w===B.w);
  check(C.m===C.r+q*C.w);
  check(C.n===7&&g.length===5);
  const e=expand(g,z);
  check(e.length===4&&e[0][1]===e[2][1]&&e[0][0]!==e[2][0]);
  check(e.reduce((s,t)=>s+t[2],0)===C.m);
  if(a!==b)check(expand(g,x).map(t=>t[2]).join(",")!==expand(g,y).map(t=>t[2]).join(","));
 }
}
for(let depth=0;depth<=12;depth++){
 const g=[],u=leaf(g,2);let i=u;
 for(let j=0;j<depth;j++)i=join(g,i,i);
 const x=read(g,i,5);
 check(g.length===depth+1);
 check(x.n===2**(depth+1)-1);
 check(x.m===2**depth*2);
 check(x.m===x.r+5*x.w);
}
console.log("PASS",checks,"synthetic DAG checks");

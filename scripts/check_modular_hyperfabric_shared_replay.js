#!/usr/bin/env node
// Synthetic shared-history accounting; no cryptographic instance or decoder.
"use strict";
const assert = require("node:assert/strict");
let checks = 0;
function check(x) { assert.ok(x); checks++; }
function clock(n) {
  const d = [];
  while(n) { let r = n % 3n; if(r === 2n) r = -1n; d.push(r); n = (n-r)/3n; }
  return d;
}
function decode(d) { return d.reduceRight((n,r)=>3n*n+r,0n); }
function leaf(x) { return {x}; }
function join(l,r) { return {l,r}; }
function nodes(t) { return "x" in t ? 1 : 1+nodes(t.l)+nodes(t.r); }
function leaves(t) { return "x" in t ? [t.x] : [...leaves(t.l),...leaves(t.r)]; }
function run(seed,k,d,src) {
  let t=seed;
  for(let i=0;i<d;i++) t=join(t,leaf(src(k+i)));
  return t;
}
for(let n=0;n<=200;n++) {
  check(decode(clock(BigInt(n)))===BigInt(n));
}
for(let b=1;b<=7;b++) {
  let seed=leaf(0);
  for(let j=1;j<b;j++) seed=join(seed,leaf(j%5));
  const base=nodes(seed);
  for(let mode=0;mode<3;mode++) {
    const src=i=>(i*mode+1)%5;
    const states=[seed];
    let snapshot=base;
    for(let n=1;n<=48;n++) {
      states.push(join(states[n-1],leaf(src(n-1))));
      snapshot+=nodes(states[n]);
      check(states[n].l===states[n-1]);
      check(nodes(states[n])===base+2*n);
      check(snapshot===(n+1)*(base+n));
      for(let k=0;k<=n;k++) {
        check(JSON.stringify(leaves(run(states[k],k,n-k,src)))===JSON.stringify(leaves(states[n])));
      }
    }
  }
}
console.log("PASS",checks,"synthetic structural and replay checks");

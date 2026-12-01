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


function signedFloorCostRegression(){
  const assert=(ok,msg)=>{if(!ok)throw Error(msg);checks++};
  let checks=0;
  const bits=x=>BigInt((x<0n?-x:x).toString(2).length);
  const floor=(t,b)=>{if(b<=0n)throw Error("nonpositive denominator");let q=t/b,r=t%b;if(r<0n){q--;r+=b}return [q,r]};
  // Non-secret fixed triangular recurrence. The actual local cross-factor
  // is the supplied positive denominator, never an unknown-factor oracle.
  // The plan is explicitly serialized; each witness stores local factor,
  // compact signed coordinate, and cumulative exponent, not expanded Q.
  function produce(b,a,d){
    const graph=[{atom:[String(b),String(b),String(a)]}];
    const receipt=[{t:String(a),e:"0",factor:"1"}];
    let t=a,e=0n;
    for(let i=1;i<=d;i++){
      graph.push({l:i-1,r:i-1});
      t+=t;e=e+e+1n;
      receipt.push({t:String(t),e:String(e),factor:String(b)});
    }
    const [q,r]=floor(t,b);
    return JSON.stringify({graph,receipt,result:[String(q),String(r)]});
  }
  function verify(wire){
    const x=JSON.parse(wire),g=x.graph,w=x.receipt;
    if(!Array.isArray(g)||!Array.isArray(w)||g.length!==w.length||!g.length||g.length>4097)throw Error("shape");
    const integer=s=>{if(typeof s!=="string"||!/^(-?[1-9][0-9]*|0)$/.test(s)||s.length>8192)throw Error("integer");return BigInt(s)};
    const [p,b,a]=g[0].atom.map(integer);
    if(p!==b||b<=1n||integer(w[0].t)!==a||integer(w[0].e)!==0n||integer(w[0].factor)!==1n)throw Error("atom");
    // Independent exact cross-product and scale ledger verification. All
    // references are fixed by this deliberately restricted family.
    for(let i=1;i<g.length;i++){
      if(g[i].l!==i-1||g[i].r!==i-1)throw Error("reference");
      const prev=w[i-1],cur=w[i],t=integer(prev.t),u=integer(cur.t),e=integer(prev.e),f=integer(cur.e);
      if(integer(cur.factor)!==b||b*u!==t*b+b*t||f!==e+e+1n)throw Error("join");
    }
    const last=w[w.length-1],t=integer(last.t),q=integer(x.result[0]),r=integer(x.result[1]);
    if(q*b+r!==t||r<0n||r>=b)throw Error("floor");
    return {b,a,d:g.length-1,t,e:integer(last.e),q,r};
  }
  const refuse=x=>{try{verify(JSON.stringify(x));return false}catch{return true}};
  const merge=(l,r)=>[l[0]*r[0],l[1]*r[1],l[2]*r[1]+l[0]*r[2]];
  const samples=[];
  for(const b of [2n,3n,5n,7n,11n])for(const a of [-17n,-3n,-1n,0n,1n,3n,17n]){
    for(const d of [0,1,2,3,4,8,12,16,32,64,128,256,512]){
      const wire=produce(b,a,d),v=verify(wire);
      const n=1n<<BigInt(d),direct=a*n,[q,r]=floor(direct,b);
      assert(v.t===direct&&v.e===n-1n,"closed form");
      assert(v.q===q&&v.r===r,"direct rational baseline");
      assert(v.q*b<=direct&&direct<(v.q+1n)*b,"strict floor interval");
      if(d<=12){
        let raw=[b,b,a];
        for(let i=0;i<d;i++)raw=merge(raw,raw);
        const scale=b**v.e;
        assert(raw[0]===scale*b&&raw[1]===scale*b&&raw[2]===scale*v.t,"expanded exact");
        assert(floor(raw[2],raw[1])[0]===q,"expanded floor");
        assert(bits(raw[1])>=n+1n,"raw denominator lower bound");
      }
      if(d>=1){
        for(const mutate of [
          x=>{x.receipt[d].t=String(v.t+1n)},
          x=>{x.receipt[d].e=String(v.e+1n)},
          x=>{x.receipt[d].factor=String(b+1n)},
          x=>{x.graph[d].r=d},
          x=>{x.result[0]=String(q+1n)},
          x=>{x.result[1]=String(b)}
        ]){
          const x=JSON.parse(wire);mutate(x);assert(refuse(x),"mutated receipt accepted");
        }
      }
      if(b===3n&&a===-17n&&[8,16,32,64,128,256,512].includes(d)){
        const x=JSON.parse(wire);
        samples.push({depth:d,graphBytes:JSON.stringify(x.graph).length,receiptBytes:JSON.stringify(x.receipt).length,outputBytes:JSON.stringify(x.result).length,fullWireBytes:wire.length,outputMagnitudeBits:String(bits(q)),rawDenominatorBitLowerBound:String(n+1n),directInputBytes:JSON.stringify([String(b),String(a),d]).length});
      }
    }
  }
  return {checks,samples,scope:"ASCII serialized full graph, witness table and output; not runtime/RSS; direct rational baseline has the same polynomial-size output and no exponential materialization"};
}
console.log(JSON.stringify({deferred:regression(),signedFloorCost:signedFloorCostRegression()}));

// Bounded Savitch differential diagnostic; logical bit ledger, not physical JS heap.
// Source executed in V8, no CI. Classical midpoint/quotient methods; DASHI integration.
function campaign(){
"use strict";
const fail=m=>{throw Error(m)}, assert=(v,m)=>{if(!v)fail(m)};
const bits=n=>Math.max(1,Math.ceil(Math.log2(n)));
const count=n=>{let c=0;while(n){n&=n-1n;c++;}return c};
function codec(w,a,m,phase,sparse){
 const x=BigInt(a)^BigInt(m), r=bits(w), t=bits(w+1), z=count(x);
 if(sparse && t+z*r<w){
   let payload=BigInt(z);for(let j=0;j<w;j++)if((x>>BigInt(j))&1n)payload=(payload<<BigInt(r))|BigInt(j);
   return {code:(payload<<2n)|2n|BigInt(phase),width:2+t+z*r};
 }
 return {code:(BigInt(m)<<2n)|BigInt(phase),width:2+w};
}
function decode(w,a,f){
 let p=f.code>>2n;const phase=Number(f.code&1n);
 if(!(f.code&2n))return [Number(p),phase];
 const r=bits(w),t=bits(w+1),z=(f.width-2-t)/r,mask=(1n<<BigInt(r))-1n;let x=0n;
 for(let j=0;j<z;j++){const pos=Number(p&mask);assert(pos<w,"bad delta position");x|=1n<<BigInt(pos);p>>=BigInt(r);}
 assert(Number(p)===z&&count(x)===z,"bad delta count");
 return [Number(BigInt(a)^x),phase];
}
function oracle(N,edge,a,b,k){
 let s=new Set([a]);for(let d=0;d<2**k;d++){const t=new Set(s);for(const x of s)for(let y=0;y<N;y++)if(edge(x,y))t.add(y);s=t;}return s.has(b);
}
function solve(N,edge,A,B,K,mode,cap=2000000){
 const w=bits(N),dw=bits(K+2),lw=bits(w+3), stack=[];
 let steps=0,peak=0,peakFrames=0,peakAux=0,scans=0,peakPayload=0,sparseCount=0; 
 const tick=()=>{if(++steps>cap)throw Error("cap")};
 function push(a,b,m,p){
  if(mode==="full")stack.push({a,b,m,p,width:3*w+1});
  else {const f=codec(w,a,m,p,mode==="delta");stack.push(f);if(f.code&2n)sparseCount++;}
  measure();
 }
 function measure(){
  // Logical frame payload plus root endpoints, loop/reopen scratch,
  // length tags (packed modes), and depth counters. Not JS heap/RSS.
  const payload=stack.reduce((x,f)=>x+f.width,0);
  const aux=8*w+4*dw+8+(mode==="full"?0:stack.length*lw);
  peakPayload=Math.max(peakPayload,payload);peak=Math.max(peak,payload+aux);
  peakAux=Math.max(peakAux,aux);peakFrames=Math.max(peakFrames,stack.length);
 }
 function reopen(depth){
  if(mode==="full"){
   if(!depth)return [A,B];
   const f=stack[depth-1];
   return f.p===0?[f.a,f.m]:[f.m,f.b];
  }
  let a=A,b=B;
  for(let i=0;i<depth;i++){
   tick();scans++;const f=stack[i];const [m,p]=mode==="full"?[f.m,f.p]:decode(w,a,f);
   if(mode==="full")assert(f.a===a&&f.b===b,"full endpoint mismatch");
   if(p===0)b=m;else a=m;
  }
  return [a,b];
 }
 let result=false,down=true;
 try {
 measure();
 while(true){
  tick();
  if(down){
   const [a,b]=reopen(stack.length);
   if(stack.length===K){result=a===b||edge(a,b);down=false;}
   else push(a,b,0,0);
  }else{
   if(!stack.length)return {result,steps,peak,peakPayload,peakAux,peakFrames,scans,sparseCount};
   const [a,b]=reopen(stack.length-1),f=stack.pop();
   const [m,p]=mode==="full"?[f.m,f.p]:decode(w,a,f);
   if(p===0&&result){push(a,b,m,1);down=true;}
   else if(p===1&&result){result=true;}
   else if(m+1<N){push(a,b,m+1,0);down=true;}
   else result=false;
  }
 }
 }catch(e){if(e.message==="cap")return {result:null,steps,peak,peakPayload,peakAux,peakFrames,scans,sparseCount};throw e;}
}
function memo(N,edge,a,b,k){
 const cache=new Map();function go(x,y,d){const key=(d*N+x)*N+y;if(cache.has(key))return cache.get(key);
 let v=false;if(!d)v=x===y||edge(x,y);else for(let m=0;m<N&&!v;m++)v=go(x,m,d-1)&&go(m,y,d-1);
 cache.set(key,v);return v;}return {result:go(a,b,k),cells:cache.size};
}
function machine(Q,L,rules){
 const base=2**L,N=Q*L*base;
 const id=(q,h,t)=>(q*L+h)*base+t;
 const unpack=i=>[Math.floor(i/(L*base)),Math.floor(i/base)%L,i%base];
 const edge=(i,j)=>{const [q,h,t]=unpack(i);return rules[q][(t>>h)&1].some(([q2,b,d])=>h+d>=0&&h+d<L&&id(q2,h+d,(t&~(1<<h))|(b<<h))===j);};
 return {N,id,unpack,edge};
}
function quotient(N,edge,key,goal){
 const classes=Array.from({length:N},(_,i)=>key(i));const K=Math.max(...classes)+1;
 const sig=Array(K).fill(null),g=Array(K).fill(null);
 for(let i=0;i<N;i++){
  const q=key(i),s=Array.from(new Set(Array.from({length:N},(_,j)=>j).filter(j=>edge(i,j)).map(key))).sort((a,b)=>a-b).join(",");
  if(sig[q]===null){sig[q]=s;g[q]=goal(i);}else if(sig[q]!==s||g[q]!==goal(i))return null;
 }
 return {N:K,edge:(i,j)=>sig[i].split(",").filter(Boolean).map(Number).includes(j),goal:j=>g[j]};
}
let checks=0,codecChecks=0,graphQueries=0,machineQueries=0,quotientChecks=0,capRefusals=0;const peaks={full:0,mid:0,delta:0},payloads={full:0,mid:0,delta:0};let reduced=0,deltaReduced=0;
for(let w=1;w<=7;w++)for(let a=0;a<2**w;a++)for(let m=0;m<2**w;m++)for(let p=0;p<2;p++){const f=codec(w,a,m,p,true);const d=decode(w,a,f);assert(d[0]===m&&d[1]===p,"codec");codecChecks++;}
function trial(N,edge,a,b,k){
 const expected=oracle(N,edge,a,b,k);let s={};
 for(const mode of ["full","mid","delta"]){let r=solve(N,edge,a,b,k,mode);assert(r.result===expected,"reachability "+mode);s[mode]=r;checks++;peaks[mode]=Math.max(peaks[mode],r.peak);payloads[mode]=Math.max(payloads[mode],r.peakPayload);}
 assert(memo(N,edge,a,b,k).result===expected,"memo");checks++;
 if(s.mid.peak<s.full.peak)reduced++;if(s.delta.peak<s.mid.peak)deltaReduced++;
}
for(let N=1;N<=3;N++)for(let mask=0;mask<2**(N*N);mask++){const edge=(a,b)=>Boolean(mask&(1<<(a*N+b)));for(let a=0;a<N;a++)for(let b=0;b<N;b++)for(let k=0;k<=2;k++){trial(N,edge,a,b,k);graphQueries++;}}
let seed=369;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n);}
for(let j=0;j<12;j++){
 const Q=2,L=1+j%2,rules=Array.from({length:Q},()=>Array.from({length:2},()=>Array.from({length:1+rnd(2)},()=>[rnd(Q),rnd(2),rnd(3)-1])));
 const m=machine(Q,L,rules);for(let t=0;t<5;t++){trial(m.N,m.edge,rnd(m.N),rnd(m.N),Math.min(3,bits(m.N)));machineQueries++;}
}
const rules=[[[[1,0,0],[0,1,0]],[[1,0,0],[0,1,0]]],[[[1,0,0]],[[1,1,0]]]];
const M=machine(2,3,rules),key=i=>M.unpack(i)[0],goal=i=>key(i)===1,Q=quotient(M.N,M.edge,key,goal);
assert(Q!==null,"valid quotient");
for(let i=0;i<M.N;i++)for(let k=0;k<4;k++){const literal=Array.from({length:M.N},(_,j)=>j).some(j=>goal(j)&&oracle(M.N,M.edge,i,j,k));const coarse=oracle(Q.N,Q.edge,key(i),1,k);assert(literal===coarse,"quotient");quotientChecks++;}
const bad=machine(2,1,[[[[1,0,0]],[[0,1,0]]],[[[1,0,0]],[[1,1,0]]]]);
assert(quotient(bad.N,bad.edge,i=>bad.unpack(i)[0],i=>bad.unpack(i)[0]===1)===null,"spurious edge quotient");quotientChecks++;
assert(quotient(M.N,M.edge,key,i=>M.unpack(i)[2]===0)===null,"target collision");quotientChecks++;
assert(solve(8,()=>false,0,7,5,"delta",2).result===null,"cap refusal");capRefusals++;
// Dense midpoint residuals are not guaranteed small. This is a codec
// counterexample, not a lower bound on all possible decision procedures.
const dense=codec(24,0,2**24-1,0,true);assert(dense.width===26,"dense fallback");
const structured=[];
function structuredTrial(name,N,edge,a,b,k){
 const want=oracle(N,edge,a,b,k);assert(want,"structured positive fixture");
 const row={name,N,k};
 for(const mode of ["full","mid","delta"]){
  const r=solve(N,edge,a,b,k,mode);
  assert(r.result===want,"structured "+mode);
  row[mode]={peak:r.peak,payload:r.peakPayload,steps:r.steps,scans:r.scans};
 }
 assert(memo(N,edge,a,b,k).result===want,"structured memo");
 assert(row.delta.peak<row.mid.peak&&row.mid.peak<row.full.peak,"structured compression");
 structured.push(row);
}
for(const w of [8,12,16])structuredTrial("implicit short chain",2**w,(a,b)=>a<2&&b===a+1,0,2,4);
// Genuine bounded tape with two nondeterministic local write choices.
const wide=machine(2,8,[[[[0,1,0],[0,0,1]],[[0,1,0],[1,0,0]]],[[[1,0,0]],[[1,1,0]]]]);
structuredTrial("8-cell bounded binary tape",wide.N,wide.edge,wide.id(0,0,0),wide.id(0,0,1),4);

return {checks,codecChecks,graphQueries,machineQueries,quotientChecks,capRefusals,peaks,payloads,midPeakReducedQueries:reduced,deltaPeakReducedQueries:deltaReduced,denseFallbackBits:dense.width,structured};
}
console.log(JSON.stringify(campaign(), null, 2));

// Observation-relative robust predecessor peeling; classical fixed-point prior art.
// V8 diagnostic, logical bit vectors; not physical heap or universal space proof.
function campaign(apiOnly){
"use strict";
const assert=(x,m)=>{if(!x)throw Error(m)};
const bits=n=>Math.max(1,Math.ceil(Math.log2(n)));
const parity=x=>{let p=0;while(x){x&=x-1;p^=1;}return p;};
function ref(g,x){
 const queue=[x],seen=new Set(queue);
 for(let i=0;i<queue.length;i++){let s=queue[i];if(g.goal(s))return true;for(let j=0;j<g.B;j++){const y=g.next(s,j);if(y>=0&&!seen.has(y)){seen.add(y);queue.push(y);}}}
 return false;
}
function peel(g,K,key,cap=1e8){
 let work=0,rounds=0,adds=0,seen=0n,positive=0n;
 const tick=()=>{if(work>=cap)throw "CAP";work++;};
 const bit=x=>{const k=key(x);assert(Number.isInteger(k)&&k>=0&&k<K,"invalid key");return 1n<<BigInt(k);};
 const result=(status,reason,extra={})=>({status,reason,work,rounds,adds,K,registerBits:3*K+6*bits(g.N+1)+3*bits(K+1)+bits(g.B+1)+16,...extra});
 try{
  // Only three persistent K-bit vectors: previous positive, seen, blocked.
  // No per-class rank table, and no graph or edge list.
  for(let round=0;round<=K;round++){
   let blocked=0n;seen=0n;rounds++;
   for(let x=0;x<g.N;x++){
    tick();const b=bit(x);seen|=b;
    if((positive&b)!==0n||g.goal(x))continue;
    let progress=false;
    for(let j=0;j<g.B;j++){
     tick();const y=g.next(x,j);assert(y===-1||(Number.isInteger(y)&&y>=0&&y<g.N),"bad edge");
     if(y>=0&&(positive&bit(y))!==0n){progress=true;break;}
    }
    if(!progress)blocked|=b;
   }
   const next=positive|(seen&~blocked);
   if(next===positive)break;
   positive=next;adds++;
   assert(round<K,"finite growth");
  }
  // The unmarked complement is not automatically an invariant merely
  // because peeling stabilised. Recheck every negative state and edge.
  for(let x=0;x<g.N;x++){
   tick();if((positive&bit(x))!==0n)continue;
   if(g.goal(x))return result("UNKNOWN","unmarked-goal",{obstruction:x});
   for(let j=0;j<g.B;j++){
    tick();const y=g.next(x,j);assert(y===-1||(Number.isInteger(y)&&y>=0&&y<g.N),"bad edge");
    if(y>=0&&(positive&bit(y))!==0n)return result("UNKNOWN","negative-exit",{obstruction:x,successor:y});
   }
  }
  return result("CERTIFIED","closed-complement",{positive});
 }catch(e){if(e==="CAP")return result("UNKNOWN","budget");throw e;}
}
function tape(L,kind){
 const Q=4,W=2**L,N=Q*L*W;
 const id=(q,h,t)=>(q*L+h)*W+t;
 const decode=x=>({q:Math.floor(x/(L*W)),h:Math.floor(x/W)%L,t:x%W});
 const g={N,B:2,goal:x=>decode(x).q===2,next:(x,i)=>{
  const {q,h,t}=decode(x),b=(t>>h)&1;
  if(q>=2)return i===0?x:-1;
  if(i===1)return id(3,h,t); // real nondeterministic dead branch
  if(kind==="local")return b?id(2,h,t):x;
  if(kind==="suffix-or")return b?id(2,h,t):(h+1<L?id(q,h+1,t):id(3,h,t));
  if(kind==="suffix-parity"){const p=q^b;return h+1<L?id(p,h+1,t):id(p?2:3,h,t);}
  if(kind==="left-bit")return h>0?id(q,h-1,t):id(b?2:3,h,t);
  if(kind==="left-pair")return h>1?id(q,h-1,t):h===1?id(q^b,0,t):id((q^b)?2:3,h,t);
  throw Error("unknown machine");
 }};
 return {L,Q,g,id,decode};
}
function obs(model,x,mask,head){
 const {q,h,t}=model.decode(x),suffix=t>>>h;
 let k=head?q*model.L+h:q;
 const features=[(t>>h)&1,Number(suffix!==0),parity(suffix),parity(t)];
 for(let i=0;i<4;i++)if(mask&(1<<i))k=2*k+features[i];
 return k;
}
function acquire(m,cap=1e8,maxK=Infinity){
 let work=0,trials=0,refusedKeys=0,largestRegisters=0;
 // Stream descriptors in increasing class count, no stored candidate list.
 // head adds a finite index; mask selects scanned/suffix OR/suffix parity/
 // whole parity observations. No graph-reference oracle in acquisition.
 for(let K=m.Q;K<=m.Q*m.L*16;K++){
  for(let head=0;head<2;head++)for(let mask=0;mask<16;mask++){
   const c=m.Q*(head?m.L:1)*2**parityCount(mask);
   if(c!==K||c>maxK)continue;
   if(work>=cap)return {status:"UNKNOWN",reason:"budget",work,trials,refusedKeys,largestRegisters};
   const r=peel(m.g,c,x=>obs(m,x,mask,head),cap-work);work+=r.work;trials++;largestRegisters=Math.max(largestRegisters,r.registerBits+bits(m.Q*m.L*16+1)+5);
   if(r.status==="CERTIFIED")return {...r,work,trials,refusedKeys,largestRegisters,head,mask};
   if(r.reason==="budget")return {status:"UNKNOWN",reason:"budget",work,trials,refusedKeys,largestRegisters};
   refusedKeys++;
  }
 }
 return {status:"UNKNOWN",reason:"family-exhausted",work,trials,refusedKeys,largestRegisters};
}
function parityCount(x){let n=0;let z=BigInt(x);while(z){z&=z-1n;n++;}return n;}
if(apiOnly)return {peel,tape,obs,acquire,discoverNormal,ref,parityCount};
let graphChecks=0,identityCases=0,admittedCoarse=0,refusedCoarse=0,negativeControls=0;
for(let N=1;N<=3;N++)for(let e=0;e<2**(N*N);e++)for(let t=0;t<2**N;t++){
 const g={N,B:N,goal:x=>!!(t&(1<<x)),next:(x,j)=>e&(1<<(x*N+j))?j:-1};
 const r=peel(g,N,x=>x);assert(r.status==="CERTIFIED","identity complete");identityCases++;
 for(let x=0;x<N;x++){assert(!!(r.positive&(1n<<BigInt(x)))===ref(g,x),"identity exact");graphChecks++;}
 // Exhaust all binary observation maps including unused class IDs.
 for(let mask=0;mask<2**N;mask++){
  const key=x=>(mask>>x)&1,c=peel(g,2,key);
  if(c.status==="CERTIFIED"){admittedCoarse++;for(let x=0;x<N;x++){assert(!!(c.positive&(1n<<BigInt(key(x))))===ref(g,x),"coarse exact");graphChecks++;}}
  else refusedCoarse++;
 }
}
const cases=[];
let tapeChecks=0;
for(const L of [2,4,6,8,10])for(const kind of ["local","suffix-or","suffix-parity"]){
 const m=tape(L,kind),a=acquire(m,1e8,8*m.Q*L);
 assert(a.status==="CERTIFIED",kind+" acquisition "+L+" "+JSON.stringify(a,(k,v)=>typeof v==="bigint"?v.toString():v));
 const {positive,...receipt}=a;
 const key=x=>obs(m,x,a.mask,a.head);
 // Independent original-machine replay on all small configurations,
 // selected seeds at larger widths, never used by acquisition.
 const samples=L<=4?Array.from({length:m.g.N},(_,x)=>x):[m.id(0,0,0),m.id(0,0,1),m.id(0,L-1,2**L-1),m.id(1,0,2**L-1),m.id(2,0,0),m.id(3,0,0),m.id(0,L-2,1<<(L-1))];
 for(const x of samples){assert(!!(positive&(1n<<BigInt(key(x))))===ref(m.g,x),"original tape reference");tapeChecks++;}
 cases.push({L,kind,N:m.g.N,...receipt,positiveClasses:parityCount(positive)}); // BigInt count below corrected helper
}
const blocked=tape(4,"left-bit"),bad=acquire(blocked);
assert(bad.status==="UNKNOWN"&&bad.reason==="family-exhausted","observation family obstruction");negativeControls++;
const x=blocked.id(0,3,1),y=blocked.id(0,3,2);
assert(obs(blocked,x,15,1)===obs(blocked,y,15,1)&&ref(blocked.g,x)!==ref(blocked.g,y),"max observation collision");negativeControls++;
const low=acquire(tape(4,"suffix-or"),1);assert(low.status==="UNKNOWN"&&low.reason==="budget","cap");negativeControls++;
// Same verdict on every source does not ensure uniform class progress:
// goal node and its non-goal predecessor share a class, which blocks entry.
const all={N:2,B:1,goal:x=>x===1,next:()=>1};
const a=peel(all,1,()=>0);assert(a.status==="UNKNOWN"&&ref(all,0)&&ref(all,1),"rank-level collision");negativeControls++;
// Sparse GF(2) normal support, as in the PNP observation geometry.
// A single extra observation is evaluated by XOR on the actual tape;
// acquisition enumerates support one/two without a candidate list.
function refineKey(model,x,mask,head,row){
 const t=model.decode(x).t;
 return 2*obs(model,x,mask,head)+parity(t&row);
}
function discoverNormal(model,cap=1e8,maxK=16*model.Q*model.L){
 let work=0,trials=0,maxRegisters=0;
 const descriptorBits=2*bits(model.L+1)+8+bits(maxK+1);
 // Prioritize head stratification: failed same-verdict fibres may need it.
 // Search all optional base features and sparse rows in this restricted family.
 for(let width=0;width<=4;width++)for(let weight=1;weight<=2;weight++)
  for(let i=0;i<model.L;i++)for(let j=weight===1?i:i+1;j<(weight===1?i+1:model.L);j++)
   for(let mask=0;mask<16;mask++){
    if(parityCount(mask)!==width)continue;
    const K=2*model.Q*model.L*2**width;if(K>maxK)continue;
    if(work>=cap)return {status:"UNKNOWN",reason:"budget",work,trials,maxRegisters};
    const row=(1<<i)|(1<<j),r=peel(model.g,K,x=>refineKey(model,x,mask,1,row),cap-work);
    work+=r.work;trials++;maxRegisters=Math.max(maxRegisters,r.registerBits+descriptorBits);
    if(r.status==="CERTIFIED")return {...r,work,trials,maxRegisters,descriptorBits,mask,row,support:weight};
    if(r.reason==="budget")return {status:"UNKNOWN",reason:"budget",work,trials,maxRegisters};
   }
 return {status:"UNKNOWN",reason:"family-exhausted",work,trials,maxRegisters};
}
const refinements=[];let refinementChecks=0;
for(const L of [4,6,8])for(const kind of ["left-bit","left-pair"]){
 const m=tape(L,kind),base=acquire(m,1e8,16*m.Q*L);
 assert(base.status==="UNKNOWN"&&base.reason==="family-exhausted","base family expected failure "+kind);
 const r=discoverNormal(m);
 assert(r.status==="CERTIFIED","normal refinement "+kind+" "+JSON.stringify(r,(k,v)=>typeof v==="bigint"?v.toString():v));
 const {positive,...receipt}=r;
 const sample=L<=4?Array.from({length:m.g.N},(_,x)=>x):[m.id(0,L-1,0),m.id(0,L-1,1),m.id(0,L-1,2),m.id(0,L-1,3),m.id(1,L-1,0),m.id(0,0,1),m.id(2,0,0),m.id(3,0,0)];
 for(const x of sample){const key=refineKey(m,x,r.mask,1,r.row);assert(!!(positive&(1n<<BigInt(key)))===ref(m.g,x),"refined exact");refinementChecks++;}
 refinements.push({L,kind,N:m.g.N,baseTrials:base.trials,baseWork:base.work,combinedWork:base.work+r.work,...receipt});
}
const short=discoverNormal(tape(4,"left-pair"),1);assert(short.status==="UNKNOWN"&&short.reason==="budget","normal cap");negativeControls++;
return {identityCases,admittedCoarse,refusedCoarse,graphChecks,tapeChecks,negativeControls,cases,familyRefusal:bad,budgetRefusal:low,refinementChecks,refinements,refinementBudgetRefusal:short};
}
if(typeof module!=="undefined")module.exports={campaign,api:()=>campaign(true)};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(campaign(),null,2));

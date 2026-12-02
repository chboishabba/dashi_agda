// Bounded constant-slot policy macro replay on original edges; no rank table.
function campaign(){
"use strict";
const assert=(p,m)=>{if(!p)throw Error(m)};
const bits=n=>Math.max(1,Math.ceil(Math.log2(n)));
function counter(n){
 const W=2**n,N=4*n*W,id=(q,h,t)=>(q*n+h)*W+t,decode=x=>({q:Math.floor(x/(n*W)),h:Math.floor(x/W)%n,t:x%W});
 const g={N,B:2,goal:x=>decode(x).q===2,next:(x,i)=>{
  const {q,h,t}=decode(x);if(q>=2)return i===0?x:-1;
  if(i===1)return id(3,h,t);
  if(q===1)return h>0?id(1,h-1,t):id(0,0,t);
  if((t>>h)&1)return h===n-1?id(2,h,t&~(1<<h)):id(0,h+1,t&~(1<<h));
  return id(1,h,t|(1<<h));
 }};
 return {g,id,decode,n};
}
function peel(g,K,key,horizon,cap=1e8){
 const bytes=Math.ceil(K/8),positive=new Uint8Array(bytes),seen=new Uint8Array(bytes),blocked=new Uint8Array(bytes);
 const has=(a,k)=>!!(a[k>>3]&(1<<(k&7))),set=(a,k)=>{a[k>>3]|=1<<(k&7);};
 let work=0,rounds=0,growth=0,policyRuns=0,policyEdges=0,maxReplay=0;
 const tick=()=>{if(work>=cap)throw "CAP";work++;};
 const edge=(x,i)=>{const y=g.next(x,i);assert(y===-1||(Number.isInteger(y)&&y>=0&&y<g.N),"edge");return y;};
 const result=(status,reason)=>({status,reason,work,rounds,growth,policyRuns,policyEdges,maxReplay,K,horizon,vectorBytes:3*bytes,logicalRegisterAllowance:6*bits(g.N+1)+3*bits(K+1)+2*bits(g.B+1)+16});
 function progress(x){
  // Try each constant-slot policy independently. This includes every
  // literal edge when horizon>=1. Every successful run is an original path.
  for(let i=0;i<g.B;i++){
   tick();policyRuns++;let y=x;
   for(let d=1;d<=horizon;d++){
    tick();policyEdges++;y=edge(y,i);if(y<0)break;
    maxReplay=Math.max(maxReplay,d);
    if(has(positive,key(y)))return true;
   }
  }
  return false;
 }
 try{
  for(let r=0;r<=K;r++){
   seen.fill(0);blocked.fill(0);rounds++;
   for(let x=0;x<g.N;x++){
    tick();const k=key(x);assert(Number.isInteger(k)&&k>=0&&k<K,"key");set(seen,k);
    if(has(positive,k)||g.goal(x))continue;
    if(!progress(x))set(blocked,k);
   }
   let change=false;for(let i=0;i<bytes;i++){tick();const next=positive[i]|(seen[i]&~blocked[i]);if(next!==positive[i])change=true;positive[i]=next;}
   if(!change)break;growth++;assert(r<K,"growth");
  }
  // Rejecting complement against all literal edges, never just macro edges.
  for(let x=0;x<g.N;x++){
   tick();if(has(positive,key(x)))continue;
   if(g.goal(x))return result("UNKNOWN","unmarked-goal");
   for(let i=0;i<g.B;i++){tick();const y=edge(x,i);if(y>=0&&has(positive,key(y)))return result("UNKNOWN","negative-exit");}
  }
  return {...result("CERTIFIED","closed"),positive};
 }catch(e){if(e==="CAP")return result("UNKNOWN","budget");throw e;}
}
function ref(g,x){const q=[x],s=new Set(q);for(let i=0;i<q.length;i++){if(g.goal(q[i]))return true;for(let j=0;j<g.B;j++){const y=g.next(q[i],j);if(y>=0&&!s.has(y)){s.add(y);q.push(y);}}}return false;}
function mark(r,k){return !!(r.positive[k>>3]&(1<<(k&7)));}
let graphChecks=0,admitted=0,refused=0,identity=0,more=0,regressions=0;
for(let N=1;N<=3;N++)for(let m=0;m<2**(N*N);m++)for(let t=0;t<2**N;t++){
 const g={N,B:N,goal:x=>!!(t&(1<<x)),next:(x,j)=>m&(1<<(x*N+j))?j:-1};
 for(let mask=-1;mask<2**N;mask++){
  const K=mask<0?N:2,key=x=>mask<0?x:(mask>>x)&1;
  const a=peel(g,K,key,1),b=peel(g,K,key,Math.max(1,N-1));
  if(mask<0){assert(b.status==="CERTIFIED","identity");identity++;}
  if(a.status==="CERTIFIED"&&b.status!=="CERTIFIED")regressions++;
  if(a.status!=="CERTIFIED"&&b.status==="CERTIFIED")more++;
  if(b.status==="CERTIFIED"){admitted++;for(let x=0;x<N;x++){assert(mark(b,key(x))===ref(g,x),"macro exact");graphChecks++;}}
  else refused++;
 }
}
assert(regressions===0,"macro monotone on admitted keys");
const counters=[];let literalChecks=0;
for(const n of [2,4,6,8]){
 const m=counter(n),key=x=>m.decode(x).q;
 const a=peel(m.g,4,key,1),b=peel(m.g,4,key,m.g.N-1,1e8);
 assert(a.status==="UNKNOWN"&&b.status==="CERTIFIED","counter macro");
 for(let x=0;x<m.g.N;x++){assert(mark(b,key(x))===(key(x)!==3),"counter control mark");literalChecks++;}
 for(const x of [m.id(0,0,0),m.id(0,n-1,2**n-1),m.id(1,n-1,0),m.id(3,0,0)])assert(mark(b,key(x))===ref(m.g,x),"literal reference");
 const {positive,...receipt}=b;counters.push({n,N:m.g.N,oneStep:a.reason,...receipt});
}
// Both constant policies fail from state0 when active states 0,1 share
// a fibre: path needs slot0 followed by slot1, which neither repeats.
// Positive goal is separate; literal negative exit prevents false reject.
const zig={N:4,B:2,goal:x=>x===2,next:(x,i)=>x===0?(i===0?1:3):x===1?(i===1?2:3):x};
const z=peel(zig,3,x=>x<2?0:x-1,zig.N-1);
assert(z.status==="UNKNOWN"&&ref(zig,0),"policy family obstruction");
const low=peel(counter(4).g,4,x=>counter(4).decode(x).q,255,1);assert(low.reason==="budget","cap");
return {identity,admitted,refused,graphChecks,more,regressions,literalChecks,counters,policyObstruction:z,budgetRefusal:low};
}
console.log(JSON.stringify(campaign(),null,2));

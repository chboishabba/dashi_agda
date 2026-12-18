// Packed synchronous fibre peeling and a literal binary-counter height obstruction.
// Local tape transition rank certificate; independent finite diagnostic, no kernel acceptance.
function campaign(){
"use strict";
const assert=(b,m)=>{if(!b)throw Error(m)};
const bits=n=>Math.max(1,Math.ceil(Math.log2(n)));
function tape(n){
 const W=2**n,N=4*n*W,id=(q,h,t)=>(q*n+h)*W+t,decode=x=>({q:Math.floor(x/(n*W)),h:Math.floor(x/W)%n,t:x%W});
 const g={N,B:2,goal:x=>decode(x).q===2,next:(x,i)=>{
  const {q,h,t}=decode(x);if(q>=2)return i===0?x:-1;
  if(i===1)return id(3,h,t);
  if(q===1)return h>0?id(1,h-1,t):id(0,0,t);
  if((t>>h)&1)return h===n-1?id(2,h,t&~(1<<h)):id(0,h+1,t&~(1<<h));
  return id(1,h,t|(1<<h));
 }};
 const rank=x=>{
  const {q,h,t}=decode(x);if(q>=2)return 0;
  const v=q===0?((t>>h)<<h)|((1<<h)-1):t;
  const phase=q===0?n-h:n+h+1;
  return (W-1-v)*(2*n+2)+phase;
 };
 return {g,id,decode,rank,mark:x=>decode(x).q!==3,n,W};
}
function verify(m){
 let checked=0,maxRank=0;
 for(let x=0;x<m.g.N;x++){
  const r=m.rank(x),p=m.mark(x),goal=m.g.goal(x);assert(r>=0&&r<m.g.N,"rank range");maxRank=Math.max(maxRank,r);
  assert(!goal||p,"goal mark");
  let found=goal;
  for(let i=0;i<m.g.B;i++){let y=m.g.next(x,i);if(y<0)continue;assert(p||!m.mark(y),"negative closure");if(m.mark(y)&&m.rank(y)<r)found=true;checked++;}
  assert(!p||found,"rank progress");
 }
 return {checked,maxRank};
}
function countPath(m){
 let x=m.id(0,0,0),d=0,completed=0;
 while(!m.g.goal(x)){
  assert(m.decode(x).q<2,"unexpected dead");
  const y=m.g.next(x,0),bad=m.g.next(x,1);
  assert(m.decode(bad).q===3,"nonproductive branch");
  assert(m.rank(y)<m.rank(x),"rank descent along unique productive branch");
  if(m.decode(x).q===0&&m.decode(y).q===1)completed++;
  x=y;d++;assert(d<m.g.N,"cycle");
 }
 assert(completed===m.W-1,"counter increments");
 return {distance:d,completed};
}
function peel(g,K,key,cap=1e8){
 // Three vectors are the actual explicit bit storage. No per-state table.
 const bytes=Math.ceil(K/8),positive=new Uint8Array(bytes),seen=new Uint8Array(bytes),blocked=new Uint8Array(bytes);
 const has=(a,k)=>!!(a[k>>3]&(1<<(k&7))),set=(a,k)=>{a[k>>3]|=1<<(k&7);};
 let work=0,rounds=0,growth=0;
 const tick=()=>{if(work>=cap)throw "CAP";work++;};
 const result=(status,reason)=>({status,reason,work,rounds,growth,vectorBytes:3*bytes});
 try{
 for(let j=0;j<=K;j++){
  seen.fill(0);blocked.fill(0);rounds++;
  for(let x=0;x<g.N;x++){
   tick();const k=key(x);assert(k>=0&&k<K,"key");set(seen,k);
   if(has(positive,k)||g.goal(x))continue;
   let p=false;for(let i=0;i<g.B;i++){tick();const y=g.next(x,i);if(y>=0&&has(positive,key(y))){p=true;break;}}
   if(!p)set(blocked,k);
  }
  let changed=false;
  for(let i=0;i<bytes;i++){tick();const next=positive[i]|(seen[i]&~blocked[i]);if(next!==positive[i])changed=true;positive[i]=next;}
  if(!changed)break;growth++;assert(j<K,"strict growth");
 }
 for(let x=0;x<g.N;x++){tick();if(has(positive,key(x)))continue;if(g.goal(x))return result("UNKNOWN","goal");
  for(let i=0;i<g.B;i++){tick();const y=g.next(x,i);if(y>=0&&has(positive,key(y)))return result("UNKNOWN","negative-exit");}}
 return {...result("CERTIFIED","closed"),positive};
 }catch(e){if(e==="CAP")return result("UNKNOWN","budget");throw e;}
}
function reference(g,x){
 const q=[x],s=new Set(q);
 for(let i=0;i<q.length;i++){if(g.goal(q[i]))return true;for(let j=0;j<g.B;j++){const y=g.next(q[i],j);if(y>=0&&!s.has(y)){s.add(y);q.push(y);}}}
 return false;
}
let identity=0,coarse=0,refused=0,comparisons=0,packedAgreement=0;
for(let N=1;N<=3;N++)for(let e=0;e<2**(N*N);e++)for(let t=0;t<2**N;t++){
 const g={N,B:N,goal:x=>!!(t&(1<<x)),next:(x,j)=>e&(1<<(x*N+j))?j:-1};
 for(let mask=-1;mask<2**N;mask++){
  const K=mask<0?N:2,key=x=>mask<0?x:(mask>>x)&1,r=peel(g,K,key);
  if(mask<0){assert(r.status==="CERTIFIED","identity");identity++;}
  else if(r.status==="CERTIFIED")coarse++;else refused++;
  if(r.status==="CERTIFIED")for(let x=0;x<N;x++){
   assert(!!(r.positive[key(x)>>3]&(1<<(key(x)&7)))===reference(g,x),"original decision");comparisons++;}
  // Independent synchronous predicate layer reference: checks exact
  // classification even for refused coarse keys.
  let layer=new Set();for(let k=0;k<=K;k++){
   const old=layer;layer=new Set(old);
   for(let c=0;c<K;c++){
    let occupied=false,all=true;
    for(let x=0;x<N;x++)if(key(x)===c){occupied=true;let good=g.goal(x);
     for(let j=0;j<N;j++){const y=g.next(x,j);if(y>=0&&old.has(key(y)))good=true;}
     if(!good)all=false;}
    if(occupied&&all)layer.add(c);
   }if(layer.size===old.size)break;
  }
  let closed=true;for(let x=0;x<N;x++)if(!layer.has(key(x))){if(g.goal(x))closed=false;for(let j=0;j<N;j++){const y=g.next(x,j);if(y>=0&&layer.has(key(y)))closed=false;}}
  assert((r.status==="CERTIFIED")===closed,"packed layer admission");packedAgreement++;
 }
}
const counters=[];let rankEdges=0;
for(const n of [2,4,6,8,10,12]){
 const m=tape(n),v=verify(m),p=countPath(m);rankEdges+=v.checked;
 assert(p.distance>=m.W,"exponential shortest path");
 const K=4*n;const r=peel(m.g,K,x=>{const z=m.decode(x);return z.q*n+z.h;});
 assert(r.status==="UNKNOWN","coarse counter obstruction");
 if(p.distance+1>K)assert(r.growth<=K,"layer height bound");
 counters.push({n,N:m.g.N,shortestDistance:p.distance,requiredPeelingClasses:p.distance+1,linearKeyClasses:K,rankBits:bits(v.maxRank+1),rankRegisterAllowance:4*bits(m.g.N+1)+bits(m.g.B+1)+8,rankEdges:v.checked,packedRefusal:r.reason,packedBytes:r.vectorBytes});
}
assert(peel(tape(3).g,12,x=>{const z=tape(3).decode(x);return z.q*3+z.h;},1).reason==="budget","cap");
return {identity,coarse,refused,comparisons,packedAgreement,rankEdges,counters};
}
console.log(JSON.stringify(campaign(),null,2));

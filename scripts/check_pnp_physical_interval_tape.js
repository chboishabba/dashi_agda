'use strict';
// Johl Brown / DASHI, agent-assisted. Exact charged tape interval index.
// Inspired by #1560 wide_affine_transfer.hpp (Conway / FRACDASH / DASHI).
// This is a different guard: all symbols in an admitted interval must have
// the same deterministic identity displacement. Not a free physical move.
const ck=(x,m)=>{if(!x)throw Error(m)};
class Tape {
 constructor(width=128){
  ck(Number.isSafeInteger(width)&&width>=2&&width<=4096,"block width");
  this.width=width;this.cells=[];this.blocks=[];this.version=0;
  this.work={cellReads:0,cellWrites:0,indexUpdates:0,blockTests:0,symbolTests:0,cacheHits:0,blockSkips:0,skippedCells:0};
 }
 get(h){ck(Number.isSafeInteger(h)&&h>=0,"coordinate");this.work.cellReads++;return this.cells[h]??"_"}
 set(h,s){
  ck(Number.isSafeInteger(h)&&h>=0&&typeof s==="string","write");
  this.work.cellReads++;const old=this.cells[h]??"_";
  if(old===s)return;
  const i=Math.floor(h/this.width);
  let b=this.blocks[i];if(!b)b=this.blocks[i]={counts:new Map([["_",this.width]]),cache:null};
  const n=b.counts.get(old);ck(n>0,"index invariant");
  if(n===1)b.counts.delete(old);else b.counts.set(old,n-1);
  b.counts.set(s,(b.counts.get(s)??0)+1);b.cache=null;this.version++;
  this.cells[h]=s;this.work.cellWrites++;this.work.indexUpdates+=2
 }
 // The summary is derived only from charged writes, not from the endpoint
 // or a guessed guard. One bounded cache entry per block; cleared on write.
 admit(i,q,d,lookup){
  this.work.blockTests++;
  const b=this.blocks[i];
  if(b&&b.cache&&b.cache.q===q&&b.cache.d===d){this.work.cacheHits++;return b.cache.yes}
  let yes=true;
  for(const s of b?b.counts.keys():["_"]){
   this.work.symbolTests++;const z=lookup(q,s);
   if(z[0]!==q||z[1]!==s||z[2]!==d){yes=false;break}
  }
  if(b)b.cache={q,d,yes};return yes
 }
 // k consecutive original unit transitions. Boundary and cap are honored
 // before skipping, including the final head position (not just reads).
 scan(q,h,d,left,start,lookup){
  ck(d===1||d===-1,"direction");let k=0;
  const limit=d===-1?Math.min(left,h-start):left;
  while(k<limit){
   const p=h+d*k,i=Math.floor(p/this.width),off=p%this.width;
   const m=Math.min(limit-k,d===1?this.width-off:off+1);
   if(this.admit(i,q,d,lookup)){k+=m;this.work.blockSkips++;this.work.skippedCells+=m;continue}
   let n=0;
   for(;n<m;n++){const s=this.get(p+d*n),z=lookup(q,s);if(z[0]!==q||z[1]!==s||z[2]!==d)break}
   k+=n;if(n<m)break
  }
  return k
 }
 // Independent verification by literal cell reads. Used on sampled
 // certificates and in regression; all its work is also charged.
 verify(c,lookup,start,left){
  if(!c||!Number.isSafeInteger(c.h)||!Number.isSafeInteger(c.k)||c.k<1||c.k>left||![-1,1].includes(c.d)||c.h<start||c.h+c.d*c.k<start||c.version!==this.version)return false;
  for(let j=0;j<c.k;j++){const s=this.get(c.h+c.d*j),z=lookup(c.q,s);if(z[0]!==c.q||z[1]!==s||z[2]!==c.d)return false}
  return true
 }
 reopen(c,k){if(!c||c.version!==this.version||!Number.isSafeInteger(k)||k<0||k>c.k)return null;return {q:c.q,h:c.h+c.d*k}}
 snapshot(lo,hi){let a=[];for(let h=lo;h<=hi;h++)a.push(this.get(h));return a}
 audit(){
  for(let i=0;i<this.blocks.length;i++){const b=this.blocks[i];if(!b)continue;const c=new Map();
   for(let j=0;j<this.width;j++){const s=this.get(i*this.width+j);c.set(s,(c.get(s)??0)+1)}
   ck(c.size===b.counts.size&&[...c].every(([s,n])=>b.counts.get(s)===n),"independent block audit")
  }
 }
}
// Q must be immutable deterministic control; cache is bounded to one
// control row, no unbounded historical memoization. Observer is read-only.
function run(Q,input,{start=7,cap=1000000000,width=128,observe=null,stop=null}={}){
 const T=new Tape(width);T.set(start-1,"outside");input.forEach((s,i)=>T.set(start+i,s));
 const terminal=new Set(["DONE","WITNESS","EMPTY","UNKNOWN","FAULT","REJECT"]);
 let q=Q.entry,h=start,t=0,extent=start,dispatch=0,lookups=0,cacheHits=0,scanSegments=0,scanCells=0,rowQ=null,row=new Map();
 const lookup=(q,s)=>{if(q!==rowQ){rowQ=q;row=new Map()}let z=row.get(s);if(z!==undefined){cacheHits++;return z}z=Q.delta(q,s);lookups++;row.set(s,z);return z};
 while(!terminal.has(q)&&t<cap){
  ck(h>=start,"prefix");
  if(observe)observe({q,h,t,T});
  if(stop&&stop(q,h,t))break;
  const s=T.get(h),z=lookup(q,s);dispatch++;
  if(z[0]===q&&z[1]===s&&[-1,1].includes(z[2])){
   const k=T.scan(q,h,z[2],cap-t,start,lookup);ck(k>0,"nonempty scan");
   if(k>1){scanSegments++;scanCells+=k}
   h+=z[2]*k;t+=k;
  }else{T.set(h,z[1]);q=z[0];h+=z[2];t++}
  extent=Math.max(extent,h)
 }
 ck(h>=start&&T.get(start-1)==="outside","outside");
 return {q,h,t,extent,dispatch,lookups,cacheHits,scanSegments,scanCells,work:T.work,T}
}

// Hierarchical union over the original block symbol summaries.
// Exact identity scan only; every skipped logical unit is charged
// by the caller. A write invalidates the affected ancestors.
class HierarchicalTape extends Tape {
 constructor(width=128){super(width);this.ids=new Map([["_",1n]]);this.names=["_"];this.tree=[0n,1n];this.size=1;this.allowedQ=null;this.allowedD=0;this.allowed=0n;this.tested=0n;this.work.treeUpdates=0;this.work.treeTests=0}
 symbol(s){let v=this.ids.get(s);if(v===undefined){v=1n<<BigInt(this.names.length);this.ids.set(s,v);this.names.push(s)}return v}
 set(h,s){
  let old=this.cells[h]??"_";super.set(h,s);if(old===s)return;
  let i=Math.floor(h/this.width);if(i>=this.size){let oldsize=this.size;while(i>=this.size)this.size*=2;
   let t=Array(2*this.size).fill(1n);for(let j=0;j<oldsize;j++)t[this.size+j]=this.tree[oldsize+j];for(let j=this.size-1;j>=1;j--)t[j]=t[2*j]|t[2*j+1];this.tree=t;this.work.treeUpdates+=2*this.size}
  let m=0n;for(let s of this.blocks[i].counts.keys())m|=this.symbol(s);
  for(let j=i+this.size;j;j>>=1){if(this.tree[j]===m)break;this.tree[j]=m;this.work.treeUpdates++;if(j>1)m=this.tree[j]|this.tree[j^1]}
 }
 admits(m,q,d,lookup){
  this.work.treeTests++;
  if(this.allowedQ!==q||this.allowedD!==d){this.allowedQ=q;this.allowedD=d;this.allowed=0n;this.tested=0n}
  // Do not examine unrelated symbols: local dispatch may only be
  // defined for the reachable state/symbol combinations.
  let rest=m&~this.tested;while(rest){let b=rest&-rest;rest^=b;let s=this.names[b.toString(2).length-1],z=lookup(q,s);this.tested|=b;this.work.symbolTests++;if(z[0]===q&&z[1]===s&&z[2]===d)this.allowed|=b}
  return (m&~this.allowed)===0n
 }
 scan(q,h,d,left,start,lookup){
  ck(d===1||d===-1,"direction");let k=0,limit=d===-1?Math.min(left,h-start):left;
  const visit=(j,a,b,lo,hi)=>{
   if(b<=lo||a>=hi)return true;
   if(a>=lo&&b<=hi&&this.admits(this.tree[j],q,d,lookup)){let m=(b-a)*this.width;k+=m;this.work.blockSkips+=b-a;this.work.skippedCells+=m;return true}
   if(b-a===1){let p=h+d*k,m=Math.min(limit-k,this.width);for(let n=0;n<m;n++){let s=this.get(p+d*n),z=lookup(q,s);if(z[0]!==q||z[1]!==s||z[2]!==d)return false;k++}return true}
   let mid=(a+b)/2;return d===1?visit(2*j,a,mid,lo,hi)&&visit(2*j+1,mid,b,lo,hi):visit(2*j+1,mid,b,lo,hi)&&visit(2*j,a,mid,lo,hi)
  };
  while(k<limit){
   let p=h+d*k,off=p%this.width,i=Math.floor(p/this.width),m=Math.min(limit-k,d===1?this.width-off:off+1);
   if(m===this.width&&i<this.size){
    let count=Math.min(Math.floor((limit-k)/this.width),d===1?this.size-i:i+1);
    if(count>0&&!visit(1,0,this.size,d===1?i:i-count+1,d===1?i+count:i+1))return k;
    if(count>0)continue
   }
   if(this.admit(i,q,d,lookup)){k+=m;this.work.blockSkips++;this.work.skippedCells+=m;continue}
   for(let j=0;j<m;j++){let s=this.get(p+d*j),z=lookup(q,s);if(z[0]!==q||z[1]!==s||z[2]!==d)return k;k++}
  }
  return k
 }
}
function hierarchyCampaign(){
 let A=new Tape(16),B=new HierarchicalTape(16),seed=42463,checks=0;
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const delta=(q,s)=>s==="a"||s==="b"||q==="R"&&s==="_"?[q,s,q==="R"?1:-1]:["halt",s,0];
 for(let j=0;j<5000;j++){
  let p=rnd(2048),s=["_","a","b","c"][rnd(4)];A.set(p,s);B.set(p,s);
  let h=rnd(2048),d=rnd(2)?1:-1,q=d===1?"R":"L",cap=1+rnd(2048);
  ck(A.scan(q,h,d,cap,0,delta)===B.scan(q,h,d,cap,0,delta),"hierarchical exact scan");checks++;
 }
 A.audit();B.audit();return {checks,baseline:A.work,hierarchical:B.work}
}

function campaign(){
 let cases=0,points=0,refusals=0,writes=0;const T=new Tape(16),raw=Array(512).fill("_");
 let seed=19373;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const delta=(q,s)=>s==="a"||s==="b"?[q,s,q==="R"?1:-1]:["halt",s,0];
 for(let r=0;r<2000;r++){
  const h=1+rnd(510),s=["a","b","c","_"][rnd(4)];T.set(h,s);raw[h]=s;writes++;
  const pos=1+rnd(510),d=r%2?1:-1,q=d===1?"R":"L",left=1+rnd(100);
  let k=0;while(k<left&&pos+d*(k+1)>=1&&["a","b"].includes(raw[pos+d*k]))k++;
  const got=T.scan(q,pos,d,left,1,delta);ck(got===k,"literal interval comparison");cases++;
  if(k){const c={q,h:pos,d,k,version:T.version};ck(T.verify(c,delta,1,left),"certificate");
   for(const j of [0,Math.floor(k/2),k]){ck(T.reopen(c,j).h===pos+d*j,"point");points++}
   ck(!T.verify({...c,k:left+1},delta,1,left)&&T.reopen(c,k+1)===null,"refuse");refusals+=2
  }
 }
 ck(points>0&&T.work.cellWrites>0,"nonvacuous randomized campaign");T.audit();
 // Actual heterogeneous interval; first/last equality alone would miss c.
 const U=new Tape(16);for(let j=16;j<32;j++)U.set(j,j%2?"a":"b");
 ck(U.scan("R",16,1,16,1,delta)===16,"heterogeneous skip");
 const c={q:"R",h:16,d:1,k:16,version:U.version};ck(U.verify(c,delta,1,16),"initial cert");
 U.set(23,"c");ck(U.scan("R",16,1,16,1,delta)===7&&!U.verify(c,delta,1,16)&&U.reopen(c,8)===null,"write invalidation");refusals+=2;
 ck(!U.verify({...c,version:U.version},delta,1,16),"interior tamper");refusals++;
 return {cases,points,refusals,writes,work:T.work,heterogeneous:U.work}
}
module.exports={Tape,HierarchicalTape,hierarchyCampaign,run,campaign};
if(require.main===module)console.log(JSON.stringify(campaign()));

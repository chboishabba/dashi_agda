// Exact reference of PNP Section85 + partial-footprint consumer weld.
// Original literal rule indices, arbitrary denominator multiplicities,
// integer guard breakpoints; no new SAT or path-discovery oracle.
function campaign(){
 const need=(b,m)=>{if(!b)throw Error(m)};
 const min=(a,b)=>a===null?b:b===null?a:a<b?a:b;
 const same=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 const row=(s,t,d=[])=>({s,t,d});
 function scan(P,pc,e){
  for(let i=0;i<P.length;i++){
   const r=P[i];if(r.s!==pc)continue;
   const v=e.slice();for(const [j,k] of r.d)v[j]+=BigInt(k);
   if(v.every(x=>x>=0n))return {i,pc:r.t,e:v}
  }
  return null
 }
 function compile(P,pc,lanes,w){
  const start=pc,d=Array(lanes).fill(0n),selected=new Map(),blocked=new Map();
  const clause=r=>{
   const m=new Map();for(const [j,v] of r.d)if(v<0)m.set(j,(m.get(j)||0n)-BigInt(v));
   return [...m].sort((a,b)=>a[0]-b[0]).map(([j,x])=>[j,x-d[j]])
  };
  const key=c=>c.map(([j,x])=>j+":"+x).join(",");
  for(const i of w){
   const r=P[i];need(r&&r.s===pc,"path");
   for(const [j,x] of clause(r))if(!selected.has(j)||selected.get(j)<x)selected.set(j,x);
   for(let h=0;h<i;h++)if(P[h].s===pc){const c=clause(P[h]);blocked.set(key(c),c)}
   for(const [j,v] of r.d)d[j]+=BigInt(v);
   pc=r.t;
  }
  need(pc===start&&w.length,"closed word");return {start,w,d,selected,blocked}
 }
 function split(a,b){
  const c={selected:new Map(),blocked:new Map()},l={selected:new Map(a.selected),blocked:new Map(a.blocked)},r={selected:new Map(b.selected),blocked:new Map(b.blocked)};
  for(const [j,x] of a.selected)if(b.selected.has(j)){
   const y=b.selected.get(j),h=x<y?x:y;c.selected.set(j,h);
   if(x===h)l.selected.delete(j);if(y===h)r.selected.delete(j);
  }
  for(const [k,v] of a.blocked)if(b.blocked.has(k)){c.blocked.set(k,v);l.blocked.delete(k);r.blocked.delete(k)}
  return [c,l,r]
 }
 // Common consumers may share only the slopes they actually observe.
 function projected(a,b){
  const [c,l,r]=split(a,b);
  for(const [j,h] of c.selected)if(a.d[j]!==b.d[j]){
   c.selected.delete(j);
   if(!l.selected.has(j)||l.selected.get(j)<h)l.selected.set(j,h);
   if(!r.selected.has(j)||r.selected.get(j)<h)r.selected.set(j,h);
  }
  for(const [k,v] of c.blocked)if(v.some(([j])=>a.d[j]!==b.d[j])){
   c.blocked.delete(k);l.blocked.set(k,v);r.blocked.set(k,v)
  }
  return [c,l,r]
 }
 // Independent interval checker uses exact rational integer bounds.
 function interval(c,e,d){
  let lo=0n,hi=null;
  for(const [j,h] of c){
   const x=e[j],v=d[j];
   if(v===0n){if(x<h)return null;continue}
   if(v>0n){if(x<h){const k=(h-x+v-1n)/v;if(k>lo)lo=k}}
   else{if(x<h)return null;hi=min(hi,(x-h)/(-v))}
  }
  return hi!==null&&hi<lo?null:{lo,hi}
 }
 function limit(f,e,d){
  const yes=interval(f.selected,e,d);if(!yes||yes.lo!==0n)return 0n;
  let n=yes.hi===null?null:yes.hi+1n;
  for(const c of f.blocked.values()){const x=interval(c,e,d);if(x)n=min(n,x.lo)}
  return n
 }
 function at(P,p,e,m){
  const n=limit(p,e,p.d),len=BigInt(p.w.length),k=m/len,j=Number(m%len);
  if(n!==null&&(k>n||k===n&&j!==0))return null;
  let pc=p.start;const v=e.map((x,i)=>x+k*p.d[i]);
  for(let t=0;t<j;t++){const r=P[p.w[t]];for(const [i,x] of r.d)v[i]+=BigInt(x);pc=r.t}
  need(v.every(x=>x>=0n),"negative reopened lane");return {pc,e:v}
 }
 // Two distinct branches, same signed drift, shared x/y payment and
 // an earlier blocker w. Branch 1 consumes and restores z; branch 2
 // is the fallback. Distinct words remain in the receipt.
 const P=[row(0,3,[[3,-1]]),row(0,1,[[0,-1],[0,-1],[1,-3],[2,-1]]),
 row(0,2,[[0,-2],[1,-3]]),row(1,0,[[2,1]]),row(2,0),row(3,0,[[3,1]])];
 const A=compile(P,0,4,[1,3]),B=compile(P,0,4,[2,4]),[C,L,R]=split(A,B);
 need(same(A.d,B.d)&&C.selected.size===2&&C.blocked.size===1,"partial shared footprint");
 let shared=0,reopen=0,words=0,finite=0,unbounded=0,refused=0,changedBlockers=0;
 function compare(P,p,seed,max=80){
  const n=limit(p,seed,p.d),len=BigInt(p.w.length);
  let pc=p.start,e=seed.slice(),m=0n;
  for(let k=0;k<max;k++){
   const z=scan(P,pc,e),i=p.w[Number(m%len)];
   if(!z||z.i!==i){
    // A failed word may have a valid partial iteration. Reopen admits
    // only complete certified repeats, not a speculative failed tail.
    need(n===m/len,"first failed repeat");finite++;return;
   }
   if(n===null||m<n*len){
    const r=at(P,p,seed,m+1n);
    need(r&&r.pc===z.pc&&same(r.e,z.e),"original-clock reopen");reopen++;
   }
   pc=z.pc;e=z.e;m++;
  }
  need(n===null||n*len>=m-m%len,"short claimed prefix");
  if(n===null)unbounded++;
 }
 for(let x=0;x<=16;x++)for(let y=0;y<=16;y++)for(let z=0;z<3;z++)for(let w=0;w<2;w++){
  const e=[x,y,z,w].map(BigInt),c=limit(C,e,A.d);
  need(min(c,limit(L,e,A.d))===limit(A,e,A.d)&&min(c,limit(R,e,B.d))===limit(B,e,B.d),"factor exact");shared++;
  compare(P,A,e);compare(P,B,e);
 }
 // Different drifts outside the common guard support are harmless;
 // different slopes within a shared blocker must retain that clause.
 let projectedCases=0,projectedRetired=0;
 for(const axis of [2,3,0]){
  const U=P.map((r,i)=>i===4?row(r.s,r.t,[[axis,1]]):r);
  const a=compile(U,0,4,[1,3]),b=compile(U,0,4,[2,4]),[c,l,r]=projected(a,b);
  need(!same(a.d,b.d),"distinct displacement");
  need(c.selected.size===(axis===0?1:2)&&c.blocked.size===(axis===3?0:1),"projected support split");
  for(let x=0;x<=16;x++)for(let y=0;y<=16;y++)for(let z=0;z<3;z++)for(let w=0;w<2;w++){
   const seed=[x,y,z,w].map(BigInt),n=limit(c,seed,a.d);
   need(min(n,limit(l,seed,a.d))===limit(a,seed,a.d)&&min(n,limit(r,seed,b.d))===limit(b,seed,b.d),"projected sharing");
   compare(U,b,seed);projectedCases++;projectedRetired+=c.selected.size+c.blocked.size;
  }
 }
 const big=1n<<4096n,e=[2n*big,3n*big,1n,0n];
 need(limit(A,e,A.d)===big&&limit(B,e,B.d)===0n,"huge joint drain");
 need(same(at(P,A,e,2n*big).e,[0n,0n,1n,0n]),"huge endpoint");
 need(at(P,A,e,2n*big+1n)===null,"clock overflow");refused++;
 // Earlier conjunction becomes enabled only after both changing
 // blockers are satisfied. Must not freeze a single missing lane.
 const Q=[row(0,2,[[0,-3],[1,-3]]),row(0,1,[[0,1],[1,1]]),row(1,0),row(2,0)];
 const H=compile(Q,0,2,[1,2]);
 for(let x=0;x<5;x++)for(let y=0;y<5;y++){
  const seed=[BigInt(x),BigInt(y)];
  need(limit(H,seed,H.d)===BigInt(Math.max(0,3-x,3-y)),"changing blocker");
  compare(Q,H,seed);changedBlockers++;
 }
 // Deterministic random tables, discover only an observed return word.
 let r=0x12345678;const rnd=n=>{r=(Math.imul(r,1664525)+1013904223)>>>0;return (r>>>8)%n};
 for(let t=0;t<120;t++){
  const T=[];for(let j=0;j<12;j++){
   const s=rnd(4),u=(s+1+rnd(3))%4,d=[];
   for(let i=0;i<4;i++)if(rnd(3))d.push([i,(rnd(2)?1:-1)*(1+rnd(3))]);
   T.push(row(s,u,d))
  }
  for(let k=0;k<50;k++){
   const start=rnd(4),seed=Array.from({length:4},()=>BigInt(rnd(9)));
   let pc=start,v=seed.slice(),word=[];
   for(let j=0;j<16;j++){
    const z=scan(T,pc,v);if(!z)break;
    word.push(z.i);pc=z.pc;v=z.e;
    if(pc===start){const p=compile(T,start,4,word);compare(T,p,seed);words++;break}
   }
  }
 }
 return {shared,projectedCases,projectedRetired,clockReopens:reopen,observedWords:words,finiteObstructions:finite,unboundedControls:unbounded,changedBlockers,hugeRepeatBits:4097,refused,commonSelected:C.selected.size,commonBlocked:C.blocked.size}
}
console.log(JSON.stringify(campaign()));

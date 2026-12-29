"use strict";
// Bounded weighted local repair comparator. Only a replayed exact cover is evidence.
function repair(C,n,X,R,opts={}){
 const post=Array.from({length:n},()=>[]);for(let j=0;j<C.length;j++)for(const r of C[j])post[r].push(j);
 let seed=opts.seed??369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const T={moves:0,flips:0,weightUpdates:0,restarts:0,bestDefect:n,cap:opts.moves??2000000};
 const active=new Uint8Array(C.length),count=new Int16Array(n),weight=new Int32Array(n),bad=[],index=new Int32Array(n);
 function update(r){const i=index[r];if(count[r]!==1&&i<0){index[r]=bad.length;bad.push(r);}else if(count[r]===1&&i>=0){const q=bad.pop();if(i<bad.length){bad[i]=q;index[q]=i;}index[r]=-1;}}
 function reset(Y){active.fill(0);count.fill(0);weight.fill(1);bad.length=0;index.fill(-1);for(const j of Y){active[j]=1;for(const r of C[j])count[r]++;}for(let r=0;r<n;r++)update(r);}
 function flip(j){const d=active[j]?-1:1;active[j]^=1;for(const r of C[j]){count[r]+=d;update(r);}T.flips++;}
 function cost(j){let d=active[j]?-1:1,v=0;for(const r of C[j])v+=weight[r]*(Math.abs(count[r]+d-1)-Math.abs(count[r]-1));return v;}
 let bestAnchor=null;
 const period=opts.period??100000;
 while(T.moves<T.cap){
  if(T.moves%period===0){reset(T.restarts%2?R:X);T.restarts++;}
  if(bad.length===0){let W=C.map((_,j)=>j).filter(j=>active[j]);if(W.length!==n/3||new Set(W.flatMap(j=>C[j])).size!==n)throw Error("original replay");return {status:"WITNESS",W,T};}
  const defect=bad.reduce((v,r)=>v+Math.abs(count[r]-1),0);if(defect<T.bestDefect||bestAnchor===null){T.bestDefect=defect;bestAnchor=C.map((_,j)=>j).filter(j=>active[j]);}
  const r=bad[rnd(bad.length)],candidates=post[r].filter(j=>count[r]===0?!active[j]:!!active[j]);
  let min=Infinity,best=[];
  for(const j of candidates){const q=cost(j);if(q<min){min=q;best=[j];}else if(q===min)best.push(j);}
  if(min>=0&&rnd(10)<4){for(const r of bad){weight[r]++;T.weightUpdates++;}if(rnd(100)<2)for(let r=0;r<n;r++)weight[r]=Math.max(1,weight[r]-1);}
  else {const q=rnd(100)<8?candidates:best;flip(q[rnd(q.length)]);}
  T.moves++;
 }
 if(!bad.length&&T.moves>0){const W=C.map((_,j)=>j).filter(j=>active[j]);if(W.length!==n/3||new Set(W.flatMap(j=>C[j])).size!==n)throw Error("original replay");return {status:"WITNESS",W,T};}
 return {status:"UNKNOWN",T,...(opts.retainAnchor?{anchor:bestAnchor}: {})};
}
function packingRepair(C,n,X,R,opt={}){
 const ck=(x,m)=>{if(!x)throw Error(m)},post=Array.from({length:n},()=>[]);C.forEach((a,j)=>a.forEach(r=>post[r].push(j)));
 let seed=opt.seed??369;const rnd=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%k;};
 const own=new Int32Array(n).fill(-1),live=new Uint8Array(C.length),pos=new Int32Array(C.length).fill(-1),S=[],holes=[],hp=new Int32Array(n).fill(-1),tabu=new Int32Array(C.length),age=new Int32Array(C.length);
 const T={moves:0,scans:0,oneTwo:0,freeAdds:0,plateau:0,kicks:0,restarts:0,best:0,distinctBest:0,returned:0,cap:opt.moves??200000};
 const best=[],known=new Set(),allBest=new Set(),limit=opt.anchorLimit??16;
 function hole(r){if(hp[r]<0){hp[r]=holes.length;holes.push(r);}}
 function pay(r){const i=hp[r];ck(i>=0,"paid hole");const q=holes.pop();if(i<holes.length){holes[i]=q;hp[q]=i;}hp[r]=-1;}
 function add(j){ck(!live[j]&&C[j].every(r=>own[r]<0),"add");live[j]=1;pos[j]=S.length;S.push(j);for(const r of C[j]){own[r]=j;pay(r);}age[j]=T.moves;}
 function remove(j){ck(live[j],"remove");live[j]=0;const i=pos[j],q=S.pop();if(i<S.length){S[i]=q;pos[q]=i;}pos[j]=-1;for(const r of C[j]){own[r]=-1;hole(r);}tabu[j]=T.moves+(opt.tabu??9)+rnd(7);}
 function reset(Y){while(S.length)remove(S.at(-1));tabu.fill(0);for(const j of Y)if(C[j].every(r=>own[r]<0))add(j);T.restarts++;}
 for(let r=0;r<n;r++)hole(r);
 const mark=new Int32Array(C.length);let epoch=0;
 function blockers(j){const B=[];for(const r of C[j]){const k=own[r];if(k>=0&&!B.includes(k))B.push(k);}return B;}
 function snapshot(){const a=S.slice().sort((a,b)=>a-b),key=a.join(",");if(S.length>T.best){T.best=S.length;T.distinctBest=0;best.length=0;known.clear();allBest.clear();}if(S.length===T.best&&!allBest.has(key)){allBest.add(key);T.distinctBest++;if(best.length<limit){best.push(a);known.add(key);}else if(rnd(3)===0){const k=rnd(best.length);known.delete(best[k].join(","));best[k]=a;known.add(key);}}}
 function result(){snapshot();T.returned=best.length;if(S.length===n/3){const W=S.slice().sort((a,b)=>a-b);ck(new Set(W.flatMap(j=>C[j])).size===n,"witness");return {status:"WITNESS",W,anchors:best,T};}return {status:"UNKNOWN",anchors:best,T};}
 function disjoint(a,b){return !C[a].some(r=>C[b].includes(r));}
 reset(X);
 for(;T.moves<T.cap;T.moves++){
  if(!holes.length)return result();
  snapshot();
  // Original unpaid-row payer domains; every improving or plateau move
  // is an actual exchange of disjoint columns, never a fractional move.
  epoch++;const free=[],one=[],multi=[],by=new Map();
  for(const r of holes)for(const j of post[r]){
   if(mark[j]===epoch||live[j])continue;mark[j]=epoch;T.scans++;
   const B=blockers(j),a={j,B};
   if(!B.length)free.push(a);
   else if(B.length===1){one.push(a);const k=B[0];if(!by.has(k))by.set(k,[]);by.get(k).push(j);}
   else multi.push(a);
  }
  if(free.length){add(free[rnd(free.length)].j);T.freeAdds++;continue;}
  let move=null,ways=0;
  for(const [k,a] of by)for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){
   T.scans++;if(disjoint(a[i],a[j])){ways++;if(rnd(ways)===0)move={k,a:a[i],b:a[j]};}
  }
  if(move){remove(move.k);add(move.a);add(move.b);T.oneTwo++;continue;}
  const kick=rnd(100)<(opt.kickPercent??12)||!one.length;
  if(!kick){
   const available=one.filter(a=>tabu[a.j]<=T.moves);const a=(available.length?available:one);let q=a[rnd(a.length)];
   // Diversification: prefer a candidate not recently selected.
   for(let k=0;k<3;k++){const p=a[rnd(a.length)];if(age[p.j]<age[q.j])q=p;}
   remove(q.B[0]);add(q.j);T.plateau++;continue;
  }
  if(multi.length){
   const available=multi.filter(a=>tabu[a.j]<=T.moves);const a=available.length?available:multi;let q=a[rnd(a.length)];
   for(let k=0;k<3;k++){const p=a[rnd(a.length)];if(p.B.length<q.B.length||p.B.length===q.B.length&&age[p.j]<age[q.j])q=p;}
   for(const k of q.B)remove(k);add(q.j);T.kicks++;
  }else if(S.length){remove(S[rnd(S.length)]);T.kicks++;}
  else break;
  if((T.moves+1)%(opt.period??25000)===0){
   const a=rnd(4);if(a===0)reset(R);else if(a===1)reset(X);else if(best.length)reset(best[rnd(best.length)]);else reset([]);
   const k=Math.min(S.length,2+rnd(5));for(let i=0;i<k;i++)remove(S[rnd(S.length)]);
  }
 }
 return result();
}
module.exports={repair,packingRepair};

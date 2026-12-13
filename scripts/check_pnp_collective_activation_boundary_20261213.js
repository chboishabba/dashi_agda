// Original whole-cycle activation with two-boundary colour matching.
// Donors: Dialectic27ThreeColourPantsSeamExact, PNPF3CollectiveNormalExact,
// TSFVOriginalHiddenHistoryFiltrationWeldExact, reverse unit flow aa985237.
// Classical bipartite matching/Hall and Gaussian elimination over F3.
// Optional scoped witness receiver. No global EMPTY authority.
"use strict";
const D=require("./check_pnp_joint_matching_dual_20261212.js");
const ck=(v,m)=>{if(!v)throw Error(m)},mod=x=>(x%3+3)%3;
function solve(k,T,A,p,q,initial,pay,opt={}){
 const r=3-p-q,M=Array(k).fill(-1),owner=Array(k).fill(-1),adj=Array.from({length:k},()=>[]),active=new Set(A);pay(3*k+A.length);
 for(const j of initial){pay();let t=T[j];ck(active.has(j)&&M[t[p]]<0&&owner[t[q]]<0,"initial");M[t[p]]=j;owner[t[q]]=t[p]}
 ck(!M.includes(-1)&&!owner.includes(-1),"pair");
 for(const j of A){pay();adj[T[j][p]].push(j)}
 const counts=Array(k).fill(0);for(const j of M){pay();counts[T[j][r]]++}
 let succ=Array(k).fill(-1),same=Array.from({length:k},()=>[]),alt=Array.from({length:k},()=>[]),branching=0;pay(3*k);
 for(let a=0;a<k;a++)for(const j of adj[a]){
  pay();let v=owner[T[j][q]];if(v===a){same[a].push(j);continue}
  if(succ[a]===-1)succ[a]=v;else if(succ[a]!==v)succ[a]=-2;
  alt[a].push(j)
 }
 for(let a=0;a<k;a++){pay();if(succ[a]===-2)branching++}
 // Branching source: only its fixed-pair fibre is represented by this
 // owner chart; refuse rather than invent independent activation bits.
 if(branching)return {status:"UNKNOWN",reason:"branching successor",branching};
 let regions=[],region=Array(k).fill(-1),done=new Uint8Array(k);pay(2*k);
 for(let a=0;a<k;a++){pay();if(done[a]||succ[a]<0)continue;let path=[],at=new Map(),v=a;
  while(succ[v]>=0&&!done[v]&&!at.has(v)){pay();at.set(v,path.length);path.push(v);v=succ[v]}
  if(at.has(v)){let cyc=path.slice(at.get(v)),id=regions.length;regions.push(cyc);for(const x of cyc){pay();region[x]=id}}
  for(const x of path){pay();done[x]=1}
 }
 const n=regions.length,stats={regions:n,rank:0,nullity:n,forced:0,probes:0,nodes:0,matchingCalls:0,affineTrials:0,branching:0};
 const result=(status,x={})=>({status,...stats,...x});
 function replay(chosen){
  let c=Array.from({length:3},()=>Array(k).fill(0));pay(3*k);
  for(const j of chosen){pay();ck(active.has(j),"source alternative");for(let a=0;a<3;a++){pay();c[a][T[j][a]]++}}
  ck(c.every(a=>a.every(v=>v===1)),"original exact cover");return result("WITNESS",{chosen});
 }
 // Terminal boundary: each colour paid exactly once. Relax only common
 // activation, retaining all original local alternatives. Hall failure
 // under a fixed activation is a sound conditional negative receipt.
 function matching(bits){
  stats.matchingCalls++;let slot=Array(k).fill(-1),colour=Array(k).fill(-1),edges=Array.from({length:k},()=>[]);pay(3*k);
  for(let a=0;a<k;a++){let id=region[a],b=id<0?0:bits[id];for(const j of b===0?same[a]:b===1?alt[a]:same[a].concat(alt[a])){pay();edges[a].push(j)}}
  for(let start=0;start<k;start++){
   let Q=[start],seen=new Set([start]),prev=new Map(),end=-1;pay();
   for(let h=0;h<Q.length&&end<0;h++)for(const j of edges[Q[h]]){pay();let c=T[j][r];if(prev.has(c))continue;prev.set(c,j);if(colour[c]<0){end=c;break}if(!seen.has(colour[c])){seen.add(colour[c]);Q.push(colour[c])}}
   if(end<0){let C=new Set(prev.keys());ck(seen.size>C.size,"Hall");for(const a of seen)for(const j of edges[a]){pay();ck(C.has(T[j][r]),"Hall closure")}return null}
   while(end>=0){pay();let j=prev.get(end),a=T[j][p],old=slot[a];slot[a]=j;colour[end]=a;end=old<0?-1:T[old][r]}
  }return slot;
 }
 function modeOf(chosen){
  let bits=Array(n).fill(-1);pay(n);
  for(let a=0;a<k;a++){pay();let id=region[a];if(id<0)continue;let b=Number(T[chosen[a]][q]!==T[M[a]][q]);if(bits[id]>=0&&bits[id]!==b)return null;bits[id]=b}
  return bits;
 }
 // Deterministic colour modes (parallel identities with same colour
 // count once). Compile one integer residual column per whole cycle.
 let deterministic=true,base=Array(k).fill(0),cols=Array.from({length:n},()=>new Map());pay(k+n);
 for(let a=0;a<k;a++){
  let c=T[same[a][0]][r];for(const j of same[a]){pay();if(T[j][r]!==c)deterministic=false}base[c]++;
  let id=region[a];if(id>=0){let d=T[alt[a][0]][r];for(const j of alt[a]){pay();if(T[j][r]!==d)deterministic=false}
   let C=cols[id];C.set(c,(C.get(c)||0)-1);C.set(d,(C.get(d)||0)+1);pay(3)
  }
 }
 if(deterministic){
  // Forward original boundary -> exact signed column; backward target
  // -> affine F3 fibre. Never lift field value 2 to a Boolean activation.
  let rows=Array.from({length:k},(_,c)=>({a:new Map(),b:1-base[c]}));pay(k);
  for(let i=0;i<n;i++)for(const [c,v] of cols[i]){pay();if(v)rows[c].a.set(i,v)}
  let basis=new Map(),bad=false;
  for(const R of rows){
   let a=new Map(),b=mod(R.b);for(const [i,v] of R.a){pay();if(mod(v))a.set(i,mod(v))}
   while(a.size){
    let j=Infinity;for(const i of a.keys()){pay();if(i<j)j=i}
    let c=a.get(j),old=basis.get(j);
    if(!old){if(c===2){for(const [i,v] of a){pay();a.set(i,mod(2*v))}b=mod(2*b)}basis.set(j,{a,b});break}
    for(const [i,v] of old.a){pay();let z=mod((a.get(i)||0)-c*v);if(z)a.set(i,z);else a.delete(i)}b=mod(b-c*old.b);
   }if(!a.size&&b){bad=true;break}
  }
  stats.rank=basis.size;let free=[];for(let i=0;i<n;i++){pay();if(!basis.has(i))free.push(i)}stats.nullity=free.length;
  if(bad)return result("UNKNOWN",{reason:"modular obstruction in complete functional chart"});
  const bound=opt.freeCap??12;
  if(free.length<=bound){
   let piv=[...basis.keys()].sort((a,b)=>{pay();return b-a}),x=Array(n).fill(0);pay(n);
   for(let mask=0;mask<2**free.length;mask++){
    stats.affineTrials++;for(let i=0;i<free.length;i++){pay();x[free[i]]=mask>>i&1}
    let ok=true;
    for(const j of piv){let R=basis.get(j),v=R.b;for(const [i,c] of R.a){pay();if(i!==j)v-=c*x[i]}x[j]=mod(v);if(x[j]===2){ok=false;break}}
    if(!ok)continue;
    // Original INTEGER equations, not just a ternary colour alias.
    for(const R of rows){let v=0;for(const [i,c] of R.a){pay();v+=c*x[i]}if(v!==R.b){ok=false;break}}
    if(ok){let chosen=M.map((_,a)=>{pay();return region[a]>=0&&x[region[a]]?alt[a][0]:same[a][0]});return replay(chosen)}
   }
   return result("UNKNOWN",{reason:"Boolean/integer lift absent in complete functional chart"});
  }
 }
 // General parallel alternatives: bidirectional restriction to original
 // cycle activation and terminal Hall support. Only bounded branching
 // on ACTIVATIONS, never Cartesian products of original slot choices.
 let maxNodes=opt.nodes??64;
 function search(bits){
  if(stats.nodes>=maxNodes)return null;stats.nodes++;pay(n);
  for(;;){
   let a=matching(bits);if(!a)return null;
   let mode=modeOf(a);if(mode)return a;
   let changed=false;
   for(let i=0;i<n;i++){pay();if(bits[i]>=0)continue;
    let x=bits.slice(),y=bits.slice();pay(2*n);x[i]=0;y[i]=1;stats.probes+=2;
    let u=matching(x),v=matching(y);if(!u&&!v)return null;
    if(!u||!v){bits[i]=u?0:1;stats.forced++;changed=true;break}
    if(modeOf(u))return u;if(modeOf(v))return v;
   }if(changed)continue;
   let i=bits.indexOf(-1);pay(n);if(i<0)return null;
   let x=bits.slice(),y=bits.slice();pay(2*n);x[i]=0;y[i]=1;
   return search(x)??search(y)
  }
 }
 let z=search(Array(n).fill(-1));return z?replay(z):result("UNKNOWN",{reason:"activation search refused or no cover"});
}
// Each block is a complete rotation; each of its two mandatory
// transfers is a link of an independent colour chain. Shared activation
// forces both rails, and the target determines every activation.
function rail(n){
 const m=4,k=m*n,T=[],initial=[];
 // each block changes 2 old colours to the next block's old colours;
 // at the last block both changes pay the two missing final colours.
 for(let a=0;a<k;a++){
  let g=Math.floor(a/m),j=a%m,c=a,next=g*m+(j+1)%m;
  if(g===n-1&&j>=2)c=j-2;
  let z=c;if(j<2)z=g===n-1?g*m+2+j:(g+1)*m+j;
  initial.push(T.length);T.push([a,a,c],[a,next,z])
 }return {k,T,initial,A:T.map((_,i)=>i)}
}
function campaign(){
 let seed=3691548,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let S={sources:0,assignments:0,inhabited:0,witness:0,unknown:0,affine:0,parallel:0,capChecks:0,work:0},rows=[];
 for(let t=0;t<700;t++){
  let k=2+rnd(6),T=[],initial=[],order=Array.from({length:k},(_,i)=>i);for(let i=k-1;i>0;i--){let j=rnd(i+1);[order[i],order[j]]=[order[j],order[i]]}
  let next=Array(k);for(let i=0;i<k;i++)next[order[i]]=order[(i+1)%k];
  for(let a=0;a<k;a++){initial.push(T.length);T.push([a,a,rnd(k)],[a,next[a],rnd(k)]);if(t%2)for(let c=0;c<k;c++){if(rnd(5)===0)T.push([a,next[a],c]);if(rnd(9)===0)T.push([a,a,c])}}
  let A=T.map((_,i)=>i),sat=false;
  function rec(a,B,C){if(a===k){sat=true;S.assignments++;return}for(const j of A){let x=T[j];if(x[0]===a&&!(B>>x[1]&1)&&!(C>>x[2]&1))rec(a+1,B|1<<x[1],C|1<<x[2])}}rec(0,0,0);
  let w=0,z=solve(k,T,A,0,1,initial,(n=1)=>w+=n);ck((z.status==="WITNESS")===sat,"functional truth");S.sources++;S.inhabited+=sat;S.witness+=z.status==="WITNESS";S.unknown+=z.status==="UNKNOWN";S.affine+=z.affineTrials>0;S.parallel+=z.matchingCalls>0;S.work+=w;
  let used=0,stop=Symbol(),refused=false;try{solve(k,T,A,0,1,initial,(n=1)=>{if(used+n>w-1)throw stop;used+=n})}catch(e){if(e!==stop)throw e;refused=true}ck(refused,"cap");S.capChecks++;
 }
 for(let n of [1,4,16,64,128,256]){let a=rail(n),w=0,z=solve(a.k,a.T,a.A,0,1,a.initial,(v=1)=>w+=v);ck(z.status==="WITNESS"&&z.rank===n&&z.affineTrials===1,"rail rank");rows.push({n,k:a.k,work:w,rank:z.rank,trials:z.affineTrials})}
 return {S,rows}
}
module.exports={solve,rail,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(),null,2));

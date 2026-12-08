'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Exact colour partition bucket elimination.
function orbitAcquire(n,source,caps={}){
 const ck=(b,s)=>{if(!b)throw Error(s)},stop={},limit=caps.work??3e7,mem=caps.cells??5e6,w=caps.width??3;
 ck([n,limit,mem,w].every(Number.isSafeInteger)&&n>=0&&limit>=0&&mem>=0&&w>=0&&w<=9,"limits");
 let work=0,cells=0,steps=0,peak=0,tests=0,rows=0,nonpair=0,coalesced=0;
 const pay=k=>{if(!Number.isSafeInteger(k)||k<0||k>limit-work)throw stop;work+=k},reserve=k=>{if(!Number.isSafeInteger(k)||k<0||k>mem-cells)throw stop;cells+=k};
 const done=(status,extra={})=>({status,work,cells,steps,peak,tests,rows,nonpair,coalesced,...extra});
 const canon=x=>{pay(1+x.length);let p=[-1,-1,-1],k=0;return x.map(a=>{if(p[a]<0)p[a]=k++;return p[a]}).join("")};
 const reps=(d)=>{let out=[],a=[];function go(k){pay(1);if(a.length===d){reserve(1+d);out.push(a.slice());return}for(let i=0;i<Math.min(3,k+1);i++){a.push(i);go(Math.max(k,i+1));a.pop()}}go(0);return out};
 try{
  pay(1+n+source.length);reserve(n);let factors=[],history=[],live=new Set(Array.from({length:n},(_,i)=>i)),cache=new Map();
  const patterns=d=>{if(!cache.has(d))cache.set(d,reps(d));return cache.get(d)};
  for(const f of source){
   ck(Array.isArray(f.scope)&&Array.isArray(f.allow),"factor");pay(1+f.scope.length);reserve(1+f.scope.length);
   ck(f.scope.every(v=>Number.isSafeInteger(v)&&v>=0&&v<n)&&new Set(f.scope).size===f.scope.length,"scope");
   if(f.scope.length>w+1)return done("UNKNOWN",{reason:"input factor width"});
   const allow=new Set();for(const a of f.allow){pay(1+a.length);ck(a.length===f.scope.length&&a.every(x=>Number.isInteger(x)&&x>=0&&x<3),"pattern");const k=canon(a);reserve(k.length+1);allow.add(k)}
   if(!allow.size)return done("EMPTY");factors.push({scope:f.scope.slice(),allow});
  }
  const original=factors.slice();reserve(factors.length);
  const x=new Int8Array(n).fill(-1);reserve(n);
  function admits(f){pay(1+f.scope.length);return f.allow.has(canon(f.scope.map(v=>x[v])))}
  // Maintain actual incidence and pair multiplicities incrementally.
  // An eligible degree bucket contains exactly the live vertices with that degree.
  const incidence=Array.from({length:n},()=>new Set()),adj=Array.from({length:n},()=>new Map()),byScope=new Map(),eligible=Array.from({length:w+1},()=>new Set());
  reserve(2*n+w+1);
  for(let u=0;u<n;u++){pay(1);eligible[0].add(u)}
  function shift(u,v,delta){
   pay(1);const A=adj[u],before=A.size,old=A.get(v)??0,next=old+delta;ck(next>=0,"multiplicity");
   if(live.has(u)&&before<=w)eligible[before].delete(u);
   if(next){if(!old)reserve(1);A.set(v,next)}else A.delete(v);
   if(live.has(u)&&A.size<=w)eligible[A.size].add(u);
  }
  function scopeKey(B){pay(1+B.length);return B.join(",")}
  function insert(f){const k=scopeKey(f.scope);if(!byScope.has(k)){reserve(1+k.length);byScope.set(k,new Set())}
   reserve(1);byScope.get(k).add(f);
   for(const u of f.scope){pay(1);reserve(1);incidence[u].add(f);for(const v of f.scope)if(v!==u)shift(u,v,1)}
  }
  function remove(f){const k=scopeKey(f.scope),S=byScope.get(k);ck(S&&S.delete(f),"scope index");if(!S.size)byScope.delete(k);
   for(const u of f.scope){pay(1);ck(incidence[u].delete(f),"incidence");for(const v of f.scope)if(v!==u)shift(u,v,-1)}
  }
  for(const f of factors)insert(f);
  while(live.size){
   let d=0;while(d<=w&&!eligible[d].size){pay(1);d++}
   if(d>w)return done("UNKNOWN",{reason:"boundary width"});
   const v=eligible[d].values().next().value;peak=Math.max(peak,d);
   const B=[...adj[v].keys()].sort((a,b)=>{pay(1);return a-b}),bucket=[...incidence[v]];reserve(B.length+bucket.length);pay(1+bucket.length);
   const section=new Map();const allowed=new Set();let universal=true;
   for(const a of patterns(d)){
    rows++;pay(1+d);for(let i=0;i<d;i++)x[B[i]]=a[i];
    let chosen=-1,k=a.length?Math.max(...a)+1:0;
    // Try each existing colour class, plus exactly one unused colour.
    for(let c=0;c<Math.min(3,k+1);c++){pay(1);tests++;x[v]=c;if(bucket.every(admits)){chosen=c;break}}
    const key=a.join("");if(chosen>=0){reserve(2+key.length);section.set(key,chosen);allowed.add(key)}else universal=false
   }
   if(!allowed.size)return done("EMPTY");
   history.push({v,B,section});reserve(1+B.length);steps++;eligible[d].delete(v);live.delete(v);for(const f of bucket)remove(f);
   if(!universal){
    if(d>=3)nonpair++;
    // Same ordered boundary: conjunction is intersection, not a new dimension.
    const match=byScope.get(scopeKey(B))?.values().next().value;
    if(match){const intersection=new Set();for(const a of allowed){pay(1+a.length);if(match.allow.has(a)){reserve(1+a.length);intersection.add(a)}}if(!intersection.size)return done("EMPTY");
     // Do not mutate the original replay factor or earlier history.
     remove(match);insert({scope:B,allow:intersection});coalesced++;
    }else{insert({scope:B,allow:allowed});reserve(1)}
   }
  }
  // Reopen actual colour names using the retained canonical section.
  for(let i=history.length-1;i>=0;i--){const {v,B,section}=history[i],a=B.map(u=>x[u]);pay(1+B.length);ck(a.every(c=>c>=0),"reopen order");const key=canon(a),c=section.get(key);ck(c!==undefined,"section");
   const names=[...new Set(a)];for(let t=0;t<3;t++)if(!names.includes(t))names.push(t);x[v]=names[c];
  }
  ck(original.every(admits),"original factor replay");return done("WITNESS",{colour:Array.from(x)})
 }catch(e){if(e!==stop)throw e;return done("UNKNOWN",{reason:"budget"})}
}

function graphOrbit(n,E,caps,O){
 const q=orbitAcquire(n,E.map(([u,v])=>({scope:[u,v],allow:[[0,1]]})),caps);if(q.status!=="WITNESS")return q;
 const cost=1+2*n+12*E.length,mem=2*n+E.length;if(q.work+cost>(caps.work??3e7)||q.cells+mem>(caps.cells??5e6))return {...q,status:"UNKNOWN",colour:undefined,reason:"signed replay cap"};
 const mod=x=>(x%3+3)%3,word=q.colour.flatMap(a=>a===0?[1,2]:a===1?[2,2]:[1,1]);for(const [u,v] of E)word.push(mod(q.colour[u]-q.colour[v]));const S=O.colouringSource(n,E);
 if(!word.every(a=>a===1||a===2)||!S.rows.every(row=>mod(row.reduce((s,[j,a])=>s+a*word[j],0))===0))throw Error("signed replay");
 return {...q,word,work:q.work+cost,cells:q.cells+mem}
}

function campaign(O,Old){
 const ck=(b,s)=>{if(!b)throw Error(s)},caps={work:3e7,cells:5e6,width:4},R=[[0,0,0],[0,0,1],[0,1,0],[0,1,1],[0,1,2]];
 let graphs=0,points=0,random=0,factorPoints=0,refused=0;
 for(let n=1;n<=5;n++){let P=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)P.push([i,j]);for(let m=0;m<2**P.length;m++){const E=P.filter((_,i)=>m>>i&1);let yes=false;for(let k=0;k<3**n;k++){let x=Array.from({length:n},(_,i)=>Math.floor(k/3**i)%3);points++;if(E.every(([u,v])=>x[u]!==x[v]))yes=true}let q=graphOrbit(n,E,caps,O);ck(q.status===(yes?"WITNESS":"EMPTY"),"graph oracle");graphs++}}
 let seed=369111,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n);
 const key=a=>{let names=[...new Set(a)];return a.map(x=>names.indexOf(x)).join("")};
 for(let t=0;t<240;t++){let n=3+rnd(5),F=[];for(let k=0;k<1+rnd(12);k++){let I=new Set();while(I.size<3)I.add(rnd(n));let mask=rnd(32);F.push({scope:[...I],allow:R.filter((_,i)=>mask>>i&1)})}
  let yes=false;for(let k=0;k<3**n;k++){let x=Array.from({length:n},(_,i)=>Math.floor(k/3**i)%3);factorPoints++;if(F.every(f=>f.allow.some(a=>a.join("")===key(f.scope.map(i=>x[i])))))yes=true}
  let q=orbitAcquire(n,F,caps);if(q.status==="UNKNOWN")refused++;else ck(q.status===(yes?"WITNESS":"EMPTY"),"factor oracle");random++
 }
 // All 32 ternary masks and every ordered pair of masks glued through one variable.
 let twoLeg=0,nonPairwise=0;const tuple=(n,k)=>Array.from({length:n},(_,i)=>Math.floor(k/3**i)%3);
 const admits=(m,x)=>Boolean(m>>R.findIndex(a=>a.join("")===key(x))&1);
 for(let m=0;m<32;m++){
  const T=Array.from({length:27},(_,k)=>tuple(3,k)).filter(x=>admits(m,x)),P=[[0,1],[0,2],[1,2]].map(([i,j])=>new Set(T.map(x=>2*Number(x[i]===x[j]))));
  const J=Array.from({length:27},(_,k)=>tuple(3,k)).filter(x=>[[0,1],[0,2],[1,2]].every(([i,j],l)=>P[l].has(2*Number(x[i]===x[j]))));
  if(J.length!==T.length)nonPairwise++;
 }
 for(let a=0;a<32;a++)for(let b=0;b<32;b++){
  const F=[{scope:[0,1,2],allow:R.filter((_,i)=>a>>i&1)},{scope:[1,2,3],allow:R.filter((_,i)=>b>>i&1)}];
  let yes=false;for(let k=0;k<81;k++){let x=tuple(4,k);if(admits(a,x.slice(0,3))&&admits(b,x.slice(1)))yes=true}
  const q=orbitAcquire(4,F,caps);ck(q.status===(yes?"WITNESS":"EMPTY"),"two-leg composition");twoLeg++;
 }
 let maskTests=0;for(let a=0;a<32;a++)for(let b=0;b<32;b++){const F=[{scope:[0,1,2],allow:R.filter((_,i)=>a>>i&1)},{scope:[2,3,4],allow:R.filter((_,i)=>b>>i&1)}];let q=orbitAcquire(5,F,{...caps,width:3});ck(q.status===((a&&b)?"WITNESS":"EMPTY"),"one-leg gluing");maskTests++}
 let family=[];for(let k of [4,16,64,256]){let n=k+3,E=[];for(let i=0;i<3;i++)for(let j=3;j<n;j++)E.push([i,j]);
  let q=graphOrbit(n,E,{...caps,width:3},O),old=Old.graphAcquire(n,E,{...caps,core:0,piece:4});ck(q.status==="WITNESS"&&q.peak===3&&q.nonpair>0&&old.status==="UNKNOWN","three-connected family");family.push({n,edges:E.length,steps:q.steps,peak:q.peak,rows:q.rows,tests:q.tests,work:q.work,coalesced:q.coalesced,old:old.status})}
 // Star plus triangle: K4, pair projections of star alone are universal.
 const F=[{scope:[0,1,2],allow:R.slice(0,4)},...[ [0,1],[0,2],[1,2] ].map(scope=>({scope,allow:[[0,1]]}))];ck(orbitAcquire(3,F,caps).status==="EMPTY","rainbow obstruction");
 for(let k of ["work","cells"])ck(orbitAcquire(1,[],{...caps,[k]:0}).status==="UNKNOWN","budget");
 return {graphs,points,random,factorPoints,refused,maskTests,twoLeg,nonPairwise,family}
}
module.exports={orbitAcquire,graphOrbit,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_kernel_overlap_20261208.js'),require('./check_pnp_colour_orbit_separator_20261208.js')),null,2));

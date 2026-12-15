"use strict";
// Classical weighted zero-suppressed decision diagrams and exact-cover generating functions.
// Original full-row square-free quotient only; not an arbitrary signed wave reduction.
function engine(W,E){
 const ck=(v,m)=>{if(!v)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i);
 // Exact original full-row coefficient quotient: x_r^2=0.
 // Weighted zero-suppressed decision DAG over square-free monomials.
 function count(C,n,B=range(C.length),P=[],opt={}){
  const cap=opt.work??2000000,limit=opt.nodeLimit??100000,stop=Symbol(),T={work:0,rank:null,order:[],nodes:0,terminalNodes:0,addCalls:0,joinCalls:0,splitCalls:0,memoHits:0,overlapCuts:0,eliminated:0,maxScope:0,completed:false};
  function pay(v=1){if(v>cap-T.work)throw stop;T.work+=v;}
  const out=(status,e={})=>({status,T,...e});
  try{
   pay(1+n+C.length+B.length);const g=W.chart(C,n,B,P,pay);
   if(g.inconsistent)return out("COUNT",{kind:"affine",count:"0"});
   T.rank=g.rank;const U=g.U,idx=new Map(U.map((r,i)=>[r,i]));
   // Original row order by default; optional supplied permutation only
   // changes sharing and pivot preference, never the represented family.
   const ord=opt.rowOrder??U;
   ck(ord.length===U.length&&new Set(ord).size===U.length&&ord.every(r=>idx.has(r)),"row order");
   const pos=new Map(ord.map((r,i)=>[r,i])),N=[],terms=new Map(),unique=new Map(),adds=new Map(),joins=new Map(),splits=new Map();
   function push(v){pay();if(N.length>=limit)throw stop;N.push(v);T.nodes=N.length;return N.length-1;}
   function terminal(v){pay();const k=v.toString();if(terms.has(k))return terms.get(k);const j=push({v:Infinity,c:v});terms.set(k,j);T.terminalNodes++;return j;}
   const Z=terminal(0n),O=terminal(1n);
   function node(v,l,h){pay();if(h===Z)return l;ck(N[l].v>v&&N[h].v>v,"ordered DAG");const k=v+":"+l+":"+h;if(unique.has(k))return unique.get(k);const j=push({v,l,h});unique.set(k,j);return j;}
   function at(a,v){return N[a].v===v?[N[a].l,N[a].h]:[a,Z];}
   function plus(a,b){pay();T.addCalls++;if(a===Z)return b;if(b===Z)return a;const k=a<b?a+":"+b:b+":"+a;if(adds.has(k)){T.memoHits++;return adds.get(k);}
    const v=Math.min(N[a].v,N[b].v);let z;if(v===Infinity)z=terminal(N[a].c+N[b].c);else{const [l,h]=at(a,v),[s,t]=at(b,v);z=node(v,plus(l,s),plus(h,t));}adds.set(k,z);return z;}
   function join(a,b){pay();T.joinCalls++;if(a===Z||b===Z)return Z;if(a===O)return b;if(b===O)return a;const k=a<b?a+":"+b:b+":"+a;if(joins.has(k)){T.memoHits++;return joins.get(k);}
    const v=Math.min(N[a].v,N[b].v);let z;if(v===Infinity)z=terminal(N[a].c*N[b].c);else{const [l,h]=at(a,v),[s,t]=at(b,v);if(h!==Z&&t!==Z)T.overlapCuts++;
     z=node(v,join(l,s),plus(join(h,s),join(l,t)));}joins.set(k,z);return z;}
   function split(a,v){pay();T.splitCalls++;const k=a+":"+v;if(splits.has(k)){T.memoHits++;return splits.get(k);}
    let z;if(N[a].v>v)z=[a,Z];else if(N[a].v===v)z=[N[a].l,N[a].h];else{const [l,h]=split(N[a].l,v),[s,t]=split(N[a].h,v);z=[node(N[a].v,l,s),node(N[a].v,h,t)];}splits.set(k,z);return z;}
   function monomial(S){let a=O;for(let i=S.length-1;i>=0;i--)a=node(S[i],Z,a);return a;}
   let F=g.V.map(j=>{const S=C[j].map(r=>pos.get(r)).sort((a,b)=>a-b);return {S,a:plus(O,monomial(S))};});
   const alive=new Set(range(U.length));let scalar=O;
   while(alive.size){
    const post=new Map([...alive].map(v=>[v,[]]));for(const f of F)for(const v of f.S){pay();post.get(v).push(f);}
    let v=-1,best=null;
    for(const r of alive){const a=post.get(r),s=new Set();for(const f of a){pay(1+f.S.length);for(const t of f.S)s.add(t);}
     const score=[s.size,a.length,r];if(!best||score[0]<best[0]||score[0]===best[0]&&(score[1]<best[1]||score[1]===best[1]&&r<v)){v=r;best=score;}}
    if(opt.fixedOrder)v=alive.values().next().value;
    alive.delete(v);T.order.push(ord[v]);T.eliminated++;
    const a=post.get(v),gone=new Set(a);F=F.filter(f=>!gone.has(f));
    const S=[...new Set(a.flatMap(f=>f.S))].filter(r=>r!==v).sort((a,b)=>a-b);T.maxScope=Math.max(T.maxScope,S.length);
    // Two-sided exact-one: L is no payment yet, H is exactly one.
    // The H*H branch is forbidden by original integral geometry.
    let L=O,H=Z;
    for(const f of a){const [l,h]=split(f.a,v);H=plus(join(H,l),join(L,h));L=join(L,l);}
    if(H===Z){T.completed=true;return out("COUNT",{kind:"coefficient",count:"0"});}
    if(S.length)F.push({S,a:H});else scalar=join(scalar,H);
   }
   ck(F.length===0&&N[scalar].v===Infinity,"closed original rows");
   T.completed=true;return out("COUNT",{kind:"coefficient",count:N[scalar].c.toString()});
  }catch(e){if(e===stop)return out("UNKNOWN",{reason:"symbolic support work/node cap"});throw e;}
 }
 function acquire(C,n,B=range(C.length),P=[],opt={}){
  const cap=opt.work??2000000;let work=0,queries=0;P=P.slice();
  function query(){const q=count(C,n,B,P,{...opt,rowOrder:undefined,work:cap-work});work+=q.T.work;queries++;return q;}
  let q=query();if(q.status==="UNKNOWN")return {status:"UNKNOWN",work,queries};
  if(q.count==="0"){const v=E.replay(C,n,B,P,q,{work:opt.replayWork??2000000});if(v.status!=="VERIFIED")return {status:"UNKNOWN",work,queries,reason:"replay cap"};return {status:"REFUSED",cert:{bank:B,pins:P,query:q},work,queries,replay:v};}
  while(P.length<n/3){const paid=new Set(P.flatMap(j=>C[j])),r=range(n).find(r=>!paid.has(r));let found=false;
   for(const j of B.filter(j=>C[j].includes(r)&&C[j].every(s=>!paid.has(s)))){P.push(j);q=query();if(q.status==="UNKNOWN")return {status:"UNKNOWN",work,queries};if(q.count!=="0"){found=true;break;}P.pop();}
   ck(found,"positive original partition");}
  ck(new Set(P.flatMap(j=>C[j])).size===n,"original witness");return {status:"WITNESS",W:P,work,queries};
 }
 return {count,acquire,replay:E.replay,verifyReturn:E.verifyReturn};
}
function controls(S,E){
 const ck=(x,m)=>{if(!x)throw Error(m)};let seed=369951,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};const T={sources:0,subsets:0,queries:0,positive:0,zero:0,acquired:0,refused:0,replay:0,caps:0,overlapCuts:0,tamper:0};
 for(let t=0;t<160;t++){
  const n=3*(1+rnd(4)),C=Array.from({length:4+rnd(9)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);const Ws=[];
  for(let b=0;b<2**C.length;b++){T.subsets++;const w=C.map((_,j)=>j).filter(j=>b>>j&1);if(w.length===n/3&&new Set(w.flatMap(j=>C[j])).size===n)Ws.push(w);}
  for(let i=0;i<3;i++){const B=C.map((_,j)=>j).filter(()=>rnd(4)!==0),P=i&&B.length?[B[rnd(B.length)]]:[],want=Ws.filter(w=>P.every(j=>w.includes(j))&&w.every(j=>B.includes(j))).length;
   const z=E.count(C,n,B,P,{work:10000000});ck(z.status==="COUNT"&&z.count===String(want),"old coefficient");
   for(const fixedOrder of [false,true]){const q=S.count(C,n,B,P,{work:10000000,fixedOrder});ck(q.status==="COUNT"&&q.count===String(want),"squarefree count");ck(S.replay(C,n,B,P,q).status==="VERIFIED","independent replay");T.queries++;T.positive+=want>0;T.zero+=!want;T.replay++;T.overlapCuts+=q.T.overlapCuts??0;
    if(!T.tamper&&q.kind==="coefficient"){let ok=false;try{S.replay(C,n,B,P,{...q,count:String(want+1)});}catch(e){ok=true;}ck(ok,"tamper");T.tamper++;}
   }}
  const B=C.map((_,j)=>j),z=S.acquire(C,n,B,[],{work:10000000});ck(z.status===(Ws.length?"WITNESS":"REFUSED"),"acquisition");if(z.status==="WITNESS")T.acquired++;else{T.refused++;const v=S.verifyReturn(C,n,z.cert);ck(v.status==="VERIFIED"&&Ws.every(w=>w.some(j=>v.E.includes(j))),"return");}
  ck(S.count(C,n,B,[],{work:0}).status==="UNKNOWN","cap");T.caps++;T.sources++;
 }
 // Four selected copies pay each row four times. Mod3 alias cannot
 // enter square-free product; duplicate original IDs still count.
 const C=Array.from({length:4},()=>[0,1,2]),q=S.count(C,3);ck(q.count==="4","alias");
 return {T,alias:q};
}
module.exports={engine,controls};
if(require.main===module){const W=require("./check_pnp_bidi_cardinality_wave_20261215.js").engine(),E=require("./check_pnp_bidi_cardinality_coefficient_20261215.js").engine(W);console.log(JSON.stringify(controls(engine(W,E),E)));}

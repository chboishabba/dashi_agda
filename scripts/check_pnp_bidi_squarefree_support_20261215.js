"use strict";
// Classical weighted zero-suppressed decision diagrams and exact-cover generating functions.
// Original full-row square-free quotient only; not an arbitrary signed wave reduction.
function engine(W,E){
 const ck=(v,m)=>{if(!v)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i);
 // Exact original full-row coefficient quotient: x_r^2=0.
 // Weighted zero-suppressed decision DAG over square-free monomials.
 function count(C,n,B=range(C.length),P=[],opt={}){
  const cap=opt.work??2000000,limit=opt.nodeLimit??100000,stop=Symbol(),T={work:0,rank:null,order:[],nodes:0,terminalNodes:0,addCalls:0,joinCalls:0,splitCalls:0,memoHits:0,overlapCuts:0,eliminated:0,maxScope:0,completed:false,allocated:0,peakNodes:0,compactions:0,lastLive:0,reclaimed:0};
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
   function push(v){pay();if(N.length>=limit)throw stop;N.push(v);T.nodes=N.length;T.allocated++;T.peakNodes=Math.max(T.peakNodes,T.nodes);return N.length-1;}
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
   function finish(count){
    const q=out("COUNT",{kind:"coefficient",count:count.toString()});
    if(opt.proof){pay(N.length+adds.size+joins.size+splits.size);q.proof={rowOrder:ord,nodes:N.map(a=>a.v===Infinity?["t",a.c.toString()]:["n",a.v,a.l,a.h]),adds:[...adds],joins:[...joins],splits:[...splits]};}
    T.completed=true;return q;
   }
   let F=g.V.map(j=>{const S=C[j].map(r=>pos.get(r)).sort((a,b)=>a-b);return {S,a:plus(O,monomial(S))};});
   const alive=new Set(range(U.length));let scalar=O;
   function compact(){
    // Between complete buckets only. Every in-flight operation has
    // finished. Retain the exact root DAGs, clear stale memo identities.
    const keep=new Set([Z,O]),todo=F.map(f=>f.a).concat(scalar);
    while(todo.length){pay();const a=todo.pop();if(keep.has(a))continue;keep.add(a);if(N[a].v!==Infinity)todo.push(N[a].l,N[a].h);}
    T.lastLive=keep.size;
    if(keep.size*4>=N.length*3)return;
    const old=N.slice(),remap=new Map();pay(old.length);N.length=0;terms.clear();unique.clear();adds.clear();joins.clear();splits.clear();
    for(let i=0;i<old.length;i++)if(keep.has(i)){const a=old[i],j=a.v===Infinity?terminal(a.c):node(a.v,remap.get(a.l),remap.get(a.h));remap.set(i,j);}
    ck(remap.get(Z)===Z&&remap.get(O)===O,"constants");
    for(const f of F){pay();f.a=remap.get(f.a);}scalar=remap.get(scalar);
    T.compactions++;T.reclaimed+=old.length-N.length;
   }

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
    if(H===Z)return finish(0n);
    if(S.length)F.push({S,a:H});else scalar=join(scalar,H);
    if(opt.compact&&!opt.proof&&N.length>=(opt.compactThreshold??Math.floor(limit/3)))compact();
   }
   ck(F.length===0&&N[scalar].v===Infinity,"closed original rows");
   return finish(N[scalar].c);
  }catch(e){if(e===stop)return out("UNKNOWN",{reason:"symbolic support work/node cap"});throw e;}
 }

 // Independently check a completed algebraic proof DAG. No search,
 // no producer node creation, no materialization of payment masks.
 // Every referenced operation must satisfy its exact local recurrence.
 function replaySymbolic(C,n,B,P,q,opt={}){
  if(q.status==="UNKNOWN")return {status:"UNKNOWN"};
  if(q.kind!=="coefficient")return E.replay(C,n,B,P,q,opt);
  const cap=opt.work??2000000,stop=Symbol(),T={work:0,checkedAdd:0,checkedJoin:0,checkedSplit:0,nodes:0,steps:0};
  function pay(v=1){if(v>cap-T.work)throw stop;T.work+=v;}
  try{
   pay(1+n+C.length+B.length);const g=W.chart(C,n,B,P,pay),p=q.proof;
   ck(!g.inconsistent&&p&&Array.isArray(p.nodes)&&Array.isArray(p.rowOrder),"symbolic proof source");
   const ord=p.rowOrder,rows=new Set(g.U);
   ck(ord.length===rows.size&&new Set(ord).size===rows.size&&ord.every(r=>rows.has(r)),"proof row order");
   const pos=new Map(ord.map((r,i)=>[r,i])),N=[],term=new Map(),unique=new Map();
   function valid(a){return Number.isInteger(a)&&a>=0&&a<N.length;}
   for(const a of p.nodes){pay();ck(Array.isArray(a),"proof node");let v;
    if(a[0]==="t"){ck(a.length===2&&typeof a[1]==="string"&&/^(0|[1-9][0-9]*)$/.test(a[1])&&!term.has(a[1]),"canonical terminal");term.set(a[1],N.length);v={v:Infinity,c:BigInt(a[1])};}
    else{const [tag,r,l,h]=a;ck(tag==="n"&&a.length===4&&Number.isInteger(r)&&r>=0&&r<ord.length&&valid(l)&&valid(h)&&N[l].v>r&&N[h].v>r&&!(N[h].v===Infinity&&N[h].c===0n),"canonical ordered node");
     const k=r+":"+l+":"+h;ck(!unique.has(k),"duplicate node");unique.set(k,N.length);v={v:r,l,h};}
    N.push(v);T.nodes++;
   }
   function terminal(c){pay();const a=term.get(c.toString());ck(valid(a),"terminal present");return a;}
   const Z=terminal(0n),O=terminal(1n);
   function node(v,l,h){pay();if(h===Z)return l;const a=unique.get(v+":"+l+":"+h);ck(valid(a),"node present");return a;}
   function at(a,v){return N[a].v===v?[N[a].l,N[a].h]:[a,Z];}
   function read(a,split=false){ck(Array.isArray(a),"operation list");const m=new Map();for(const x of a){pay();ck(Array.isArray(x)&&x.length===2&&typeof x[0]==="string"&&!m.has(x[0])&&(split?Array.isArray(x[1])&&x[1].length===2&&x[1].every(valid):valid(x[1])),"operation entry");m.set(x[0],x[1]);}return m;}
   const A=read(p.adds),J=read(p.joins),S=read(p.splits,true),ca=new Set(),cj=new Set(),cs=new Set();
   const key=(a,b)=>a<b?a+":"+b:b+":"+a;
   function plus(a,b){pay();if(a===Z)return b;if(b===Z)return a;const k=key(a,b),z=A.get(k);ck(valid(z),"missing addition");if(ca.has(k))return z;
    const v=Math.min(N[a].v,N[b].v);let want;
    if(v===Infinity)want=terminal(N[a].c+N[b].c);else{const [l,h]=at(a,v),[s,t]=at(b,v);want=node(v,plus(l,s),plus(h,t));}
    ck(z===want,"addition identity");ca.add(k);T.checkedAdd++;return z;}
   function join(a,b){pay();if(a===Z||b===Z)return Z;if(a===O)return b;if(b===O)return a;const k=key(a,b),z=J.get(k);ck(valid(z),"missing join");if(cj.has(k))return z;
    const v=Math.min(N[a].v,N[b].v);let want;
    if(v===Infinity)want=terminal(N[a].c*N[b].c);else{const [l,h]=at(a,v),[s,t]=at(b,v);want=node(v,join(l,s),plus(join(h,s),join(l,t)));}
    ck(z===want,"disjoint join identity");cj.add(k);T.checkedJoin++;return z;}
   function split(a,v){pay();const k=a+":"+v,z=S.get(k);ck(Array.isArray(z),"missing split");if(cs.has(k))return z;
    let want;if(N[a].v>v)want=[a,Z];else if(N[a].v===v)want=[N[a].l,N[a].h];else{const [l,h]=split(N[a].l,v),[s,t]=split(N[a].h,v);want=[node(N[a].v,l,s),node(N[a].v,h,t)];}
    ck(z[0]===want[0]&&z[1]===want[1],"split identity");cs.add(k);T.checkedSplit++;return z;}
   // Reconstruct every original factor independently from the source,
   // then check all incident factors at each recorded elimination.
   let F=g.V.map(j=>{const S=C[j].map(r=>pos.get(r)).sort((a,b)=>a-b);let a=O;for(let i=S.length-1;i>=0;i--)a=node(S[i],Z,a);return {S,a:plus(O,a)};}),scalar=O;
   const alive=new Set(ord);
   ck(Array.isArray(q.T.order),"elimination order");
   for(let t=0;t<q.T.order.length;t++){
    const r=q.T.order[t];ck(alive.has(r),"original elimination");alive.delete(r);const v=pos.get(r);
    pay(1+F.length);const a=F.filter(f=>f.S.includes(v));F=F.filter(f=>!f.S.includes(v));const scope=[...new Set(a.flatMap(f=>f.S))].filter(s=>s!==v).sort((a,b)=>a-b);
    let L=O,H=Z;for(const f of a){const [l,h]=split(f.a,v);H=plus(join(H,l),join(L,h));L=join(L,l);}T.steps++;
    if(H===Z){ck(t===q.T.order.length-1&&q.count==="0","early zero count");return {status:"VERIFIED",...T,count:"0"};}
    if(scope.length)F.push({S:scope,a:H});else scalar=join(scalar,H);
   }
   ck(alive.size===0&&F.length===0&&N[scalar].v===Infinity&&N[scalar].c.toString()===q.count,"completed symbolic count");
   return {status:"VERIFIED",...T,count:q.count};
  }catch(e){if(e===stop)return {status:"UNKNOWN",...T};throw e;}
 }
 function verifyReturn(C,n,cert,opt={}){
  ck(cert.query.status==="COUNT"&&cert.query.count==="0","zero count premise");
  const v=cert.query.proof?replaySymbolic(C,n,cert.bank,cert.pins,cert.query,opt):E.replay(C,n,cert.bank,cert.pins,cert.query,opt);
  if(v.status!=="VERIFIED")return v;
  const g=W.chart(C,n,cert.bank,cert.pins,()=>{}),B=new Set(cert.pins.concat(g.V));
  return {status:"VERIFIED",E:range(C.length).filter(j=>!B.has(j)),replay:v};
 }
 function acquire(C,n,B=range(C.length),P=[],opt={}){
  const cap=opt.work??2000000;let work=0,queries=0;P=P.slice();
  function query(){const q=count(C,n,B,P,{...opt,rowOrder:undefined,work:cap-work});work+=q.T.work;queries++;return q;}
  let q=query();if(q.status==="UNKNOWN")return {status:"UNKNOWN",work,queries};
  if(q.count==="0"){const v=q.proof?replaySymbolic(C,n,B,P,q,{work:opt.replayWork??2000000}):E.replay(C,n,B,P,q,{work:opt.replayWork??2000000});if(v.status!=="VERIFIED")return {status:"UNKNOWN",work,queries,reason:"replay cap"};return {status:"REFUSED",cert:{bank:B,pins:P,query:q},work,queries,replay:v};}
  while(P.length<n/3){const paid=new Set(P.flatMap(j=>C[j])),r=range(n).find(r=>!paid.has(r));let found=false;
   for(const j of B.filter(j=>C[j].includes(r)&&C[j].every(s=>!paid.has(s)))){P.push(j);q=query();if(q.status==="UNKNOWN")return {status:"UNKNOWN",work,queries};if(q.count!=="0"){found=true;break;}P.pop();}
   ck(found,"positive original partition");}
  ck(new Set(P.flatMap(j=>C[j])).size===n,"original witness");return {status:"WITNESS",W:P,work,queries};
 }
 return {count,acquire,replay:E.replay,replaySymbolic,verifyReturn};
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

function proofControls(S,E){
 let seed=369961,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};const ck=(a,m)=>{if(!a)throw Error(m)},T={queries:0,proofs:0,zero:0,positive:0,work:0,checks:0,tamper:0,caps:0};
 for(let t=0;t<160;t++){const n=3*(1+rnd(4)),C=Array.from({length:4+rnd(9)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);const B=C.map((_,j)=>j);
  for(let k=0;k<3;k++){const bank=B.filter(()=>rnd(5)!==0),pins=k&&bank.length?[bank[rnd(bank.length)]]:[],q=S.count(C,n,bank,pins,{proof:true,work:10000000});ck(q.status==="COUNT","count");const v=S.replaySymbolic(C,n,bank,pins,q,{work:10000000});ck(v.status==="VERIFIED"&&E.replay(C,n,bank,pins,q).status==="VERIFIED","both replay");T.queries++;T.zero+=q.count==="0";T.positive+=q.count!=="0";T.proofs+=!!q.proof;T.work+=v.work;T.checks+=(v.checkedAdd??0)+(v.checkedJoin??0)+(v.checkedSplit??0);
   if(q.proof&&T.tamper===0&&q.proof.splits.length){let bad=JSON.parse(JSON.stringify(q));bad.proof.splits=[];let reject=false;try{S.replaySymbolic(C,n,bank,pins,bad)}catch(e){reject=true;}ck(reject,"missing split");T.tamper++;}
   if(q.proof){ck(S.replaySymbolic(C,n,bank,pins,q,{work:0}).status==="UNKNOWN","replay cap");T.caps++;}
  }
 }return T;
}
module.exports.proofControls=proofControls;

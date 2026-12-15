"use strict";
// Classical weighted zero-suppressed decision diagrams and exact-cover generating functions.
// Original full-row square-free quotient only; not an arbitrary signed wave reduction.
function engine(W,E){
 const ck=(v,m)=>{if(!v)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i);

 // Immutable support envelopes. The required/forbidden query is exact
 // for one root, but does not assert joint sufficiency over all roots.
 function envelope(N,Z,O,pay){
  const may=[],must=[];
  for(let i=0;i<N.length;i++){
   pay();const a=N[i];if(a.v===Infinity){may.push(0n);must.push(0n);}
   else{const bit=1n<<BigInt(a.v),h=must[a.h]|bit;may.push(may[a.l]|may[a.h]|bit);must.push(a.l===Z?h:must[a.l]&h);}
  }
  function fits(root,R,F,T){
   const memo=new Map();
   function go(a,Q){
    pay();if(T)T.meetFitCalls++;
    if(a===Z||(Q&~may[a])||(F&must[a]))return false;
    if(a===O)return Q===0n;
    if(memo.has(a))return memo.get(a);
    const {v,l,h}=N[a],bit=1n<<BigInt(v);
    // Any surviving call to a common node has exactly the same
    // required suffix: earlier required coordinates were paid.
    let yes;if(Q&bit)yes=!(F&bit)&&go(h,Q&~bit);
    else if(F&bit)yes=go(l,Q);else yes=go(l,Q)||go(h,Q);
    memo.set(a,yes);return yes;
   }return go(root,R);
  }
  function refuse(A,U,T){
   let union=0n,repeated=0n,fixed=0n;
   for(const a of A){pay();if(must[a]&fixed){if(T)T.meetMandatoryRefusals++;return true;}fixed|=must[a];repeated|=union&may[a];union|=may[a];}
   if(U&~union){if(T)T.meetMissingRefusals++;return true;}
   const unique=union&~repeated;
   for(const a of A){pay();const R=unique&may[a],F=fixed&~must[a];if((R||F&may[a])&&!fits(a,R,F,T)){if(T)T.meetLocalRefusals++;return true;}}
   return false;
  }
  return {refuse};
 }
 // Exact original full-row coefficient quotient: x_r^2=0.
 // Weighted zero-suppressed decision DAG over square-free monomials.
 function count(C,n,B=range(C.length),P=[],opt={}){
  const cap=opt.work??2000000,limit=opt.nodeLimit??100000,stop=Symbol(),T={work:0,rank:null,order:[],nodes:0,terminalNodes:0,addCalls:0,joinCalls:0,splitCalls:0,memoHits:0,overlapCuts:0,eliminated:0,maxScope:0,completed:false,allocated:0,peakNodes:0,compactions:0,lastLive:0,reclaimed:0,semijoinCalls:0,semijoinHits:0,semijoinPasses:0,semijoinCuts:0,semijoinRequired:0,meetCalls:0,meetStates:0,meetHits:0,meetBranches:0,meetForced:0,meetZero:0,meetFitCalls:0,meetMandatoryRefusals:0,meetMissingRefusals:0,meetLocalRefusals:0};
  function pay(v=1){if(v>cap-T.work)throw stop;T.work+=v;}
  const out=(status,e={})=>({status,T,...e});
  const decision=opt.decision===true;ck(!opt.semijoin||decision,'support-only projection');
  try{
   pay(1+n+C.length+B.length);const g=W.chart(C,n,B,P,pay);
   if(g.inconsistent)return out(decision?"DECISION":"COUNT",{kind:"affine",...(decision?{exists:false}:{count:"0"})});
   T.rank=g.rank;const U=g.U,idx=new Map(U.map((r,i)=>[r,i]));
   // Original row order by default; optional supplied permutation only
   // changes sharing and pivot preference, never the represented family.
   const ord=opt.rowOrder??U;
   ck(ord.length===U.length&&new Set(ord).size===U.length&&ord.every(r=>idx.has(r)),"row order");
   const pos=new Map(ord.map((r,i)=>[r,i])),N=[],terms=new Map(),unique=new Map(),adds=new Map(),joins=new Map(),splits=new Map(),filters=new Map(),cuts=[];let meetProof=null;
   function push(v){pay();if(N.length>=limit)throw stop;N.push(v);T.nodes=N.length;T.allocated++;T.peakNodes=Math.max(T.peakNodes,T.nodes);return N.length-1;}
   function terminal(v){pay();if(decision&&v>0n)v=1n;const k=v.toString();if(terms.has(k))return terms.get(k);const j=push({v:Infinity,c:v});terms.set(k,j);T.terminalNodes++;return j;}
   const Z=terminal(0n),O=terminal(1n);
   function node(v,l,h){pay();if(h===Z)return l;ck(N[l].v>v&&N[h].v>v,"ordered DAG");const k=v+":"+l+":"+h;if(unique.has(k))return unique.get(k);const j=push({v,l,h});unique.set(k,j);return j;}
   function at(a,v){return N[a].v===v?[N[a].l,N[a].h]:[a,Z];}
   function plus(a,b){pay();T.addCalls++;if(a===Z)return b;if(b===Z)return a;if(decision&&a===b)return a;const k=a<b?a+":"+b:b+":"+a;if(adds.has(k)){T.memoHits++;return adds.get(k);}
    const v=Math.min(N[a].v,N[b].v);let z;if(v===Infinity)z=terminal(N[a].c+N[b].c);else{const [l,h]=at(a,v),[s,t]=at(b,v);z=node(v,plus(l,s),plus(h,t));}adds.set(k,z);return z;}
   function join(a,b){pay();T.joinCalls++;if(a===Z||b===Z)return Z;if(a===O)return b;if(b===O)return a;const k=a<b?a+":"+b:b+":"+a;if(joins.has(k)){T.memoHits++;return joins.get(k);}
    const v=Math.min(N[a].v,N[b].v);let z;if(v===Infinity)z=terminal(N[a].c*N[b].c);else{const [l,h]=at(a,v),[s,t]=at(b,v);if(h!==Z&&t!==Z)T.overlapCuts++;
     z=node(v,join(l,s),plus(join(h,s),join(l,t)));}joins.set(k,z);return z;}
   function split(a,v){pay();T.splitCalls++;const k=a+":"+v;if(splits.has(k)){T.memoHits++;return splits.get(k);}
    let z;if(N[a].v>v)z=[a,Z];else if(N[a].v===v)z=[N[a].l,N[a].h];else{const [l,h]=split(N[a].l,v),[s,t]=split(N[a].h,v);z=[node(N[a].v,l,s),node(N[a].v,h,t)];}splits.set(k,z);return z;}
   // Left existential projection: disjoint right payment and complete
   // coverage of every pair-exclusive original obligation.
   function filter(a,b,R){
    pay();T.semijoinCalls++;if(a===Z||b===Z)return Z;
    const k=a+":"+b+":"+R.toString(16);if(filters.has(k)){T.semijoinHits++;return filters.get(k);}
    const r=R===0n?Infinity:(R&-R).toString(2).length-1,v=Math.min(N[a].v,N[b].v,r);let z;
    if(v===Infinity)z=O;else{const [l,h]=at(a,v),[s,t]=at(b,v),bit=1n<<BigInt(v),required=!!(R&bit),Q=R&~bit;
     z=node(v,plus(required?Z:filter(l,s,Q),filter(l,t,Q)),filter(h,s,Q));}
    filters.set(k,z);return z;
   }
   function monomial(S){let a=O;for(let i=S.length-1;i>=0;i--)a=node(S[i],Z,a);return a;}
   function finish(count){
    const q=out(decision?"DECISION":"COUNT",{kind:"coefficient",...(decision?{exists:count!==0n}:{count:count.toString()})});
    if(opt.proof){pay(N.length+adds.size+joins.size+splits.size+filters.size+cuts.length+(meetProof?.entries.length??0));q.proof={decision,rowOrder:ord,filters:[...filters],cuts,meet:meetProof,nodes:N.map(a=>a.v===Infinity?["t",a.c.toString()]:["n",a.v,a.l,a.h]),adds:[...adds],joins:[...joins],splits:[...splits]};}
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
    const old=N.slice(),remap=new Map();pay(old.length);N.length=0;terms.clear();unique.clear();adds.clear();joins.clear();splits.clear();filters.clear();
    for(let i=0;i<old.length;i++)if(keep.has(i)){const a=old[i],j=a.v===Infinity?terminal(a.c):node(a.v,remap.get(a.l),remap.get(a.h));remap.set(i,j);}
    ck(remap.get(Z)===Z&&remap.get(O)===O,"constants");
    for(const f of F){pay();f.a=remap.get(f.a);}scalar=remap.get(scalar);
    T.compactions++;T.reclaimed+=old.length-N.length;
   }

   function narrow(){
    // Candidate pairs share an original row; only exclusive obligations
    // can be required within this pair. All structural owners retained.
    const owners=new Map(),pairs=new Map();
    for(let i=0;i<F.length;i++)for(const r of F[i].S){pay();if(!owners.has(r))owners.set(r,[]);owners.get(r).push(i);}
    for(const a of owners.values())for(let h=0;h<a.length;h++)for(let l=h+1;l<a.length;l++){pay();const i=a[h],j=a[l],k=i+":"+j;
     if(!pairs.has(k))pairs.set(k,{i,j,shared:0});pairs.get(k).shared++;}
    const ranked=[];
    for(const q of pairs.values()){
     let R=0n,required=0;
     for(const r of new Set(F[q.i].S.concat(F[q.j].S))){pay();if(owners.get(r).every(i=>i===q.i||i===q.j)){R|=1n<<BigInt(r);required++;}}
     if(required||opt.optionalPairs)ranked.push({...q,R,required,score:2*required+q.shared});
    }
    pay(ranked.length);ranked.sort((a,b)=>b.score-a.score||a.i-b.i||a.j-b.j);T.semijoinPasses++;
    for(const {i,j,R,required} of ranked.slice(0,opt.pairLimit??4)){
     T.semijoinRequired+=required;
     for(const [a,b] of [[i,j],[j,i]]){
      const old=F[a].a,z=filter(old,F[b].a,R);
      if(z!==old){T.semijoinCuts++;if(opt.proof)cuts.push({step:T.order.length,i:a,j:b,R:R.toString(16)});F[a].a=z;}
      if(z===Z)return true;
     }
    }return false;
   }
   // Query the final backward demand directly against a multiset of
   // immutable forward roots. Never construct their joint product.
   function terminalMeet(){
    const rows=[...alive].sort((a,b)=>a-b),M=new Map(),env=opt.meetEnvelope?envelope(N,Z,O,pay):null,U=Array(rows.length+1).fill(0n);for(let t=rows.length-1;t>=0;t--)U[t]=U[t+1]|(1n<<BigInt(rows[t]));
    function go(t,roots){
     pay(1+roots.length);T.meetCalls++;
     if(roots.includes(Z)){T.meetZero++;return false;}
     const A=roots.filter(a=>a!==O).sort((a,b)=>a-b),key=t+":"+A.join(",");
     if(M.has(key)){T.meetHits++;return M.get(key)>=0;}
     if(t===rows.length){ck(!A.length,"terminal demand exhausted");M.set(key,0);T.meetStates++;return true;}
     if(env&&env.refuse(A,U[t],T)){M.set(key,-2);T.meetStates++;return false;}
     const v=rows[t],L=[],H=[];
     for(const a of A){pay();ck(N[a].v>=v,"remaining demand order");const [l,h]=at(a,v);L.push(l);H.push(h);}
     const forced=L.flatMap((a,i)=>a===Z?[i]:[]);if(forced.length===1)T.meetForced++;
     const seen=new Set();let result=-1;
     for(let i=0;i<A.length;i++){
      pay();if(H[i]===Z||forced.length>1||forced.length===1&&forced[0]!==i||seen.has(A[i]))continue;
      seen.add(A[i]);T.meetBranches++;
      const B=L.slice();B[i]=H[i];
      if(go(t+1,B)){result=i;break;}
     }
     M.set(key,result);T.meetStates++;return result>=0;
    }
    const initial=F.map(f=>f.a),yes=go(0,initial);
    if(opt.proof){
     // A positive existential certificate needs only the successful
     // original payer path. A refusal retains complete branch coverage.
     let entries;
     if(yes){entries=[];let roots=initial;
      for(let t=0;t<=rows.length;t++){
       pay(1+roots.length);const A=roots.filter(a=>a!==O).sort((a,b)=>a-b),key=t+":"+A.join(","),i=M.get(key);ck(Number.isInteger(i)&&i>=0,"positive meet path");
       entries.push([key,i]);if(t===rows.length)break;
       const v=rows[t];roots=A.map((a,j)=>at(a,v)[j===i?1:0]);
      }
     }else entries=[...M];
     T.meetExported=entries.length;meetProof={entries,envelope:!!env};
    }return finish(yes?1n:0n);
   }
   while(alive.size){
    if(opt.semijoin&&T.order.length>=(opt.semijoinMin??0)&&T.order.length%(opt.semijoinEvery??8)===0&&narrow())return finish(0n);
    if(decision&&opt.meetAfter!==undefined&&T.order.length>=opt.meetAfter)return terminalMeet();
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
  const decision=q.status==="DECISION";ck(decision?typeof q.exists==="boolean":q.status==="COUNT","proof status");
  if(q.kind!=="coefficient")return E.replay(C,n,B,P,decision?{...q,status:"COUNT",count:q.exists?"1":"0"}:q,opt);
  const cap=opt.work??2000000,stop=Symbol(),T={work:0,checkedAdd:0,checkedJoin:0,checkedSplit:0,nodes:0,steps:0};
  function pay(v=1){if(v>cap-T.work)throw stop;T.work+=v;}
  try{
   pay(1+n+C.length+B.length);const g=W.chart(C,n,B,P,pay),p=q.proof;
   ck(!g.inconsistent&&p&&Array.isArray(p.nodes)&&Array.isArray(p.rowOrder)&&!!p.decision===decision,"symbolic proof source");
   const ord=p.rowOrder,rows=new Set(g.U);
   ck(ord.length===rows.size&&new Set(ord).size===rows.size&&ord.every(r=>rows.has(r)),"proof row order");
   const pos=new Map(ord.map((r,i)=>[r,i])),N=[],term=new Map(),unique=new Map();
   function valid(a){return Number.isInteger(a)&&a>=0&&a<N.length;}
   for(const a of p.nodes){pay();ck(Array.isArray(a),"proof node");let v;
    if(a[0]==="t"){ck(a.length===2&&typeof a[1]==="string"&&/^(0|[1-9][0-9]*)$/.test(a[1])&&!term.has(a[1])&&(!decision||a[1]==="0"||a[1]==="1"),"canonical terminal");term.set(a[1],N.length);v={v:Infinity,c:BigInt(a[1])};}
    else{const [tag,r,l,h]=a;ck(tag==="n"&&a.length===4&&Number.isInteger(r)&&r>=0&&r<ord.length&&valid(l)&&valid(h)&&N[l].v>r&&N[h].v>r&&!(N[h].v===Infinity&&N[h].c===0n),"canonical ordered node");
     const k=r+":"+l+":"+h;ck(!unique.has(k),"duplicate node");unique.set(k,N.length);v={v:r,l,h};}
    N.push(v);T.nodes++;
   }
   function terminal(c){pay();const a=term.get(c.toString());ck(valid(a),"terminal present");return a;}
   const Z=terminal(0n),O=terminal(1n);
   function node(v,l,h){pay();if(h===Z)return l;const a=unique.get(v+":"+l+":"+h);ck(valid(a),"node present");return a;}
   function at(a,v){return N[a].v===v?[N[a].l,N[a].h]:[a,Z];}
   function read(a,split=false){ck(Array.isArray(a),"operation list");const m=new Map();for(const x of a){pay();ck(Array.isArray(x)&&x.length===2&&typeof x[0]==="string"&&!m.has(x[0])&&(split?Array.isArray(x[1])&&x[1].length===2&&x[1].every(valid):valid(x[1])),"operation entry");m.set(x[0],x[1]);}return m;}
   const A=read(p.adds),J=read(p.joins),S=read(p.splits,true),K=read(p.filters??[]),ca=new Set(),cj=new Set(),cs=new Set(),cf=new Set();
   const key=(a,b)=>a<b?a+":"+b:b+":"+a;
   function plus(a,b){pay();if(a===Z)return b;if(b===Z)return a;if(decision&&a===b)return a;const k=key(a,b),z=A.get(k);ck(valid(z),"missing addition");if(ca.has(k))return z;
    const v=Math.min(N[a].v,N[b].v);let want;
    if(v===Infinity)want=terminal(decision?1n:N[a].c+N[b].c);else{const [l,h]=at(a,v),[s,t]=at(b,v);want=node(v,plus(l,s),plus(h,t));}
    ck(z===want,"addition identity");ca.add(k);T.checkedAdd++;return z;}
   function join(a,b){pay();if(a===Z||b===Z)return Z;if(a===O)return b;if(b===O)return a;const k=key(a,b),z=J.get(k);ck(valid(z),"missing join");if(cj.has(k))return z;
    const v=Math.min(N[a].v,N[b].v);let want;
    if(v===Infinity)want=terminal(N[a].c*N[b].c);else{const [l,h]=at(a,v),[s,t]=at(b,v);want=node(v,join(l,s),plus(join(h,s),join(l,t)));}
    ck(z===want,"disjoint join identity");cj.add(k);T.checkedJoin++;return z;}
   function split(a,v){pay();const k=a+":"+v,z=S.get(k);ck(Array.isArray(z),"missing split");if(cs.has(k))return z;
    let want;if(N[a].v>v)want=[a,Z];else if(N[a].v===v)want=[N[a].l,N[a].h];else{const [l,h]=split(N[a].l,v),[s,t]=split(N[a].h,v);want=[node(N[a].v,l,s),node(N[a].v,h,t)];}
    ck(z[0]===want[0]&&z[1]===want[1],"split identity");cs.add(k);T.checkedSplit++;return z;}
   function filter(a,b,R){
    pay();if(a===Z||b===Z)return Z;
    const k=a+":"+b+":"+R.toString(16),z=K.get(k);ck(valid(z),"missing support filter");if(cf.has(k))return z;
    const r=R===0n?Infinity:(R&-R).toString(2).length-1,w=Math.min(N[a].v,N[b].v,r);let want;
    if(w===Infinity)want=O;else{const [l,h]=at(a,w),[s,t]=at(b,w),bit=1n<<BigInt(w),required=!!(R&bit),Q=R&~bit;
     want=node(w,plus(required?Z:filter(l,s,Q),filter(l,t,Q)),filter(h,s,Q));}
    ck(z===want,"support projection identity");cf.add(k);T.checkedFilter=(T.checkedFilter??0)+1;return z;
   }
   // Reconstruct every original factor independently from the source,
   // then check all incident factors at each recorded elimination.
   let F=g.V.map(j=>{const S=C[j].map(r=>pos.get(r)).sort((a,b)=>a-b);let a=O;for(let i=S.length-1;i>=0;i--)a=node(S[i],Z,a);return {S,a:plus(O,a)};}),scalar=O;
   const alive=new Set(ord);
   ck(Array.isArray(q.T.order),"elimination order");
   const cuts=p.cuts??[];ck(Array.isArray(cuts)&&(!cuts.length||decision),"support cuts");let ci=0;
   const isZero=decision?q.exists===false:q.count==="0";
   const verified=()=>({status:"VERIFIED",...T,...(decision?{exists:q.exists}:{count:q.count})});
   function applyCuts(t){
    while(ci<cuts.length&&cuts[ci].step===t){pay(1+F.length);const {i,j,R:s}=cuts[ci++];ck(Number.isInteger(i)&&Number.isInteger(j)&&i!==j&&F[i]&&F[j]&&typeof s==="string"&&/^[0-9a-f]+$/.test(s),"support cut indices");
     const R=BigInt("0x"+s),a=F[i],b=F[j];let expected=0n;
     for(const r of new Set(a.S.concat(b.S))){pay(F.length);if(F.every((f,h)=>h===i||h===j||!f.S.includes(r)))expected|=1n<<BigInt(r);}
     ck((R&~expected)===0n,"exclusive pair requirement");
     const z=filter(a.a,b.a,R);ck(z!==a.a,"nontrivial support cut");a.a=z;
     if(z===Z){ck(t===q.T.order.length&&ci===cuts.length&&isZero,"final support refusal");return true;}
    }return false;
   }
   for(let t=0;t<q.T.order.length;t++){
    ck(!applyCuts(t),"premature support refusal");
    const r=q.T.order[t];ck(alive.has(r),"original elimination");alive.delete(r);const v=pos.get(r);
    pay(1+F.length);const a=F.filter(f=>f.S.includes(v));F=F.filter(f=>!f.S.includes(v));const scope=[...new Set(a.flatMap(f=>f.S))].filter(s=>s!==v).sort((a,b)=>a-b);
    let L=O,H=Z;for(const f of a){const [l,h]=split(f.a,v);H=plus(join(H,l),join(L,h));L=join(L,l);}T.steps++;
    if(H===Z){ck(t===q.T.order.length-1&&ci===cuts.length&&isZero,"early zero count");return verified();}
    if(scope.length)F.push({S:scope,a:H});else scalar=join(scalar,H);
   }
   if(applyCuts(q.T.order.length))return verified();
   if(p.meet){
    ck(decision&&ci===cuts.length&&Array.isArray(p.meet.entries),"terminal demand scope");
    const rows=[...alive].map(r=>pos.get(r)).sort((a,b)=>a-b),M=new Map(),seen=new Map(),env=p.meet.envelope?envelope(N,Z,O,pay):null,U=Array(rows.length+1).fill(0n);for(let t=rows.length-1;t>=0;t--)U[t]=U[t+1]|(1n<<BigInt(rows[t]));
    for(const a of p.meet.entries){pay();ck(Array.isArray(a)&&a.length===2&&typeof a[0]==="string"&&Number.isInteger(a[1])&&a[1]>=-2&&!M.has(a[0]),"meet entry");M.set(a[0],a[1]);}
    // Separate verifier follows the proof: a positive entry needs one
    // original payer; a negative entry needs every possible payer.
    function check(t,roots){
     pay(1+roots.length);if(roots.includes(Z))return false;
     const A=roots.filter(a=>a!==O).sort((a,b)=>a-b),k=t+":"+A.join(",");
     if(seen.has(k))return seen.get(k);
     const z=M.get(k);ck(Number.isInteger(z),"missing demand state");
     if(t===rows.length){ck(A.length===0&&z===0,"terminal demand");seen.set(k,true);return true;}
     if(z===-2){ck(env&&env.refuse(A,U[t],null),"backward envelope refusal");seen.set(k,false);T.checkedEnvelope=(T.checkedEnvelope??0)+1;return false;}
     const v=rows[t],L=[],H=[];
     for(const a of A){pay();ck(N[a].v>=v,"residual original axis");const [l,h]=at(a,v);L.push(l);H.push(h);}
     const zero=L.flatMap((a,i)=>a===Z?[i]:[]),allowed=i=>i>=0&&i<A.length&&H[i]!==Z&&(zero.length===0||zero.length===1&&zero[0]===i);
     function branch(i){const B=L.slice();B[i]=H[i];return check(t+1,B);}
     if(z>=0){ck(allowed(z)&&branch(z),"positive original payer");}
     else{const used=new Set();for(let i=0;i<A.length;i++){pay();if(!allowed(i)||used.has(A[i]))continue;used.add(A[i]);ck(!branch(i),"unpaid backward branch");}}
     seen.set(k,z>=0);T.checkedMeet=(T.checkedMeet??0)+1;return z>=0;
    }
    ck(check(0,F.map(f=>f.a))===q.exists,"terminal decision");return verified();
   }
   ck(ci===cuts.length&&alive.size===0&&F.length===0&&N[scalar].v===Infinity&&(decision?Boolean(N[scalar].c)===q.exists:N[scalar].c.toString()===q.count),"completed symbolic count");
   return verified();
  }catch(e){if(e===stop)return {status:"UNKNOWN",...T};throw e;}
 }
 function verifyReturn(C,n,cert,opt={}){
  ck(cert.query.status==="COUNT"&&cert.query.count==="0"||cert.query.status==="DECISION"&&cert.query.exists===false,"zero support premise");
  const v=cert.query.proof||cert.query.status==="DECISION"?replaySymbolic(C,n,cert.bank,cert.pins,cert.query,opt):E.replay(C,n,cert.bank,cert.pins,cert.query,opt);
  if(v.status!=="VERIFIED")return v;
  const g=W.chart(C,n,cert.bank,cert.pins,()=>{}),B=new Set(cert.pins.concat(g.V));
  return {status:"VERIFIED",E:range(C.length).filter(j=>!B.has(j)),replay:v};
 }
 function acquire(C,n,B=range(C.length),P=[],opt={}){
  const cap=opt.work??2000000;let work=0,queries=0;P=P.slice();
  function query(){const q=count(C,n,B,P,{...opt,proof:opt.decision||opt.proof,rowOrder:undefined,work:cap-work});work+=q.T.work;queries++;return q;}
  let q=query();if(q.status==="UNKNOWN")return {status:"UNKNOWN",work,queries};
  if(q.status==="DECISION"?q.exists===false:q.count==="0"){const v=q.proof||q.status==="DECISION"?replaySymbolic(C,n,B,P,q,{work:opt.replayWork??2000000}):E.replay(C,n,B,P,q,{work:opt.replayWork??2000000});if(v.status!=="VERIFIED")return {status:"UNKNOWN",work,queries,reason:"replay cap"};return {status:"REFUSED",cert:{bank:B,pins:P,query:q},work,queries,replay:v};}
  while(P.length<n/3){const paid=new Set(P.flatMap(j=>C[j])),r=range(n).find(r=>!paid.has(r));let found=false;
   for(const j of B.filter(j=>C[j].includes(r)&&C[j].every(s=>!paid.has(s)))){P.push(j);q=query();if(q.status==="UNKNOWN")return {status:"UNKNOWN",work,queries};if(q.status==="DECISION"?q.exists:q.count!=="0"){found=true;break;}P.pop();}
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

function decisionControls(S,E){
 let seed=369981,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};const ck=(x,m)=>{if(!x)throw Error(m)},T={sources:0,queries:0,positive:0,negative:0,subsets:0,proofs:0,cuts:0,filterCalls:0,acquired:0,refused:0,tamper:0,caps:0};let strict=null;
 for(let t=0;t<180;t++){
 const n=3*(1+rnd(4)),C=Array.from({length:5+rnd(8)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);const B=C.map((_,j)=>j),Ws=[];for(let b=0;b<2**C.length;b++){T.subsets++;const w=B.filter(j=>b>>j&1);if(w.length===n/3&&new Set(w.flatMap(j=>C[j])).size===n)Ws.push(w);}
 for(let i=0;i<3;i++){const bank=B.filter(()=>rnd(5)!==0),pins=i&&bank.length?[bank[rnd(bank.length)]]:[],yes=Ws.some(w=>pins.every(j=>w.includes(j))&&w.every(j=>bank.includes(j)));
 for(const semijoin of [false,true]){const q=S.count(C,n,bank,pins,{decision:true,semijoin,optionalPairs:true,semijoinEvery:1,pairLimit:4,proof:true,work:10000000});ck(q.status==="DECISION"&&q.exists===yes,"decision oracle");const v=S.replaySymbolic(C,n,bank,pins,q,{work:10000000});ck(v.status==="VERIFIED","symbolic replay");T.queries++;T.positive+=yes;T.negative+=!yes;T.proofs+=!!q.proof;T.cuts+=q.T.semijoinCuts??0;T.filterCalls+=q.T.semijoinCalls??0;
 if(q.proof?.cuts.length&&!T.tamper){const bad=JSON.parse(JSON.stringify(q));bad.proof.cuts[0].R=(1n<<BigInt(n+1)).toString(16);let rejected=false;try{S.replaySymbolic(C,n,bank,pins,bad)}catch(e){rejected=true;}ck(rejected,"invalid exclusive requirement");T.tamper++;strict={C,n,bank,pins,exists:q.exists,cuts:q.proof.cuts.length};}
 }}
 const q=S.acquire(C,n,B,[],{decision:true,semijoin:true,optionalPairs:true,semijoinEvery:1,work:10000000});ck(q.status===(Ws.length?"WITNESS":"REFUSED"),"acquisition");if(q.status==="WITNESS")T.acquired++;else{T.refused++;ck(S.verifyReturn(C,n,q.cert).status==="VERIFIED","return");}
 ck(S.count(C,n,B,[],{decision:true,work:0}).status==="UNKNOWN","cap");T.caps++;T.sources++;
 }return {T,strict};
}
module.exports.decisionControls=decisionControls;

function meetControls(S){
 let seed=369991,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};const ck=(x,m)=>{if(!x)throw Error(m)},T={sources:0,subsets:0,queries:0,positive:0,negative:0,meetProofs:0,states:0,checks:0,tamper:0,caps:0};
 for(let t=0;t<160;t++){
 const n=3*(1+rnd(4)),C=Array.from({length:5+rnd(8)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);const B=C.map((_,j)=>j),Ws=[];for(let b=0;b<2**C.length;b++){T.subsets++;const w=B.filter(j=>b>>j&1);if(w.length===n/3&&new Set(w.flatMap(j=>C[j])).size===n)Ws.push(w);}
 for(let i=0;i<3;i++){const bank=B.filter(()=>rnd(5)!==0),pins=i&&bank.length?[bank[rnd(bank.length)]]:[],yes=Ws.some(w=>pins.every(j=>w.includes(j))&&w.every(j=>bank.includes(j)));
 for(const meetAfter of [0,3,6]){const q=S.count(C,n,bank,pins,{decision:true,meetAfter,proof:true,work:10000000});ck(q.status==="DECISION"&&q.exists===yes,"terminal meet oracle");const v=S.replaySymbolic(C,n,bank,pins,q,{work:10000000});ck(v.status==="VERIFIED","terminal meet replay");T.queries++;T.positive+=yes;T.negative+=!yes;T.meetProofs+=!!q.proof?.meet;T.states+=q.T.meetStates??0;T.checks+=v.checkedMeet??0;
 if(q.proof?.meet&&T.tamper===0&&q.proof.meet.entries.length){const bad=JSON.parse(JSON.stringify(q));bad.proof.meet.entries=[];let reject=false;try{S.replaySymbolic(C,n,bank,pins,bad)}catch(e){reject=true;}ck(reject,"missing demand state");T.tamper++;}
 }}
 ck(S.count(C,n,B,[],{decision:true,meetAfter:0,work:0}).status==="UNKNOWN","cap");T.caps++;T.sources++;
 }return T;
}
module.exports.meetControls=meetControls;

function envelopeControls(S){
 let seed=369992,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};const ck=(x,m)=>{if(!x)throw Error(m)},T={sources:0,subsets:0,queries:0,positive:0,negative:0,proofs:0,missing:0,mandatory:0,local:0,fitCalls:0,checked:0,tamper:0};
 for(let t=0;t<180;t++){const n=3*(1+rnd(4)),C=Array.from({length:5+rnd(8)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);const B=C.map((_,j)=>j),Ws=[];for(let b=0;b<2**C.length;b++){T.subsets++;const w=B.filter(j=>b>>j&1);if(w.length===n/3&&new Set(w.flatMap(j=>C[j])).size===n)Ws.push(w);}
 for(let i=0;i<3;i++){const bank=B.filter(()=>rnd(5)!==0),pins=i&&bank.length?[bank[rnd(bank.length)]]:[],yes=Ws.some(w=>pins.every(j=>w.includes(j))&&w.every(j=>bank.includes(j)));
 for(const meetAfter of [0,4]){const q=S.count(C,n,bank,pins,{decision:true,meetAfter,meetEnvelope:true,proof:true,work:10000000});ck(q.status==="DECISION"&&q.exists===yes,"envelope oracle");const v=S.replaySymbolic(C,n,bank,pins,q,{work:10000000});ck(v.status==="VERIFIED","envelope replay");T.queries++;T.positive+=yes;T.negative+=!yes;T.proofs+=!!q.proof?.meet;T.missing+=q.T.meetMissingRefusals??0;T.mandatory+=q.T.meetMandatoryRefusals??0;T.local+=q.T.meetLocalRefusals??0;T.fitCalls+=q.T.meetFitCalls??0;T.checked+=v.checkedEnvelope??0;
 if(q.proof?.meet&&yes&&!T.tamper){let z=JSON.parse(JSON.stringify(q));z.exists=false;z.proof.meet.entries[z.proof.meet.entries.length-1][1]=-2;let reject=false;try{S.replaySymbolic(C,n,bank,pins,z)}catch(e){reject=true;}ck(reject,"fabricated backward refusal");T.tamper++;}
 }}T.sources++;
 }return T;
}
module.exports.envelopeControls=envelopeControls;

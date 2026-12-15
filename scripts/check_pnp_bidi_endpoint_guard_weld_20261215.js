"use strict";
// Full-depth forward guard -> unrestricted original endpoint constraint.
// Classical nogood learning; no polynomial acquisition claim.
function engine(){
 const bit=j=>1n<<BigInt(j),ids=function*(b){while(b){const k=b&-b;yield k.toString(2).length-1;b^=k;}},mask=a=>a.reduce((v,j)=>v|bit(j),0n),pop=b=>{let n=0;while(b){b&=b-1n;n++;}return n;},sub=(a,b)=>(a&~b)===0n,ck=(v,m)=>{if(!v)throw Error(m)},hex=s=>BigInt("0x"+s);
 function prepare(C,n,X,inventory,F){
  // Import only fully validated original-source guards. Depth-specific guards
  // cannot constrain the unrestricted backward endpoint.
  F.replay(C,n,X,{status:"UNKNOWN",result:{kind:"unknown"},proofs:inventory,T:{depth:n/3}});
  const I=new Set(X),M=C.map(mask),owner=Array(n).fill(-1),post=Array(n).fill(0n),ext=[];
  for(const j of X)for(const r of C[j])owner[r]=j;
  for(let j=0;j<C.length;j++){for(const r of C[j])post[r]|=bit(j);if(!I.has(j))ext.push(j);}
  const E=mask(ext),release=C.map(c=>mask(c.map(r=>owner[r]).filter(j=>j>=0)));
  const conflict=C.map(c=>c.reduce((v,r)=>v|post[r],0n)),G=[],keys=new Set();
  const stats={imported:inventory.length,fullDepth:0,impossible:0,duplicates:0,subsumedSupports:0,supports:0,incidences:0};
  for(let k=0;k<inventory.length;k++){
   const g=inventory[k];if(g.limit<n/3)continue;stats.fullDepth++;
   const neg=hex(g.neg),base=(g.kind==="endpoint"||g.kind==="welded")?C.map((_,j)=>j):ext,eligible=mask(base)&~mask(base.filter(j=>M[j]&neg));
   let supports=[...ids(hex(g.pos))].map(r=>post[r]&eligible);
   for(const j of ids(hex(g.rel)))supports.push(C[j].reduce((v,r)=>v|post[r],0n)&eligible);
   if(supports.some(x=>!x)){stats.impossible++;continue;}
   const before=supports.length;
   supports=[...new Set(supports)].sort((a,b)=>pop(a)-pop(b)||(a<b?-1:a>b?1:0));
   const minimal=[];for(const b of supports)if(!minimal.some(a=>sub(a,b)))minimal.push(b);
   supports=minimal;stats.subsumedSupports+=before-supports.length;
   const key=supports.map(x=>x.toString(16)).join(":");if(keys.has(key)){stats.duplicates++;continue;}keys.add(key);
   const union=supports.reduce((a,b)=>a|b,0n);G.push({k,supports,union,rows:supports.map(S=>[...ids([...ids(S)].reduce((v,j)=>v|M[j],0n))])});
   stats.supports+=supports.length;stats.incidences+=pop(union);
  }
  const index=Array.from({length:C.length},()=>[]);
  for(let k=0;k<G.length;k++)for(const j of ids(G[k].union))index[j].push(k);
  return {C,n,X,M,post,conflict,G,index,stats,release};
 }
 function solve(C,n,X,inventory,F,opts={}){
  const s=prepare(C,n,X,inventory,F),cap=opts.nodes??10000,T={nodes:0,rowScans:0,guardChecks:0,supportChecks:0,guardDeleted:0,guardRefusals:0,empty:0,branches:0,maxDepth:0,unit:0,escapeScans:0,escapeSupportChecks:0,escapeRowChecks:0,escapeDeleted:0,escapeRefusals:0,escapePasses:0,escapeSplits:0,escapeSplitBranches:0,quotientHits:0,quotientExact:0,quotientDominance:0,quotientChecks:0,quotientStores:0,quotientDropped:0,componentScans:0,componentIncidences:0,componentSplits:0,componentResidueRefusals:0,componentNodes:0,componentMemoHits:0,componentProofs:0,separatorChecks:0,separatorCuts:0,separatorProfiles:0,separatorJoins:0,separatorWitnesses:0,separatorRefusals:0,separatorUnknown:0,separatorSupportChecks:0,separatorUnsupported:0,separatorDeferred:0,separatorAcquired:0,separatorResidueProfiles:0};
  const seed=opts.seed??369,hash=j=>Math.imul((j+1)^seed,0x9e3779b1)>>>0;
  // The backward requirements are all original rows exactly once. A forward
  // guard becomes a forbidden simultaneous support of its requirements.
  // Recompute only guards whose satisfaction changes after a new payment.
  function pull(P,A,which){
   let bad=0n;const cert=[];
   for(const k of which){
    const g=s.G[k];T.guardChecks++;
    let missing=0,intersection=A;
    for(const S of g.supports){T.supportChecks++;if(!(S&P)){missing++;intersection&=S;if(!intersection)break;}}
    if(!missing)return {refuse:g.k};
    if(intersection){const removed=intersection&~bad;if(removed){bad|=removed;cert.push({guard:g.k,removed:[...ids(removed)]});}}
   }
   return {bad,cert};
  }
  // Backward exact-one row requirements can force a forward support
  // without selecting its payer yet. A guard must have an unhit support.
  // If every other support is unavoidable, forbid all payers of the last
  // support (or more generally their intersection). No search oracle here.
  const active=s.G.map((_,k)=>k).sort((a,b)=>s.G[a].supports.length-s.G[b].supports.length||a-b).slice(0,opts.escapeLimit??256);
  function escape(U,A,P){
   const cuts=[];let changed=true,best=null;
   while(changed){
    changed=false;best=null;T.escapePasses++;
    for(const k of active){
     const g=s.G[k];T.escapeScans++;let optional=0,meet=A,inert=false,alternatives=[];
     for(let i=0;i<g.supports.length;i++){
      const S=g.supports[i];T.escapeSupportChecks++;
      if(S&P)continue;
      if(!(S&A)){inert=true;break;}
      let mandatory=false;
      for(const r of g.rows[i])if(U&bit(r)){
       T.escapeRowChecks++;const d=s.post[r]&A;
       if(d&&sub(d,S)){mandatory=true;break;}
      }
      if(!mandatory){optional++;meet&=S;alternatives.push(S&A);if(!meet&&!opts.escapeSplit){inert=true;break;}}
     }
     if(inert)continue;
     if(!optional){T.escapeRefusals++;return {A,cuts,refuse:g.k};}
     if(opts.escapeSplit&&optional>1&&!meet){
      // Every completion must avoid one of these optional support sets.
      // Duplicate residual domains and supersets of an escape are redundant
      // only in the direction: avoid larger => avoid smaller.
      const domains=[...new Set(alternatives)].sort((a,b)=>pop(a)-pop(b)||(a<b?-1:1));
      const minimal=[];for(const d of domains)if(!minimal.some(a=>sub(a,d)))minimal.push(d);
      if(minimal.length>1){
       const minSize=Math.min(...minimal.map(pop)),candidate={guard:g.k,domains:minimal,minSize};
       if(!best||candidate.domains.length<best.domains.length||(candidate.domains.length===best.domains.length&&minSize>best.minSize))best=candidate;
      }
     }
     if(meet){
      const removed=[...ids(meet)];cuts.push({kind:"escape",guard:g.k,removed});A&=~meet;T.escapeDeleted+=removed.length;changed=true;
     }
    }
   }
   return {A,cuts,best};
  }
  // Source-global exact quotient: a refusal on (U,B) refutes (U,A)
  // whenever A is a subset of B. Original proof references are only to
  // earlier completed visits, and never depend on a capped subtree.
  const quotient=new Map(),qcap=opts.quotientLimit??100000;
  function go(U,A,P,W,which){
   if(T.nodes>=cap)return {kind:"unknown"};
   T.nodes++;T.maxDepth=Math.max(T.maxDepth,W.length);
   let bucket=quotient.get(U);
   if(opts.quotient&&bucket){
    const hit=bucket.exact.get(A);
    if(hit!==undefined){T.quotientHits++;T.quotientExact++;return {kind:"quotient",ref:hit};}
    if(opts.dominance!==false)for(let i=bucket.entries.length-1;i>=0&&i>=bucket.entries.length-(opts.quotientScan??32);i--){
     const b=bucket.entries[i];T.quotientChecks++;
     if(sub(A,b.A)){T.quotientHits++;T.quotientDominance++;return {kind:"quotient",ref:b.id};}
    }
   }
   const p=inner(U,A,P,W,which);
   if(opts.quotient&&status(p)==="REFUSED"){
    if(T.quotientStores<qcap){
     if(!bucket){bucket=quotient.get(U);if(!bucket){bucket={exact:new Map(),entries:[]};quotient.set(U,bucket);}}
     const id=T.quotientStores++;p.quotientId=id;bucket.exact.set(A,id);bucket.entries.push({A,id});
    }else T.quotientDropped++;
   }
   return p;
  }
  // Original residual row/column components. A derived guard has already
  // cut the bank before this point; dropping remaining entailed guards
  // in independent components cannot remove an original realization.
  function components(U,A){
   const parts=[];let unseen=U;
   while(unseen){
    const root=unseen&-unseen;let rows=root,front=root,bank=0n;unseen&=~root;
    while(front){
     const k=front&-front;front^=k;const r=[...ids(k)][0];T.componentScans++;
     const next=s.post[r]&A&~bank;bank|=next;
     for(const j of ids(next)){T.componentIncidences++;const add=s.M[j]&unseen;rows|=add;front|=add;unseen&=~add;}
    }
    parts.push({U:rows,A:bank});
   }
   return parts;
  }
  // Local original-incidence proof DAG, scoped to a component. A product
  // is a witness iff every independent factor has a witness. One certified
  // failed factor refutes the product, even when another factor is open.
  const localMemo=new Map(),localProofs=[];
  function local(U,A){
   if(T.nodes>=cap||T.componentNodes>=(opts.componentCap??cap))return {kind:"unknown"};
   T.nodes++;T.componentNodes++;
   const key=U.toString(16)+":"+A.toString(16),hit=localMemo.get(key);
   if(hit!==undefined){T.componentMemoHits++;return {kind:"local-ref",id:hit};}
   if(!U)return {kind:"local-witness",K:[]};
   const parts=components(U,A);
   let p=null;
   const bad=parts.find(x=>pop(x.U)%3!==0);
   if(bad){T.componentResidueRefusals++;p={kind:"local-residue",rows:[...ids(bad.U)]};}
   else if(parts.length>1){
    T.componentSplits++;const children=[];let K=[],unknown=false,refused=false;
    for(const b of parts.slice().sort((a,b)=>pop(a.U)-pop(b.U))){
     const q=local(b.U,b.A);children.push({rows:[...ids(b.U)],proof:q});const z=localStatus(q);
     if(z==="REFUSED"){refused=true;break;}
     if(z==="UNKNOWN")unknown=true;else K.push(...localWitness(q));
    }
    p={kind:"local-product",children,status:refused?"REFUSED":unknown?"UNKNOWN":"WITNESS"};
    if(!refused&&!unknown)p.K=K;
   }else{
    let r=-1,choices=0n,best=Infinity;
    for(const a of ids(U)){T.rowScans++;const b=s.post[a]&A,k=pop(b);if(k<best){r=a;choices=b;best=k;}if(!k)break;}
    if(!choices)p={kind:"local-empty",row:r};
    else{
     const children=[];let K=null,unknown=false;
     for(const j of [...ids(choices)].sort((a,b)=>hash(a)-hash(b))){
      const q=local(U&~s.M[j],A&~s.conflict[j]);children.push({j,proof:q});
      const z=localStatus(q);if(z==="UNKNOWN"){unknown=true;break;}if(z==="WITNESS"){K=[j,...localWitness(q)];break;}
     }
     p={kind:"local-branch",row:r,children,status:K?"WITNESS":unknown?"UNKNOWN":"REFUSED"};if(K)p.K=K;
    }
   }
   // Cache only certified refusals, which do not carry a prefix tiling.
   if(localStatus(p)==="REFUSED"&&localProofs.length<qcap){const id=localProofs.length;localProofs.push({U,A});localMemo.set(key,id);p.localId=id;T.componentProofs++;}
   return p;
  }
  function localStatus(p){return p.kind==="unknown"?"UNKNOWN":p.kind==="local-witness"?"WITNESS":p.status||"REFUSED";}
  function localWitness(p){return p.K;}

  // Exact bounded seam profile: original column groups, interior payment
  // and a Boolean set of seam rows paid by each group. No guessed tiling.
  function chooseSeparator(U,A){
   if(pop(U)>(opts.separatorMaxRows??42)||pop(U)<6)return null;
   const rows=[...ids(U)].sort((a,b)=>pop(s.post[b]&A)-pop(s.post[a]&A)||a-b).slice(0,opts.separatorCandidates??8);
   let best=null,tries=0,limit=opts.separatorTries??12;
   function test(S){
    if(tries>=limit)return;tries++;T.separatorChecks++;
    const p=components(U&~S,A);if(p.length<2)return;
    const largest=Math.max(...p.map(b=>pop(b.U)));
    if(!best||largest<best.largest||(largest===best.largest&&pop(S)<pop(best.S)))best={S,p,largest};
   }
   for(const r of rows)test(bit(r));
   if(!best&&(opts.separatorWidth??1)>=2)for(let i=0;i<rows.length;i++)for(let j=i+1;j<rows.length;j++)test(bit(rows[i])|bit(rows[j]));
   return best;
  }
  function separatorSolve(U,A,sep){
   T.separatorCuts++;const seam=sep.S,groups=sep.p.map(b=>({U:b.U,A:b.A}));
   const used=groups.reduce((v,b)=>v|b.A,0n),seamOnly=A&~used;
   if(seamOnly)groups.push({U:0n,A:seamOnly});
   const seams=[...ids(seam)],profiles=[];
   for(const b of groups){
    const ps=[];
    for(let i=0;i<2**seams.length;i++){
     let B=0n;for(let t=0;t<seams.length;t++)if(i>>t&1)B|=bit(seams[t]);
     const residue=pop(b.U|B)%3!==0;
     if(residue)T.separatorResidueProfiles++;
     T.separatorProfiles++;ps.push({B:B.toString(16),proof:{kind:residue?"local-total-residue":"unknown"}});
    }
    profiles.push({rows:[...ids(b.U)],profiles:ps});
   }
   // Two directions on the SAME seam mask. Prefix acquires disjoint
   // payments, suffix supplies the missing exact endpoint payment.
   function messages(allow){
    const F=[new Map([[0n,[]]])],B=Array.from({length:profiles.length+1},()=>new Set());
    B[profiles.length].add(0n);
    for(let k=0;k<profiles.length;k++){
     const N=new Map();
     for(const [a,trace] of F[k])for(let i=0;i<profiles[k].profiles.length;i++){
      const p=profiles[k].profiles[i],b=hex(p.B);T.separatorJoins++;
      if((a&b)||!allow(localStatus(p.proof)))continue;
      const h=a|b;if(!N.has(h))N.set(h,trace.concat(i));
     }
     F.push(N);
    }
    for(let k=profiles.length-1;k>=0;k--)for(const a of B[k+1])for(const p of profiles[k].profiles){
     const b=hex(p.B);T.separatorJoins++;
     if(!(a&b)&&allow(localStatus(p.proof)))B[k].add(a|b);
    }
    const support=profiles.map((g,k)=>g.profiles.flatMap((p,i)=>{
     if(!allow(localStatus(p.proof)))return [];
     const b=hex(p.B);
     for(const a of F[k].keys()){T.separatorSupportChecks++;if(!(a&b)&&B[k+1].has(seam^(a|b)))return [i];}
     return [];
    }));
    return {trace:F.at(-1).get(seam),support};
   }
   // Group order preserves the local proof DAG's postorder. An unsupported
   // profile can never gain possible support as unknowns become resolved.
   // Keep it UNKNOWN, never promote absence of acquisition to refusal.
   let possible=messages(z=>z!=="REFUSED"),known=messages(z=>z==="WITNESS");
   for(let k=0;k<profiles.length&&possible.trace&&!known.trace;k++)for(let i=0;i<profiles[k].profiles.length&&possible.trace&&!known.trace;i++){
    const p=profiles[k].profiles[i];
    if(p.proof.kind!=="unknown"||!possible.support[k].includes(i))continue;
    const b=groups[k],B=hex(p.B);let V=0n;for(const j of ids(b.A))if(sub(s.M[j],b.U|B))V|=bit(j);
    p.proof=local(b.U|B,V);T.separatorAcquired++;
    possible=messages(z=>z!=="REFUSED");known=messages(z=>z==="WITNESS");
   }
   for(let k=0;k<profiles.length;k++)for(let i=0;i<profiles[k].profiles.length;i++)if(profiles[k].profiles[i].proof.kind==="unknown"){
    T.separatorDeferred++;if(!possible.support[k].includes(i))T.separatorUnsupported++;
   }
   const witness=known.trace,z=witness?"WITNESS":possible.trace?"UNKNOWN":"REFUSED";
   const out={kind:"separator",seam:seams,groups:profiles,status:z,possibleSupport:possible.support,definiteSupport:known.support};
   if(witness){out.join=witness;out.K=witness.flatMap((i,j)=>localWitness(profiles[j].profiles[i].proof));T.separatorWitnesses++;}
   else if(possible.trace)T.separatorUnknown++;else T.separatorRefusals++;
   return out;
  }
  function inner(U,A,P,W,which){
   if(!U){ck(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n,"original endpoint");return {kind:"witness",W};}
   const q=pull(P,A,opts.escapeOnly?[]:which);
   if(q.refuse!==undefined){T.guardRefusals++;return {kind:"guard",guard:q.refuse};}
   A&=~q.bad;T.guardDeleted+=pop(q.bad);
   let split=null;if(opts.escape){const a=escape(U,A,P);A=a.A;q.cert.push(...a.cuts);split=a.best;if(a.refuse!==undefined)return {kind:"escape-guard",guard:a.refuse,cuts:q.cert};}
   let row=-1,choices=0n,kmin=Infinity;
   for(const r of ids(U)){T.rowScans++;const b=s.post[r]&A,k=pop(b);if(k<kmin){kmin=k;row=r;choices=b;}if(!k)break;}
   if(!choices){T.empty++;return {kind:"empty",row,cuts:q.cert};}
   if(opts.factor&&kmin>1&&pop(U)>=(opts.factorMin??6)){
    const parts=components(U,A),bad=parts.find(x=>pop(x.U)%3!==0);
    if(bad){T.componentResidueRefusals++;return {kind:"component",cuts:q.cert,proof:{kind:"local-residue",rows:[...ids(bad.U)]},status:"REFUSED"};}
    if(parts.length>1){
     const p=local(U,A),z=localStatus(p);
     const out={kind:"component",cuts:q.cert,proof:p,status:z};
     if(z==="WITNESS"){out.W=W.concat(localWitness(p));ck(out.W.length===n/3&&new Set(out.W.flatMap(j=>C[j])).size===n,"factor witness");}
     return out;
    }
   }
   if(opts.separator&&kmin>1){
    const sep=chooseSeparator(U,A);
    if(sep){
     const p=separatorSolve(U,A,sep),out={kind:"separator",cuts:q.cert,proof:p,status:p.status};
     if(p.status==="WITNESS"){out.W=W.concat(p.K);ck(out.W.length===n/3&&new Set(out.W.flatMap(j=>C[j])).size===n,"seam witness");}
     return out;
    }
   }
   if(opts.escapeSplit&&split&&split.domains.length<=kmin&&split.minSize>=2){
    T.escapeSplits++;const children=[];
    for(const d of split.domains){T.escapeSplitBranches++;const p=go(U,A&~d,P,W,s.G.map((_,k)=>k));children.push({removed:[...ids(d)],proof:p});if(status(p)!=="REFUSED")break;}
    return {kind:"escape-split",guard:split.guard,cuts:q.cert,domains:split.domains.map(d=>[...ids(d)]),children};
   }
   if(kmin===1)T.unit++;
   const order=[...ids(choices)].sort((a,b)=>{
    if(opts.preferIncumbent){const d=Number(!X.includes(a))-Number(!X.includes(b));if(d)return d;}
    return hash(a)-hash(b);
   });
   T.branches++;const children=[];
   for(const j of order){
    const p=go(U&~s.M[j],A&~s.conflict[j],P|bit(j),W.concat(j),s.index[j]);children.push({j,proof:p});
    if(status(p)!=="REFUSED")break;
   }
   return {kind:"branch",row,cuts:q.cert,children};
  }
  const pins=opts.pins||[];let U=bit(n)-1n,A=bit(C.length)-1n,P=0n;
  for(const j of pins){ck(Number.isInteger(j)&&j>=0&&j<C.length&&(A&bit(j)),"pins");U&=~s.M[j];A&=~s.conflict[j];P|=bit(j);}
  const proof=go(U,A,P,pins.slice(),s.G.map((_,k)=>k));
  return {status:status(proof),proof,T,compiled:s.stats,pins:pins.slice()};
 }
 function status(p){if(p.kind==="witness")return "WITNESS";if(p.kind==="unknown")return "UNKNOWN";if(p.kind==="component"||p.kind==="separator")return p.status;if(p.kind==="branch"||p.kind==="escape-split")return p.children.length?status(p.children.at(-1).proof):"UNKNOWN";return "REFUSED";}
 // Independent original set replay. No compiled support or acquisition code
 // is reused; witness requires full original row replay.
 function replay(C,n,X,inventory,F,out){
  F.replay(C,n,X,{status:"UNKNOWN",result:{kind:"unknown"},proofs:inventory,T:{depth:n/3}});
  const I=new Set(X),S=C.map(c=>new Set(c)),owner=Array(n).fill(-1);for(const j of X)for(const r of C[j])owner[r]=j;
  let checks=0,cuts=0;const verifiedQuotients=new Map(),verifiedLocal=new Map();let quotientReplays=0,componentReplays=0;
  function guard(k,W){
   ck(Number.isInteger(k)&&k>=0&&k<inventory.length,"guard id");const g=inventory[k];ck(g.limit>=n/3,"guard depth");
   const negative=new Set(ids(hex(g.neg))),paid=new Set(),released=new Set();
   for(const j of W)if(((g.kind==="endpoint"||g.kind==="welded")||!I.has(j))&&[...S[j]].every(r=>!negative.has(r)))for(const r of S[j]){paid.add(r);if(owner[r]>=0)released.add(owner[r]);}
   return [...ids(hex(g.pos))].every(r=>paid.has(r))&&[...ids(hex(g.rel))].every(j=>released.has(j));
  }
  function rawSupports(k){
   ck(Number.isInteger(k)&&k>=0&&k<inventory.length,"implied guard id");const g=inventory[k];ck(g.limit>=n/3,"implied depth");
   const neg=new Set(ids(hex(g.neg))),eligible=C.map((_,j)=>j).filter(j=>((g.kind==="endpoint"||g.kind==="welded")||!I.has(j))&&[...S[j]].every(r=>!neg.has(r)));
   const supports=[...ids(hex(g.pos))].map(r=>new Set(eligible.filter(j=>S[j].has(r))));
   for(const o of ids(hex(g.rel)))supports.push(new Set(eligible.filter(j=>[...S[j]].some(r=>S[o].has(r)))));
   return supports;
  }
  function unavoidable(s,W,U,A){if(W.some(j=>s.has(j)))return true;for(const r of U){const d=[...A].filter(j=>S[j].has(r));if(d.length&&d.every(j=>s.has(j)))return true;}return false;}
  function implied(k,W,U,A){return rawSupports(k).every(s=>unavoidable(s,W,U,A));}
  const setSub=(a,b)=>[...a].every(x=>b.has(x)),setEq=(a,b)=>a.size===b.size&&setSub(a,b);
  function partition(U,A){
   const left=new Set(U),parts=[];
   while(left.size){const r=left.values().next().value,rows=new Set([r]),bank=new Set(),queue=[r];left.delete(r);
    for(let i=0;i<queue.length;i++)for(const j of A)if(S[j].has(queue[i])&&!bank.has(j)){
     bank.add(j);for(const x of S[j]){ck(U.has(x),"component carrier");if(left.delete(x)){rows.add(x);queue.push(x);}}
    }parts.push({rows,bank});
   }return parts;
  }
  function checkLocal(U,A,p){
   componentReplays++;
   let z,K=[];
   if(p.kind==="unknown")z="UNKNOWN";
   else if(p.kind==="local-ref"){
    const g=verifiedLocal.get(p.id);ck(g&&setEq(U,g.U)&&setEq(A,g.A),"local quotient");z="REFUSED";
   }else if(p.kind==="local-witness"){ck(!U.size&&p.K.length===0,"local terminal");z="WITNESS";}
   else if(p.kind==="local-total-residue"){ck(U.size%3!==0,"local total residue");z="REFUSED";}
   else if(p.kind==="local-residue"){
    const rows=new Set(p.rows);ck(rows.size===p.rows.length&&rows.size%3!==0&&partition(U,A).some(b=>setEq(rows,b.rows)),"component residue");z="REFUSED";
   }else if(p.kind==="local-empty"){ck(U.has(p.row)&&![...A].some(j=>S[j].has(p.row)),"local empty");z="REFUSED";}
   else if(p.kind==="local-product"){
    const parts=partition(U,A);ck(parts.length>1&&p.children.length>0,"component product");
    let refused=false,unknown=false;
    for(const b of p.children){const rows=new Set(b.rows),i=parts.findIndex(a=>setEq(a.rows,rows));ck(i>=0&&!refused,"component coverage");const a=parts.splice(i,1)[0],q=checkLocal(a.rows,a.bank,b.proof);if(q.z==="REFUSED")refused=true;else if(q.z==="UNKNOWN")unknown=true;else K.push(...q.K);}
    if(!refused)ck(!parts.length,"incomplete product");z=refused?"REFUSED":unknown?"UNKNOWN":"WITNESS";ck(p.status===z,"product status");
   }else{
    ck(p.kind==="local-branch"&&U.has(p.row)&&p.children.length,"local branch");
    const choices=new Set([...A].filter(j=>S[j].has(p.row)));let last="REFUSED";
    for(const b of p.children){ck(last==="REFUSED"&&choices.delete(b.j),"local payer");const q=checkLocal(new Set([...U].filter(r=>!S[b.j].has(r))),new Set([...A].filter(j=>[...S[j]].every(r=>!S[b.j].has(r)))),b.proof);last=q.z;if(last==="WITNESS")K=[b.j,...q.K];}
    if(last==="REFUSED")ck(!choices.size,"local incomplete");z=last;ck(p.status===z,"local branch status");
   }
   if(z==="WITNESS"){ck(Array.isArray(p.K)&&p.K.length===K.length&&p.K.every((j,i)=>j===K[i])&&K.length*3===U.size&&setEq(new Set(K.flatMap(j=>C[j])),U)&&K.every(j=>A.has(j)),"local witness replay");}
   if(p.localId!==undefined){ck(z==="REFUSED"&&Number.isInteger(p.localId)&&p.localId===verifiedLocal.size,"local proof order");verifiedLocal.set(p.localId,{U:new Set(U),A:new Set(A)});}
   return {z,K};
  }

  function checkSeparator(U,A,p){
   ck(p.kind==="separator","separator kind");
   const seam=new Set(p.seam);ck(seam.size===p.seam.length&&seam.size>0&&seam.size<=2&&setSub(seam,U),"seam rows");
   const remaining=new Set([...U].filter(r=>!seam.has(r))),parts=[];
   while(remaining.size){
    const r=remaining.values().next().value,rows=new Set([r]),bank=new Set(),queue=[r];remaining.delete(r);
    for(let i=0;i<queue.length;i++)for(const j of A)if(S[j].has(queue[i])&&!bank.has(j)){
     bank.add(j);for(const x of S[j]){ck(U.has(x),"seam carrier");if(remaining.delete(x)){rows.add(x);queue.push(x);}}
    }
    parts.push({rows,bank});
   }
   ck(parts.length>=2,"separator split");const used=new Set(parts.flatMap(b=>[...b.bank]));ck(parts.reduce((v,b)=>v+b.bank.size,0)===used.size,"disjoint factor bank");
   const seamBank=new Set([...A].filter(j=>!used.has(j)));
   if(seamBank.size){ck([...seamBank].every(j=>setSub(S[j],seam)),"seam-only bank");parts.push({rows:new Set(),bank:seamBank});}
   ck(parts.length===p.groups.length,"factor groups");
   const allMasks=[];for(let i=0;i<2**seam.size;i++)allMasks.push(new Set([...seam].filter((_,j)=>i>>j&1)));
   const relations=[];
   for(const b of p.groups){
    const rows=new Set(b.rows),idx=parts.findIndex(a=>setEq(a.rows,rows));ck(idx>=0&&rows.size===b.rows.length,"factor row scope");const a=parts.splice(idx,1)[0];
    const outstanding=allMasks.slice(),rel=[];
    for(const e of b.profiles){
     const B=new Set(ids(hex(e.B))),i=outstanding.findIndex(v=>setEq(v,B));ck(i>=0,"complete seam profile");outstanding.splice(i,1);
     const R=new Set([...rows,...B]),V=new Set([...a.bank].filter(j=>setSub(S[j],R)));
     const q=checkLocal(R,V,e.proof);rel.push({B,z:q.z,K:q.K});
    }
    ck(!outstanding.length,"missing seam profile");relations.push(rel);
   }
   function feasible(allow){
    let states=[new Set()];
    for(const r of relations){
     const next=new Map();
     for(const a of states)for(const b of r)if(allow(b.z)&&[...b.B].every(x=>!a.has(x))){
      const q=new Set([...a,...b.B]),k=[...q].sort((x,y)=>x-y).join(",");next.set(k,q);
     }
     states=[...next.values()];
    }
    return states.some(a=>setEq(a,seam));
   }
   // Independent support replay: condition each candidate profile,
   // then re-evaluate the finite join. No use of prefix/suffix tables.
   const support=allow=>relations.map((r,k)=>r.flatMap((b,i)=>{
    if(!allow(b.z))return [];
    let states=[new Set()];
    for(let t=0;t<relations.length;t++){
     const next=new Map();for(const a of states)for(const q of t===k?[b]:relations[t])if(allow(q.z)&&[...q.B].every(x=>!a.has(x))){
      const v=new Set([...a,...q.B]);next.set([...v].sort((x,y)=>x-y).join(","),v);
     }states=[...next.values()];
    }return states.some(a=>setEq(a,seam))?[i]:[];
   }));
   const definite=feasible(z=>z==="WITNESS"),possible=definite||feasible(z=>z!=="REFUSED"),z=definite?"WITNESS":possible?"UNKNOWN":"REFUSED";ck(z===p.status,"seam join status");
   ck(JSON.stringify(p.possibleSupport)===JSON.stringify(support(z=>z!=="REFUSED"))&&JSON.stringify(p.definiteSupport)===JSON.stringify(support(z=>z==="WITNESS")),"seam bidi support");
   let K=[];
   if(z==="WITNESS"){
    ck(Array.isArray(p.join)&&p.join.length===relations.length,"seam trace");
    const paid=new Set();for(let i=0;i<relations.length;i++){
     const b=relations[i][p.join[i]];ck(b&&b.z==="WITNESS"&&[...b.B].every(r=>!paid.has(r)),"seam trace profile");
     for(const r of b.B)paid.add(r);K.push(...b.K);
    }
    ck(setEq(paid,seam)&&p.K.length===K.length&&p.K.every((j,i)=>j===K[i])&&K.length*3===U.size&&setEq(new Set(K.flatMap(j=>C[j])),U)&&K.every(j=>A.has(j)),"seam original witness");
   }
   return {z,K};
  }
  function visit(U,A,W,p){
   checks++;
   let z;
   if(p.kind==="quotient"){
    const g=verifiedQuotients.get(p.ref);ck(g&&setEq(U,g.U)&&setSub(A,g.A),"original quotient reference");quotientReplays++;z="REFUSED";
   }else z=visitInner(U,A,W,p);
   if(p.quotientId!==undefined){ck(z==="REFUSED"&&Number.isInteger(p.quotientId)&&p.quotientId===verifiedQuotients.size,"quotient proof order");verifiedQuotients.set(p.quotientId,{U:new Set(U),A:new Set(A)});}
   return z;
  }
  function visitInner(U,A,W,p){
   if(p.kind==="unknown")return "UNKNOWN";
   if(p.kind==="witness"){ck(U.size===0&&p.W.length===W.length&&p.W.every((j,i)=>j===W[i])&&W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n,"witness replay");return "WITNESS";}
   if(p.kind==="guard"){ck(guard(p.guard,W),"guard leaf");return "REFUSED";}
   ck(["component","separator","escape-guard","escape-split"].includes(p.kind)||(["empty","branch"].includes(p.kind)&&U.has(p.row)),"original row");
   const live=new Set(A);
   for(const e of p.cuts){ck(e.removed.length>0&&new Set(e.removed).size===e.removed.length,"empty cut");for(const j of e.removed){ck(live.has(j)&&(e.kind==="escape"?implied(e.guard,W.concat(j),U,live):guard(e.guard,W.concat(j))),"conditional endpoint cut");cuts++;}for(const j of e.removed)live.delete(j);}
   if(p.kind==="component"||p.kind==="separator"){const a=p.kind==="component"?checkLocal(U,live,p.proof):checkSeparator(U,live,p.proof);ck(a.z===p.status,"component status");if(a.z==="WITNESS"){const K=W.concat(a.K);ck(p.W.length===K.length&&p.W.every((j,i)=>j===K[i])&&K.length===n/3&&new Set(K.flatMap(j=>C[j])).size===n,"original product witness");}return a.z;}
   if(p.kind==="escape-guard"){ck(implied(p.guard,W,U,live),"escape guard");return "REFUSED";}
   if(p.kind==="escape-split"){
    const supports=rawSupports(p.guard),remaining=supports.filter(s=>!unavoidable(s,W,U,live)).map(s=>new Set([...s].filter(j=>live.has(j))));
    const domains=p.domains.map(a=>new Set(a)),sub=(a,b)=>[...a].every(j=>b.has(j)),same=(a,b)=>a.size===b.size&&sub(a,b);
    ck(domains.length>=2&&domains.every(d=>d.size&&remaining.some(s=>same(s,d)))&&remaining.every(s=>domains.some(d=>sub(d,s))),"escape split coverage");
    let z="REFUSED";ck(p.children.length&&p.children.length<=domains.length,"escape children");
    for(let i=0;i<p.children.length;i++){const a=p.children[i];ck(z==="REFUSED"&&same(new Set(a.removed),domains[i]),"escape child");z=visit(U,new Set([...live].filter(j=>!domains[i].has(j))),W,a.proof);}
    if(z==="REFUSED")ck(p.children.length===domains.length,"incomplete escape split");return z;
   }
   const choices=new Set([...live].filter(j=>S[j].has(p.row)));
   if(p.kind==="empty"){ck(!choices.size,"empty row");return "REFUSED";}
   ck(p.children.length,"no children");let z="REFUSED";
   for(const {j,proof} of p.children){ck(z==="REFUSED"&&choices.delete(j),"branch coverage");z=visit(new Set([...U].filter(r=>!S[j].has(r))),new Set([...live].filter(k=>[...S[k]].every(r=>!S[j].has(r)))),W.concat(j),proof);}
   if(z==="REFUSED")ck(!choices.size,"incomplete branch");return z;
  }
  let U=new Set(Array.from({length:n},(_,r)=>r)),A=new Set(C.map((_,j)=>j));const pins=out.pins||[];
  for(const j of pins){ck(A.has(j),"initial pin");U=new Set([...U].filter(r=>!S[j].has(r)));A=new Set([...A].filter(k=>[...S[k]].every(r=>!S[j].has(r))));}
  const got=visit(U,A,pins,out.proof);ck(got===out.status,"status");return {checks,cuts,quotientReplays,componentReplays};
 }
 return {prepare,solve,replay};
}
module.exports=engine();

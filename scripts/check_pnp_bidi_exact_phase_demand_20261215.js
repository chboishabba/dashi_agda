"use strict";
// Johl Brown / DASHI, agent-assisted. Exact original two-payer phase contraction; local Boolean projection and classical implication SCC. No general C1 assertion.
function engine(){
 const ck=(x,m)=>{if(!x)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i);
 function geometry(C,n,V){
  const post=Array.from({length:n},()=>[]);for(const j of V)for(const r of C[j])post[r].push(j);
  const edges=Array.from({length:C.length},()=>[]),pairRows=[];
  for(let r=0;r<n;r++)if(post[r].length===2){const [a,b]=post[r];edges[a].push(b);edges[b].push(a);pairRows.push(r);}
  const phase=Array(C.length).fill(-1),sign=Array(C.length).fill(0);let count=0,odd=false;
  for(const j of V)if(phase[j]<0){const q=[j];phase[j]=count;for(let i=0;i<q.length;i++)for(const k of edges[q[i]]){const a=q[i];if(phase[k]<0){phase[k]=count;sign[k]=sign[a]^1;q.push(k);}else if(sign[k]===sign[a])odd=true;}count++;}
  return {post,pairRows,phase,sign,count,odd};
 }
 // bit value b: a selected original column has b xor sign = 1.
 function form(g,r){const M=new Map();for(const j of g.post[r]){const p=g.phase[j],a=M.get(p)||[0,0];a[g.sign[j]^1]++;M.set(p,a);}return M;}
 function exact(C,n,pins,bank,opt={}){
 const cap=opt.work??1000000,nodeCap=opt.nodes??10000,proofCap=opt.proofLimit??150000,stop=Symbol();
 const T={work:0,phaseCount:0,pairRows:0,phaseColumns:0,rows:0,projections:0,arcs:0,checks:0,unsupported:0,exactNodes:0,exactUnits:0,exactBranches:0,exactLearned:0,exactReuse:0,exactResolutions:0,exactProofNodes:0,exactMaxDepth:0,normalUnits:0,normalRows:0,maxWidth:0,partialCandidates:0,partialExported:0,partialProofNodes:0,partialDemandWidth:0,externalDemands:0,externalTautologies:0,externalUnits:0,externalConflicts:0,externalProofs:0,partialDependentCandidates:0,partialDependentExported:0,partialExportCap:0};
 const pay=(a=1)=>{if(a>cap-T.work)throw stop;T.work+=a;},out=(status,e={})=>({status,T,...e});
 const bit=i=>1n<<BigInt(i),ids=function*(v){while(v){const h=v&-v;yield h.toString(2).length-1;v^=h;}};
 let partial=()=>[];
 try{
  pay(n+bank.length+3*pins.length);const P=new Set(pins.flatMap(j=>C[j])),V=[...new Set(pins.concat(bank.filter(j=>C[j].every(r=>!P.has(r)))))].sort((a,b)=>a-b);
  pay(6*V.length+n);const g=geometry(C,n,V);T.phaseCount=g.count;T.pairRows=g.pairRows.length;T.phaseColumns=V.length;
  if(g.odd)return out("REFUSED",{cert:{kind:"odd",V,rows:g.pairRows}});
  const words=1+Math.ceil(2*g.count/32),proof=[],cubes=[],dependent=[],known=new Map(),learned=[],constraints=[],occ=Array.from({length:g.count},()=>[]);
  const values=new Int8Array(g.count).fill(-1),trail=[],reasons=new Int32Array(g.count).fill(-1);let assigned=0n,solution=null;
  const add=(node,cube)=>{
   pay(words);const k=known.get(cube);if(k!==undefined)return k;
   if(proof.length>=proofCap)throw stop;const id=proof.length;proof.push(node);cubes.push(cube);dependent.push(node.kind==="demand"||(node.kind==="resolve"&&(dependent[node.a]||dependent[node.b])));known.set(cube,id);T.exactProofNodes++;return id;
  };
  const rowProof=(r,cube)=>add({kind:"row",r,cube:cube.toString(16)},cube);
  const premises=new Map((opt.demands||[]).map(a=>[a.ref,Array.isArray(a.columns)?{positive:a.columns,negative:[]}:{positive:a.positive,negative:a.negative}]));
  for(const a of premises.values())ck(Array.isArray(a.positive)&&Array.isArray(a.negative)&&new Set(a.positive).size===a.positive.length&&new Set(a.negative).size===a.negative.length&&[...a.positive,...a.negative].every(j=>Number.isInteger(j)&&j>=0&&j<C.length),"signed original premise");
  const premise=ref=>{const E=premises.get(ref);ck(E,"phase premise");return E;};
  const demandProof=(ref,cube)=>{T.externalProofs++;return add({kind:"demand",ref,cube:cube.toString(16)},cube);};
  const live=new Set(V);
  function resolve(a,b,p){
   pay(words);const x=bit(2*p),y=x<<1n,A=cubes[a],B=cubes[b];
   ck((!!(A&x)&&!!(B&y))|| (!!(A&y)&&!!(B&x)),"resolution pivot");
   ck((A&(x|y))!==(x|y)&&(B&(x|y))!==(x|y),"consistent premise");
   const Q=(A|B)&~(x|y);T.exactResolutions++;
   return add({kind:"resolve",a,b,p},Q);
  }
  function con(r,lits,kind){const i=constraints.length;constraints.push({r,lits,kind});for(const l of lits)occ[l>>1].push(i);}
  // Subtract the pointwise minimum. The remaining positive coefficient
  // is either forbidden (>1 or no remaining payment) or an exact-one literal.
  for(let r=0;r<n;r++){
   const f=form(g,r);pay(1+f.size);let base=0;const deltas=[];
   for(const [p,a] of f){base+=Math.min(...a);if(a[0]!==a[1])deltas.push({l:2*p+Number(a[1]>a[0]),d:Math.abs(a[0]-a[1])});}
   T.rows++;
   if(base>1){const root=rowProof(r,0n);return finish(root);}
   const one=[];for(const {l,d} of deltas){if(base===1||d>1){con(r,[l],"unit");T.normalUnits++;}else one.push(l);}
   if(base===0){if(!one.length){const root=rowProof(r,0n);return finish(root);}con(r,one,"one");T.normalRows++;T.maxWidth=Math.max(T.maxWidth,one.length);}
  }
  // A verified original positive demand restricts to an exact signed OR
  // on the live phase variables. Excluded original payers are preserved
  // when the proof is later lifted back to a global payment clause.
  for(const [ref,E] of premises){
   pay(1+E.positive.length+E.negative.length);const L=new Set();let tautology=E.negative.some(j=>!live.has(j));
   for(const [a,b] of [[E.positive,1],[E.negative,0]])for(const j of a)if(live.has(j)){const l=2*g.phase[j]+(g.sign[j]^b);if(L.has(l^1))tautology=true;L.add(l);}
   if(tautology){T.externalTautologies++;continue;}
   T.externalDemands++;if(!L.size){const root=demandProof(ref,0n);return finish(root);}
   con(ref,[...L],"any");
  }
  function set(l,reason,queue,queued){
   const p=l>>1,b=l&1;ck(values[p]<0,"assign");values[p]=b;reasons[p]=reason;assigned|=bit(l);trail.push(l);
   if(reason>=0)T.exactUnits++;
   for(const i of occ[p])if(!queued.has(i)){queued.add(i);queue.push(i);}
  }
  function undo(k){while(trail.length>k){const l=trail.pop(),p=l>>1;assigned&=~bit(l);values[p]=-1;reasons[p]=-1;}}
  const state=l=>values[l>>1]<0?-1:Number(values[l>>1]===(l&1));
  function propagate(initial){
   const queue=initial.slice(),queued=new Set(queue);let h=0;
   for(;;){
    while(h<queue.length){
     const i=queue[h++],c=constraints[i];queued.delete(i);pay(1+c.lits.length);
     if(c.kind==="unit"){
      const l=c.lits[0],s=state(l);if(s===1)return rowProof(c.r,bit(l));
      if(s===-1)set(l^1,rowProof(c.r,bit(l)),queue,queued);
      continue;
     }
     if(c.kind==="any"){
      let yes=false,unknown=[],falseMask=0n;
      for(const l of c.lits){const s=state(l);if(s===1){yes=true;break;}if(s===-1)unknown.push(l);else falseMask|=bit(l^1);}
      if(yes)continue;
      if(!unknown.length){T.externalConflicts++;return demandProof(c.r,falseMask);}
      if(unknown.length===1){const l=unknown[0];T.externalUnits++;set(l,demandProof(c.r,falseMask|bit(l^1)),queue,queued);}
      continue;
     }
     let yes=-1,unknown=[],falseMask=0n;
     for(const l of c.lits){const s=state(l);if(s===1){if(yes>=0)return rowProof(c.r,bit(yes)|bit(l));yes=l;}else if(s===-1)unknown.push(l);else falseMask|=bit(l^1);}
     if(yes>=0){for(const l of unknown)set(l^1,rowProof(c.r,bit(yes)|bit(l)),queue,queued);}
     else if(!unknown.length)return rowProof(c.r,falseMask);
     else if(unknown.length===1){const l=unknown[0];set(l,rowProof(c.r,falseMask|bit(l^1)),queue,queued);}
    }
    // Learned cubes are original row consequences; reuse a conflict or
    // force the sole missing literal's opposite. Scan cap is incomplete
    // optimization only; exact row constraints remain authoritative.
    let changed=false;
    for(let i=learned.length-1;i>=0&&i>=learned.length-(opt.learnScan??32);i--){
     const id=learned[i],cube=cubes[id];pay(words);
     let missing=-1,ok=true;
     for(const l of ids(cube&~assigned)){pay();if(state(l)===0||missing>=0){ok=false;break;}missing=l;}
     if(!ok)continue;
     if(missing<0){T.exactReuse++;return id;}
     set(missing^1,id,queue,queued);T.exactReuse++;changed=true;break;
    }
    if(!changed)return -1;
   }
  }
  function remember(id){if(!learned.includes(id)){learned.push(id);T.exactLearned++;}}
  function analyze(id){
   // Resolve forced assignments back to decisions. Each antecedent was
   // present before its consequent, so reverse trail order is sufficient.
   for(let i=trail.length-1;i>=0;i--){pay();const l=trail[i],p=l>>1,ref=reasons[p];if(ref>=0&&(cubes[id]&bit(l)))id=resolve(id,ref,p);}
   remember(id);
   return id;
  }
  function choose(){
   let best=null;
   for(const c of constraints){pay(1+c.lits.length);if(c.kind==="unit"||c.lits.some(l=>state(l)===1))continue;
    const a=c.lits.filter(l=>state(l)===-1);ck(a.length>=2,"propagated row");
    if(best===null||a.length<best.length)best=a;if(best.length===2)break;
   }
   if(best===null)return -1;
   // Prefer the payer which participates in more original normal rows;
   // deterministic optional order hash changes only acquisition.
   const hash=l=>Math.imul((l+1)^(opt.seed??369),0x9e3779b1)>>>0;
   best.sort((a,b)=>occ[b>>1].length-occ[a>>1].length||hash(a)-hash(b));return best[0];
  }
  function go(queue,depth){
   if(T.exactNodes>=nodeCap)throw stop;T.exactNodes++;T.exactMaxDepth=Math.max(T.exactMaxDepth,depth);
   const k=trail.length,conf=propagate(queue);
   if(conf>=0){const id=analyze(conf);undo(k);return id;}
   const l=choose();
   if(l<0){
    // Unassigned phases occur only in already-paid or invariant rows.
    const W=V.filter(j=>((values[g.phase[j]]<0?0:values[g.phase[j]])^g.sign[j])===1);
    pay(n+3*W.length);T.checks+=W.length;
    ck(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n&&pins.every(j=>W.includes(j)),"exact phase original witness");solution=W;undo(k);return -1;
   }
   T.exactBranches++;const p=l>>1,bound=trail.length;
   for(const b of [l,l^1]){
    const q=[],seen=new Set();set(b,-1,q,seen);const id=go(q,depth+1);undo(bound);
    if(id<0){undo(k);return -1;}
    if(!(cubes[id]&bit(b))){undo(k);return id;}
    if(b===l){var a=id;}else{const z=resolve(a,id,p);remember(z);undo(k);return z;}
   }throw Error("branch");
  }
  function packet(root,kind,account=()=>{}){
   const needed=new Set(),rows=new Set(g.pairRows),refs=new Set(),stack=[root];
   while(stack.length){account();const i=stack.pop();if(needed.has(i))continue;needed.add(i);const p=proof[i];if(p.kind==="row")rows.add(p.r);else if(p.kind==="demand")refs.add(p.ref);else stack.push(p.a,p.b);}
   account(needed.size);const ordered=[...needed].sort((a,b)=>a-b),map=new Map(ordered.map((i,j)=>[i,j]));
   const dag=ordered.map(i=>{const p=proof[i];return p.kind==="resolve"?{...p,a:map.get(p.a),b:map.get(p.b)}:p;});
   const cert={kind,V,rows:[...rows],proof:dag,root:map.get(root)};
   if(kind==="integral-cube"){
    // Full-cover avoidance of the outside proof-row bank preserves
    // every phase equation. Translate NOT(the forbidden phase cube)
    // into an OR of original payments, using any original representative.
    account(C.length+3*C.length);const E=new Set(C.flatMap((a,j)=>!live.has(j)&&a.some(r=>rows.has(r))?[j]:[]));cert.lifts=[];for(const ref of refs)for(const j of premise(ref).positive){account();if(!live.has(j))E.add(j);}
    for(const l of ids(cubes[root])){
     let best=null;
     for(const j of members[l>>1]){
      account();const b=(l&1)^g.sign[j];
      for(const r of b?C[j]:[-1]){
       account(b?1+2*fullPost[r].length:2);const add=b?fullPost[r].filter(k=>k!==j):[j];
       const score=add.filter(k=>!E.has(k)).length;
       if(best===null||score<best.score)best={j,r,add,score};
      }
     }
     ck(best,"phase lift");cert.lifts.push({l,j:best.j,row:best.r});for(const j of best.add)E.add(j);
    }
    cert.width=E.size;
   }
   return cert;
  }
  const members=Array.from({length:g.count},()=>[]),fullPost=Array.from({length:n},()=>[]);
  for(const j of V)members[g.phase[j]].push(j);
  for(let j=0;j<C.length;j++)for(const r of C[j])fullPost[r].push(j);
  // Separate, explicit export budget. The already completed derivations
  // remain valid after acquisition stops; never export unfinished root.
  partial=()=>{
   if(!opt.retainCubes)return [];
   const max=opt.cubeLimit??16,proofMax=opt.cubeProofLimit??2000,candidateMax=opt.cubeCandidates??64,wordMax=opt.cubeExportWork??200000;
   const choices=[],exportStop=Symbol();let work=0;
   const account=(a=1)=>{if(a>wordMax-work)throw exportStop;work+=a;};
   try{
    const recent=[],coupled=[];
    for(let i=learned.length-1;i>=0;i--){account();const id=learned[i];if(!cubes[id])continue;recent.push(id);if(dependent[id])coupled.push(id);}
    const candidates=[...new Set((opt.prioritizeDependent?coupled.slice(0,Math.ceil(candidateMax/2)):[]).concat(recent))].slice(0,candidateMax);
    for(const id of candidates){
     T.partialCandidates++;if(dependent[id])T.partialDependentCandidates++;
     const cert=packet(id,"integral-cube",account);if(cert.proof.length>proofMax)continue;choices.push({cert,dependent:dependent[id]});
    }
   }catch(e){if(e!==exportStop)throw e;T.partialExportCap++;}
   choices.sort((a,b)=>a.cert.width-b.cert.width||a.cert.proof.length-b.cert.proof.length);
   const out=[],seen=new Set();
   const preferred=opt.prioritizeDependent?choices.filter(a=>a.dependent).slice(0,Math.ceil(max/4)):[];
   for(const {cert,dependent} of [...preferred,...choices]){
    if(out.length>=max)break;
    // Independent replay cost remains separate from construction counter.
    const E=verifyIntegral(C,n,cert,premise),key=E.join(",");if(seen.has(key))continue;seen.add(key);
    out.push(cert);T.partialProofNodes+=cert.proof.length;T.partialDemandWidth+=cert.width;if(dependent)T.partialDependentExported++;
   }
   T.partialExported=out.length;T.partialExportWork=work;return out;
  };
  function finish(root){ck(cubes[root]===0n,"root phase conflict");return out("REFUSED",{cert:packet(root,"integral")});}
  const root=go(constraints.map((_,i)=>i),0);return root<0?out("WITNESS",{W:solution}):finish(root);
 }catch(e){if(e===stop)return out("UNKNOWN",{reason:"cap",partial:partial()});throw e;}
}
 function verifyIntegral(C,n,cert,resolveDemand=null){
 const V=new Set(cert.V),rows=new Set(cert.rows);
 ck(V.size===cert.V.length&&rows.size===cert.rows.length&&[...V].every(j=>Number.isInteger(j)&&j>=0&&j<C.length)&&[...rows].every(r=>Number.isInteger(r)&&r>=0&&r<n),"integral phase scope");
 // Reconstruct the original subsystem using only cited rows. Pair rows
 // are all retained, so phase coordinates are canonically reproducible.
 const post=Array.from({length:n},(_,r)=>cert.V.filter(j=>C[j].includes(r))),links=new Map(cert.V.map(j=>[j,[]])),phase=new Map(),sign=new Map();
 for(const r of rows)if(post[r].length===2){const [a,b]=post[r];links.get(a).push(b);links.get(b).push(a);}
 let count=0;for(const j of cert.V)if(!phase.has(j)){phase.set(j,count);sign.set(j,0);const q=[j];for(let i=0;i<q.length;i++)for(const h of links.get(q[i])){if(!phase.has(h)){phase.set(h,count);sign.set(h,1-sign.get(q[i]));q.push(h);}else ck(sign.get(h)!==sign.get(q[i]),"integral odd component");}count++;}
 const bit=l=>1n<<BigInt(l),ids=function*(v){while(v){const h=v&-v;yield h.toString(2).length-1;v^=h;}};
 const D=[],outside=new Set();ck(Array.isArray(cert.proof)&&cert.proof.length>0,"integral proof");
 for(const p of cert.proof){
  let cube;
  if(p.kind==="row"){
   ck(rows.has(p.r)&&typeof p.cube==="string"&&/^[0-9a-f]+$/.test(p.cube),"integral row");
   cube=BigInt("0x"+p.cube);const fixed=new Map(),f=new Map();
   for(const j of post[p.r]){const k=phase.get(j),b=1-sign.get(j),a=f.get(k)||[0,0];a[b]++;f.set(k,a);}
   for(const l of ids(cube)){const k=l>>1;ck(k<count&&f.has(k)&&!fixed.has(k),"integral row literal");fixed.set(k,l&1);}
   let sums=new Set([0]);for(const [k,a] of f){const s=new Set();for(const x of sums)for(const b of [0,1])if(!fixed.has(k)||fixed.get(k)===b)s.add(x+a[b]);sums=s;}
   ck(!sums.has(1),"integral row contradiction");
  }else if(p.kind==="demand"){
   ck(typeof resolveDemand==="function"&&typeof p.ref==="string"&&typeof p.cube==="string"&&/^[0-9a-f]+$/.test(p.cube),"integral demand premise");
   const raw=resolveDemand(p.ref),E=Array.isArray(raw)?{positive:raw,negative:[]}:raw;
   ck(E&&Array.isArray(E.positive)&&Array.isArray(E.negative)&&new Set(E.positive).size===E.positive.length&&new Set(E.negative).size===E.negative.length&&[...E.positive,...E.negative].every(j=>Number.isInteger(j)&&j>=0&&j<C.length),"original verified signed demand");
   cube=BigInt("0x"+p.cube);const seen=new Set();
   for(const l of ids(cube)){ck((l>>1)<count&&!seen.has(l>>1),"demand literal scope");seen.add(l>>1);}
   for(const j of E.positive){if(!V.has(j))outside.add(j);else{const l=2*phase.get(j)+(sign.get(j)^1);ck(!!(cube&bit(l^1)),"positive demand not excluded");}}
   // A negative literal outside V would make the restricted clause true;
   // it cannot be used as an impossible signed premise in this chart.
   for(const j of E.negative){ck(V.has(j),"negative outside live bank");const l=2*phase.get(j)+sign.get(j);ck(!!(cube&bit(l^1)),"negative demand not excluded");}
  }else{
   ck(p.kind==="resolve"&&Number.isInteger(p.a)&&Number.isInteger(p.b)&&p.a>=0&&p.b>=0&&p.a<D.length&&p.b<D.length&&Number.isInteger(p.p)&&p.p>=0&&p.p<count,"integral resolution order");
   const A=D[p.a],B=D[p.b],x=bit(2*p.p),y=x<<1n;
   ck((!!(A&x)&&!!(B&y))|| (!!(A&y)&&!!(B&x)),"integral complementary pivot");
   cube=(A|B)&~(x|y);const seen=new Set();for(const l of ids(cube)){ck(!seen.has(l>>1),"integral consistent cube");seen.add(l>>1);}
  }
  D.push(cube);
 }
 ck(Number.isInteger(cert.root)&&cert.root>=0&&cert.root<D.length,"integral root");
 const E=new Set([...outside,...C.flatMap((a,j)=>!V.has(j)&&a.some(r=>rows.has(r))?[j]:[])]);
 if(cert.kind==="integral-cube"){
  const root=[...ids(D[cert.root])];ck(root.length>0&&Array.isArray(cert.lifts)&&cert.lifts.length===root.length,"integral cube lifts");
  for(let i=0;i<root.length;i++){
   const a=cert.lifts[i],l=root[i],j=a.j;
   ck(a.l===l&&V.has(j)&&phase.get(j)===(l>>1),"phase representative");
   if((l&1)^sign.get(j)){ck(C[j].includes(a.row),"alternative original row");for(let k=0;k<C.length;k++)if(k!==j&&C[k].includes(a.row))E.add(k);}
   else{ck(a.row===-1,"negative representative");E.add(j);}
  }
  ck(E.size===cert.width,"integral cube demand width");
 }else ck(cert.kind==="integral"&&D[cert.root]===0n,"empty integral root");
 return [...E].sort((a,b)=>a-b);
}
 function acquire(C,n,pins,bank,opt={}){
  if(opt.exact===true)return exact(C,n,pins,bank,opt);
  const T={work:0,phaseCount:0,pairRows:0,phaseColumns:0,rows:0,projections:0,arcs:0,checks:0,unsupported:0},cap=opt.work??300000,stop=Symbol(),pay=(a=1)=>{if(a>cap-T.work)throw stop;T.work+=a;},out=(status,e={})=>({status,T,...e});
  try{
   const P=new Set(pins.flatMap(j=>C[j])),V=[...new Set(pins.concat(bank.filter(j=>C[j].every(r=>!P.has(r)))))].sort((a,b)=>a-b);pay(n+6*V.length);
   const g=geometry(C,n,V);T.phaseCount=g.count;T.pairRows=g.pairRows.length;T.phaseColumns=V.length;
   if(g.odd)return out("REFUSED",{cert:{kind:"odd",V,rows:g.pairRows}});
   const A=Array.from({length:2*g.count},()=>[]),R=Array.from({length:2*g.count},()=>[]),clauses=[];
   function add(r,forbid){
    const id=clauses.length;clauses.push({r,forbid});T.projections++;
    const [a,b=a]=forbid;
    for(const [u,v] of [[a,b^1],[b,a^1]]){A[u].push({v,id});R[v].push(u);T.arcs++;}
   }
   // Exact attainable sums for each local phase row. Contributions are
   // nonnegative; sums above one cannot return to the target.
   function feasible(M,fixed){
    let possible=1;
    for(const [p,a] of M){pay();let z=0;for(let b=0;b<2;b++)if(!fixed.has(p)||fixed.get(p)===b){if(a[b]<=1)z|=possible<<a[b];}possible=z&3;if(!possible)return false;}
    return !!(possible&2);
   }
   for(let r=0;r<n;r++){
    const M=form(g,r),ps=[...M.keys()];T.rows++;
    if(!feasible(M,new Map()))return out("REFUSED",{cert:{kind:"row",V,rows:[...new Set(g.pairRows.concat(r))],row:r}});
    if(ps.length>(opt.width??12)){T.unsupported++;continue;}
    for(let i=0;i<ps.length;i++)for(let b=0;b<2;b++){
     const p=ps[i],a=2*p+b;if(!feasible(M,new Map([[p,b]]))){add(r,[a]);continue;}
     for(let k=i+1;k<ps.length;k++)for(let d=0;d<2;d++){const q=ps[k];if(!feasible(M,new Map([[p,b],[q,d]])))add(r,[a,2*q+d]);}
    }
   }
   const seen=new Set(),order=[],component=Array(A.length).fill(-1);
   for(let r=0;r<A.length;r++)if(!seen.has(r)){
    const stack=[[r,0]];seen.add(r);while(stack.length){pay();const a=stack.at(-1);if(a[1]===A[a[0]].length){order.push(a[0]);stack.pop();continue;}const b=A[a[0]][a[1]++].v;if(!seen.has(b)){seen.add(b);stack.push([b,0]);}}
   }
   let groups=0;for(const r of order.reverse())if(component[r]<0){const q=[r];component[r]=groups;for(let i=0;i<q.length;i++)for(const b of R[q[i]]){pay();if(component[b]<0){component[b]=groups;q.push(b);}}groups++;}
   for(let p=0;p<g.count;p++)if(component[2*p]===component[2*p+1]){
    function path(a,b){const q=[a],prev=new Map([[a,null]]);for(let i=0;i<q.length&&!prev.has(b);i++)for(const e of A[q[i]]){pay();if(!prev.has(e.v)){prev.set(e.v,{from:q[i],id:e.id});q.push(e.v);}}ck(prev.has(b),"SCC path");const steps=[];for(let j=b;j!==a;){const e=prev.get(j);steps.push({from:e.from,to:j,clause:clauses[e.id]});j=e.from;}return steps.reverse();}
    const paths=[path(2*p,2*p+1),path(2*p+1,2*p)],rows=[...new Set(g.pairRows.concat(paths.flat().map(e=>e.clause.r)))];
    return out("REFUSED",{cert:{kind:"scc",V,rows,paths}});
   }
   const bits=range(g.count).map(p=>Number(component[2*p+1]>component[2*p])),W=V.filter(j=>(bits[g.phase[j]]^g.sign[j])===1);
   pay(3*W.length+n);T.checks+=W.length;
   if(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n&&pins.every(j=>W.includes(j)))return out("WITNESS",{W});
   return out("UNKNOWN");
  }catch(e){if(e===stop)return out("UNKNOWN",{reason:"cap"});throw e;}
 }
 // Independent proof checker: reconstruct only the named original row
 // subsystem; use parity paths and explicit attainable-sum sets, not SCC.
 function verify(C,n,cert,resolveDemand=null){
  if(cert.kind==="integral"||cert.kind==="integral-cube")return verifyIntegral(C,n,cert,resolveDemand);
  const V=new Set(cert.V),rows=new Set(cert.rows);ck(V.size===cert.V.length&&rows.size===cert.rows.length&&[...V].every(j=>Number.isInteger(j)&&j>=0&&j<C.length)&&[...rows].every(r=>Number.isInteger(r)&&r>=0&&r<n),"phase scope");
  const post=Array.from({length:n},(_,r)=>cert.V.filter(j=>C[j].includes(r))),phase=new Map(),sign=new Map(),links=new Map(cert.V.map(j=>[j,[]]));
  for(const r of rows)if(post[r].length===2){const [a,b]=post[r];links.get(a).push(b);links.get(b).push(a);}
  // Producer includes every original two-payer row; preserve its canonical
  // phase numbering, even for unconstrained variables.
  let count=0,odd=false;for(const j of cert.V)if(!phase.has(j)){phase.set(j,count);sign.set(j,0);const q=[j];for(let i=0;i<q.length;i++)for(const k of links.get(q[i])){const a=q[i];if(!phase.has(k)){phase.set(k,count);sign.set(k,1-sign.get(a));q.push(k);}else if(sign.get(a)===sign.get(k))odd=true;}count++;}
  function impossible(r,forbid){
   ck(rows.has(r)&&forbid.length<=2,"phase row proof");const f=new Map(),fixed=new Map();
   for(const j of post[r]){const p=phase.get(j),b=1-sign.get(j),a=f.get(p)||[0,0];a[b]++;f.set(p,a);}
   for(const a of forbid){ck(Number.isInteger(a)&&a>=0&&a<2*count&&f.has(a>>1)&&!fixed.has(a>>1),"phase literal");fixed.set(a>>1,a&1);}
   let sums=new Set([0]);for(const [p,a] of f){const t=new Set();for(const s of sums)for(let b=0;b<2;b++)if(!fixed.has(p)||fixed.get(p)===b)t.add(s+a[b]);sums=t;}return !sums.has(1);
  }
  if(cert.kind==="odd")ck(odd,"odd proof");
  else if(cert.kind==="row")ck(!odd&&impossible(cert.row,[]),"row proof");
  else{
   ck(cert.kind==="scc"&&!odd&&cert.paths.length===2&&cert.paths.every(a=>a.length),"SCC proof");
   const [a,b]=cert.paths;ck(a[0].from===(a.at(-1).to^1)&&b[0].from===a.at(-1).to&&b.at(-1).to===a[0].from,"mutual implication");
   for(const path of cert.paths)for(let i=0;i<path.length;i++){const e=path[i],f=e.clause.forbid;ck((f.length===1||f.length===2)&&impossible(e.clause.r,f)&&f.includes(e.from)&&f.includes(e.to^1)&&(f.length===1||e.from!== (e.to^1))&&(!i||path[i-1].to===e.from),"implication proof");}
  }
  return C.flatMap((a,j)=>!V.has(j)&&a.some(r=>rows.has(r))?[j]:[]);
 }
 return {acquire,verify};
}
module.exports=engine();

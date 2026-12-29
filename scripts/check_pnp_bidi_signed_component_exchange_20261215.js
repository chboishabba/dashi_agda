"use strict";
// Johl Brown / DASHI, agent-assisted. Extends original rooted one-deficit exchange and collective release to signed anchor defects; no C1 assertion.
function engine(Phase){
 const ck=(x,m)=>{if(!x)throw Error(m)},bit=i=>1n<<BigInt(i),ids=function*(b){while(b){const t=b&-b;yield t.toString(2).length-1;b^=t;}},mask=a=>a.reduce((s,i)=>s|bit(i),0n),hex=b=>b.toString(16),pop=b=>{let n=0;while(b){b&=b-1n;n++;}return n;};
 function geometry(C,n,Y){
  ck(Number.isInteger(n)&&n>0&&n%3===0&&C.every(a=>a.length===3&&new Set(a).size===3&&a.every(r=>Number.isInteger(r)&&r>=0&&r<n)),"source");
  ck(new Set(Y).size===Y.length&&Y.every(j=>Number.isInteger(j)&&j>=0&&j<C.length),"anchor");
  const H=mask(Y),M=C.map(mask),post=Array.from({length:n},()=>[]),owners=Array.from({length:n},()=>[]);
  for(let j=0;j<C.length;j++)for(const r of C[j]){post[r].push(j);if(H&bit(j))owners[r].push(j);}
  const B=C.map(a=>mask([...new Set(a.flatMap(r=>owners[r]))]));
  const conflicts=C.map((a,j)=>mask([...new Set(a.flatMap(r=>post[r]))].filter(k=>k!==j)));
  let U=0n,S=0n;for(let r=0;r<n;r++){if(!owners[r].length)U|=bit(r);else if(owners[r].length>1)S|=bit(r);}
  return {H,M,post,owners,B,conflicts,U,S};
 }
 function frontier(G,A,D,P,U,S,j,kind,charge,T){
  const d=kind==="remove"?D|bit(j):D|G.B[j],p=kind==="remove"?P:P|G.M[j],a=kind==="remove"?A:A|bit(j);
  let rows=kind==="remove"?0n:G.M[j];
  for(const k of ids(d&~D)){charge();rows|=G.M[k];}
  for(const r of ids(rows)){
   charge(1+G.owners[r].length);T.frontierUpdates++;
   const count=G.owners[r].filter(k=>!(d&bit(k))).length+Number(!!(p&bit(r)));
   U&=~bit(r);S&=~bit(r);if(count===0)U|=bit(r);else if(count>1)S|=bit(r);
  }
  return [a,d,p,U,S];
 }
 function guarded(C,n,Y,opt={}){
 const source=geometry(C,n,Y),{H,M,post,owners,B,conflicts}=source,cap=opt.nodes??10000,workCap=opt.work??2000000,cores=opt.cores??[],E=cores.map(c=>Phase.verify(C,n,c)).concat(externalDemands(C,n,opt.external)),proof=[],G=[],stateCache=new Map(),canonical=new Map(),buckets=new Map(),prospective=new Map(),watched=new Map(),where=[],ready=new Set(),stop=Symbol(),words=1+Math.ceil(C.length/32),T={nodes:0,work:0,choices:0,forced:0,forward:0,backward:0,demandBranches:0,demandChecks:0,cacheHits:0,proofNodes:0,maxRelease:0,maxIntroduced:0,bestDefect:n,cap,workCap,frontierUpdates:0,frontierRows:0,blockerWordChecks:0,guardChecks:0,guardHits:0,backjumps:0,guardAliases:0,guardWords:0,negativeElisions:0,imported:0,prospectiveChecks:0,prospectiveHits:0,prospectiveRowCuts:0,prospectiveForced:0,prospectiveLookups:0,prospectiveIndexEntries:0,prospectiveBudgetStops:0,watchMoves:0,watchChecks:0,watchReadyHits:0,watchSyncs:0,watchAdmissions:0,watchIgnored:0,componentCalls:0,componentIncidences:0,componentRows:0,componentRefusals:0,componentCrossings:0};
 const charge=(a=1)=>{if(a>workCap-T.work)throw stop;T.work+=a;},holds=(g,A,D)=>!(g.pos&~A)&&!(g.neg&~D);
 let WA=0n,WD=0n;
 const shift=BigInt(C.length);
 function rewatch(id){
  charge(words);T.watchChecks++;
  const old=where[id];if(old===-1)ready.delete(id);else if(old!==undefined)watched.get(old).delete(id);
  const g=G[id],missing=(g.pos&~WA)|((g.neg&~WD)<<shift);
  if(!missing){where[id]=-1;ready.add(id);return;}
  // A single missing requirement suffices to keep the obstruction
  // dormant. Prefer a sparse bucket among its unmet requirements.
  let k=-1,size=Infinity;
  for(const j of ids(missing)){charge();const n=watched.get(j)?.size??0;if(n<size){k=j;size=n;if(!n)break;}}
  where[id]=k;if(!watched.has(k))watched.set(k,new Set());watched.get(k).add(id);T.watchMoves++;
 }
 function sync(A,D){
  if(opt.watched!==true||A===WA&&D===WD)return;
  const activated=(A&~WA)|((D&~WD)<<shift);WA=A;WD=D;T.watchSyncs++;
  // Backtracking may deactivate a ready conflict; a dormant watch
  // cannot become true merely by deactivation.
  for(const id of [...ready])rewatch(id);
  for(const k of ids(activated))for(const id of [...(watched.get(k)||[])])rewatch(id);
 }
 const hint=new Set(opt.hint??[]),hash=j=>Math.imul((j+1)^(opt.seed??369),0x9e3779b1)>>>0;
 function index(i){const g=G[i],key=hex(g.pos)+":"+hex(g.neg);if(!canonical.has(key))canonical.set(key,i);
  let best=-1,size=Infinity;for(const j of ids(g.pos|(g.neg<<BigInt(C.length)))){const k=buckets.get(j)?.length??0;if(k<size){size=k;best=j;}}
  if(!buckets.has(best))buckets.set(best,[]);buckets.get(best).push(i);
  if(opt.watched===true){
   const width=pop(g.pos)+pop(g.neg);
   if(T.watchAdmissions<(opt.watchLimit??4096)&&width<=(opt.watchWidth??32)){T.watchAdmissions++;rewatch(i);}else T.watchIgnored++;
  }
  if(opt.prospective===true&&opt.watched!==true){
   // Any newly activated guard must mention at least one new literal.
   // Index every support literal, not just the ordinary reuse anchor.
   for(const j of ids(g.pos|(g.neg<<BigInt(C.length)))){if(!prospective.has(j))prospective.set(j,[]);prospective.get(j).push(i);T.prospectiveIndexEntries++;}
  }
 }
 if(opt.inventory?.length){
  replayGuarded(C,n,Y,{status:"UNKNOWN",root:null,cores,proof:opt.inventory,external:opt.external,T:{}});
  for(const p of opt.inventory){const i=proof.length;proof.push(p);G.push({pos:BigInt("0x"+p.pos),neg:BigInt("0x"+p.neg)});try{index(i);}catch(e){if(e!==stop)throw e;T.imported=proof.length;return {status:"UNKNOWN",root:null,cores,proof,guarded:true,external:opt.external,T};}}T.imported=proof.length;
 }
 function find(A,D){
  if(opt.reuse===false)return -1;
  const keys=[-1,...ids(A|(D<<BigInt(C.length)))];let scans=0;
  for(const k of keys){const b=buckets.get(k)||[];for(let i=b.length-1;i>=0&&i>=b.length-(opt.scan??4);i--){if(scans++>=(opt.scanTotal??64))return -1;charge(words);T.guardChecks++;if(holds(G[b[i]],A,D)){T.guardHits++;return b[i];}}}return -1;
 }
 function anticipate(A,D,kind,j,budget){
  const a=kind==="remove"?A:A|bit(j),d=kind==="remove"?D|bit(j):D|B[j];
  const keys=[...ids((a&~A)|((d&~D)<<shift))],seen=new Set();
  T.prospectiveLookups++;
  for(const k of keys){const bucket=opt.watched===true?[...(watched.get(k)||[])]:prospective.get(k)||[];
   for(let i=bucket.length-1;i>=0&&i>=bucket.length-(opt.prospectiveScan??8);i--){
    const id=bucket[i];if(seen.has(id))continue;
    if(budget.left<=0){T.prospectiveBudgetStops++;return -1;}budget.left--;seen.add(id);
    charge(words);T.prospectiveChecks++;
    if(holds(G[id],a,d)){T.prospectiveHits++;return id;}
   }
  }return -1;
 }
 function pull(g,kind,j){return kind==="remove"?{pos:g.pos,neg:g.neg&~bit(j)}:{pos:g.pos&~bit(j),neg:g.neg&~B[j]};}
 function store(A,D,key,label,steps,pos,neg){
  sync(A,D);let covered=0n;for(const j of ids(pos)){charge();covered|=B[j];}
  T.negativeElisions+=pop(neg&covered);neg&=~covered;
  const g={pos,neg};ck(holds(g,A,D),"guard scope");charge(words);
  const k=hex(pos)+":"+hex(neg),old=canonical.get(k);if(old!==undefined){stateCache.set(key,old);T.guardAliases++;return old;}
  const id=proof.length;proof.push({...label,steps,pos:hex(pos),neg:hex(neg)});G.push(g);index(id);stateCache.set(key,id);T.proofNodes++;T.guardWords+=pop(pos)+pop(neg);return id;
 }
 function componentGuard(A,D,P,key){
  // The residual carrier retains every original column compatible with
  // the introduced columns and not explicitly excluded. All exact
  // completions must partition each of its connected row components.
  const unpaid=((1n<<BigInt(n))-1n)&~P,remaining=new Set(ids(unpaid));
  T.componentCalls++;
  while(remaining.size){
   const q=[remaining.values().next().value],rowSet=new Set(q),seen=new Set();remaining.delete(q[0]);
   for(let i=0;i<q.length;i++){const r=q[i];charge();T.componentRows++;
    for(const j of post[r]){charge();T.componentIncidences++;if(seen.has(j)||(D&bit(j))||(P&M[j]))continue;
     seen.add(j);for(const s of C[j])if(!rowSet.has(s)){rowSet.add(s);remaining.delete(s);q.push(s);}
    }
   }
   if(q.length%3===0)continue;
   const S=mask(q),cross=new Set();for(const r of q)for(const j of post[r]){charge();cross.add(j);}
   const steps=[];let pos=0n,neg=0n;
   for(const j of cross){charge(words);if((M[j]&S)===M[j])continue;
    T.componentCrossings++;const h=conflicts[j]&A;
    if(h){const b=[...ids((h&pos)||h)][0];pos|=bit(b);steps.push({j,kind:"hit",a:b});}
    else{ck(!!(D&bit(j)),"crossing excluded");neg|=bit(j);steps.push({j,kind:"excluded"});}
   }
   T.componentRefusals++;return store(A,D,key,{kind:"component",rows:q},steps,pos,neg);
  }return -1;
 }
 let W=null;
 function visit(A,D,P,U,S){
  const key=hex(A)+":"+hex(D);if(stateCache.has(key)){T.cacheHits++;return stateCache.get(key);}
  if(T.nodes>=cap)throw stop;T.nodes++;charge();sync(A,D);if(opt.watched===true&&ready.size){T.watchReadyHits++;return ready.values().next().value;}const old=find(A,D);if(old>=0)return old;
  T.maxRelease=Math.max(T.maxRelease,pop(D));T.maxIntroduced=Math.max(T.maxIntroduced,pop(A));
  let best=null,defect=0;const budget={left:opt.prospectiveTotal??64},tested=new Map();
  const rank=q=>{
   if((opt.prospective!==true&&opt.watched!==true)||!q.js.length)return q;
   // Only pay lookahead on rows competitive with the current pivot.
   if(best&&q.js.length>(best.live??best.js.length)+(opt.prospectiveSlack??1))return q;
   q.pruned=new Map();for(const j of q.js){const k=q.kind+':'+j;let z=tested.get(k);if(z===undefined){z=anticipate(A,D,q.kind,j,budget);tested.set(k,z);}if(z>=0)q.pruned.set(j,z);}
   q.live=q.js.length-q.pruned.size;if(q.pruned.size)T.prospectiveRowCuts++;return q;
  };
  for(const r of opt.frontier===true?ids(U|S):Array.from({length:n},(_,r)=>r)){
   T.frontierRows++;charge(1+owners[r].length);const live=owners[r].filter(j=>!(D&bit(j))),count=live.length+Number(!!(P&bit(r)));
   if(count===1)continue;defect+=Math.abs(count-1);
   let q;
   if(count>1){ck(!(P&bit(r)),"added disjoint");q={kind:"remove",r,js:live.slice(0,2),all:live.slice(0,2)};}
   else{const js=[];for(const j of post[r]){charge();if(!(H&bit(j))&&!(P&M[j]))js.push(j);}q={kind:"add",r,js,all:post[r]};}
   q=rank(q);if(!best||(q.live??q.js.length)<(best.live??best.js.length))best=q;
  }
  T.bestDefect=Math.min(T.bestDefect,defect);
  if(!defect){W=[...ids((H&~D)|A)];ck(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n,"witness");return -1;}
  if(opt.useCores!==false&&best.js.length>1){
   for(let i=0;i<Math.min(E.length,opt.coreLimit??32);i++){T.demandChecks++;charge(1+E[i].length);
    if(E[i].some(j=>((H&~D)|A)&bit(j)))continue;const js=E[i].filter(j=>!(H&bit(j))&&!(P&M[j]));
    if(js.length<best.js.length){best={kind:"demand",ref:i,js,all:E[i]};if(js.length<=1)break;}
   }
  }
  if(opt.component===true&&best.js.length>1&&pop(A)>=(opt.componentMin??0)&&T.nodes%(opt.componentEvery??1)===0){const z=componentGuard(A,D,P,key);if(z>=0)return z;}
  if(best.pruned?.size&&(best.live??best.js.length)===1)T.prospectiveForced++;
  if(best.js.length===1)T.forced++;
  if(best.kind==="remove")T.backward++;else if(best.kind==="add")T.forward++;else T.demandBranches++;
  best.js.sort((a,b)=>best.kind==="remove"?hash(a)-hash(b):pop(B[a]&~D)-pop(B[b]&~D)||Number(!hint.has(a))-Number(!hint.has(b))||hash(a)-hash(b));
  const steps=[];let pos=0n,neg=0n;
  for(const j of best.js){T.choices++;charge(words);
   const prior=best.pruned?.get(j);
   const z=prior!==undefined?prior:opt.frontier===true?visit(...frontier(source,A,D,P,U,S,j,best.kind,charge,T)):best.kind==="remove"?visit(A,D|bit(j),P,U,S):visit(A|bit(j),D|B[j],P|M[j],U,S);if(z===-1)return -1;
   if(holds(G[z],A,D)){T.backjumps++;stateCache.set(key,z);return z;}
   const g=pull(G[z],best.kind,j);ck(holds(g,A,D),"pulled guard");pos|=g.pos;neg|=g.neg;steps.push({j,kind:"child",id:z});
  }
  const chosen=new Set(best.js);
  for(const j of best.all)if(!chosen.has(j)){
   charge(words);let blockers=0n;
   if(opt.frontier===true){charge(words);T.blockerWordChecks++;blockers=conflicts[j]&A;}
   else for(const a of ids(A)){charge();if(a!==j&&(M[a]&M[j]))blockers|=bit(a);}
   if(blockers){const a=[...ids((blockers&pos)||blockers)][0];pos|=bit(a);steps.push({j,kind:"hit",a});}
   else {ck((H&bit(j))&&(D&bit(j)),"excluded anchor");neg|=bit(j);steps.push({j,kind:"excluded"});}
  }
  const {js,all,live,pruned,...label}=best;return store(A,D,key,label,steps,pos,neg);
 }
 try{const root=visit(0n,0n,0n,source.U,source.S);return W?{status:"WITNESS",W,cores,proof,guarded:true,external:opt.external,T}:{status:"REFUSED",root,cores,proof,guarded:true,external:opt.external,T};}
 catch(e){if(e!==stop)throw e;return {status:"UNKNOWN",root:null,cores,proof,guarded:true,external:opt.external,T};}
}
 function replayGuarded(C,n,Y,out){
 geometry(C,n,Y);const H=new Set(Y),E=out.cores.map(c=>Phase.verify(C,n,c)).concat(externalDemands(C,n,out.external)),DAG=[],valid=j=>Number.isInteger(j)&&j>=0&&j<C.length,eq=(a,b)=>a.size===b.size&&[...a].every(j=>b.has(j)),conflict=(j,k)=>j!==k&&C[j].some(r=>C[k].includes(r));
 const parse=h=>{ck(typeof h==="string"&&/^[0-9a-f]+$/.test(h),"guard mask");return new Set(ids(BigInt("0x"+h)));};
 let alternatives=0;
 for(const p of out.proof){
  const pos=parse(p.pos),neg=parse(p.neg),P=new Set(),N=new Set();ck([...pos].every(j=>valid(j)&&!H.has(j))&&[...neg].every(j=>H.has(j)),"guard scope");
  let all;
  if(p.kind==="remove"){ck(Number.isInteger(p.r)&&p.r>=0&&p.r<n&&p.steps.length===2&&p.steps.every(s=>s.kind==="child"&&H.has(s.j)&&C[s.j].includes(p.r)),"original overlap pair");all=p.steps.map(s=>s.j);ck(new Set(all).size===2,"different overlap payers");}
  else if(p.kind==="add"){ck(Number.isInteger(p.r)&&p.r>=0&&p.r<n,"original row");all=C.flatMap((a,j)=>a.includes(p.r)?[j]:[]);}
  else if(p.kind==="component"){
   ck(Array.isArray(p.rows)&&p.rows.length%3!==0&&new Set(p.rows).size===p.rows.length&&p.rows.every(r=>Number.isInteger(r)&&r>=0&&r<n),"component charge rows");
   const S=new Set(p.rows);all=C.flatMap((a,j)=>{const d=a.filter(r=>S.has(r)).length;return d===1||d===2?[j]:[];});
   ck(p.steps.every(s=>s.kind==="hit"||s.kind==="excluded"),"component crossing proof");
  }
  else {ck(p.kind==="demand"&&Number.isInteger(p.ref)&&p.ref>=0&&p.ref<E.length,"original demand");all=E[p.ref];}
  ck(Array.isArray(p.steps)&&p.steps.length===all.length&&eq(new Set(p.steps.map(s=>s.j)),new Set(all)),"complete payer coverage");
  for(const s of p.steps){alternatives++;const j=s.j;
   if(s.kind==="excluded"){ck(p.kind!=="remove"&&H.has(j),"excluded anchor");N.add(j);}
   else if(s.kind==="hit"){ck(p.kind!=="remove"&&valid(s.a)&&!H.has(s.a)&&conflict(s.a,j),"original blocker");P.add(s.a);}
   else{
    ck(s.kind==="child"&&Number.isInteger(s.id)&&s.id>=0&&s.id<DAG.length,"guard dependency");const g=DAG[s.id];
    if(p.kind==="remove"){for(const a of g.pos)P.add(a);for(const a of g.neg)if(a!==j)N.add(a);}
    else {ck(!H.has(j),"introduced payer");for(const a of g.pos)if(a!==j)P.add(a);for(const a of g.neg)if(!conflict(j,a))N.add(a);}
   }
  }
  for(const a of [...N])if([...P].some(j=>conflict(j,a)))N.delete(a);
  ck(eq(P,pos)&&eq(N,neg),"guard support identity");DAG.push({pos,neg});
 }
 if(out.status==="REFUSED")ck(Number.isInteger(out.root)&&out.root>=0&&out.root<DAG.length&&!DAG[out.root].pos.size&&!DAG[out.root].neg.size,"unconditional root");
 else if(out.status==="WITNESS"){const W=out.W;ck(W.length===n/3&&new Set(W).size===W.length&&W.every(valid)&&new Set(W.flatMap(j=>C[j])).size===n,"original witness");}
 else ck(out.status==="UNKNOWN"&&out.root===null,"unknown");
 return {nodes:DAG.length,alternatives,cores:E.length};
}
 function solve(C,n,Y,opt={}){
  if(opt.guarded===true)return guarded(C,n,Y,opt);
  const source=geometry(C,n,Y),{H,M,post,owners,B,conflicts}=source,cap=opt.nodes??10000,workCap=opt.work??2000000,cores=opt.cores??[],E=cores.map(c=>Phase.verify(C,n,c)).concat(externalDemands(C,n,opt.external)),proof=[],cache=new Map(),stop=Symbol(),words=1+Math.ceil(C.length/32),T={nodes:0,work:0,choices:0,forced:0,forward:0,backward:0,demandBranches:0,demandChecks:0,cacheHits:0,proofNodes:0,maxRelease:0,maxIntroduced:0,bestDefect:n,cap,workCap,frontierUpdates:0,frontierRows:0,blockerWordChecks:0};
  const charge=(a=1)=>{if(a>workCap-T.work)throw stop;T.work+=a;};
  const store=(A,D,k,node)=>{charge(words);const i=proof.length;proof.push({A:hex(A),D:hex(D),...node});cache.set(k,i);T.proofNodes++;return i;};
  let W=null;
  function visit(A,D,P,U,S){
   const key=hex(A)+":"+hex(D);if(cache.has(key)){T.cacheHits++;return cache.get(key);}
   if(T.nodes>=cap)throw stop;T.nodes++;charge(1);T.maxRelease=Math.max(T.maxRelease,pop(D));T.maxIntroduced=Math.max(T.maxIntroduced,pop(A));
   let best=null,defect=0;
   // Original current count from fixed added columns and remaining anchor.
   for(const r of opt.frontier===true?ids(U|S):Array.from({length:n},(_,r)=>r)){
    T.frontierRows++;charge(1+owners[r].length);const live=owners[r].filter(j=>!(D&bit(j))),count=live.length+Number(!!(P&bit(r)));
    if(count===1)continue;defect+=Math.abs(count-1);
    let q;
    if(count>1){ck(!(P&bit(r)),"added disjoint from retained");q={kind:"remove",r,js:live};}
    else {const js=[];for(const j of post[r]){charge();if(!(H&bit(j))&&!(P&M[j]))js.push(j);}q={kind:"add",r,js};}
    if(!best||q.js.length<best.js.length)best=q;
   }
   T.bestDefect=Math.min(T.bestDefect,defect);
   if(!defect){W=[...ids((H&~D)|A)];ck(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n,"original cover");return -1;}
   // A necessary original payment with no remaining anchor payer and no
   // already chosen introduced payer must select a compatible exterior.
   // This is the backward-to-forward requirement in the same state.
   if(opt.useCores!==false&&best.js.length>1){
    const limit=Math.min(E.length,opt.coreLimit??32);
    for(let i=0;i<limit;i++){T.demandChecks++;const e=E[i];charge(1+e.length);
     if(e.some(j=>((H&~D)|A)&bit(j)))continue;
     const js=e.filter(j=>!(H&bit(j))&&!(P&M[j]));
     if(js.length<best.js.length){best={kind:"demand",ref:i,js};if(js.length<=1)break;}
    }
   }
   const children=[];
   if(best.js.length===1)T.forced++;
   if(best.kind==="remove")T.backward++;else if(best.kind==="add")T.forward++;else T.demandBranches++;
   // Prefer few new releases, then the existing alternative anchor hint.
   const hint=opt.hintSet??new Set(opt.hint??[]),hash=j=>Math.imul((j+1)^(opt.seed??369),0x9e3779b1)>>>0;
   best.js.sort((a,b)=>best.kind==="remove"?hash(a)-hash(b):pop(B[a]&~D)-pop(B[b]&~D)||Number(!hint.has(a))-Number(!hint.has(b))||hash(a)-hash(b));
   for(const j of best.js){T.choices++;charge(words);const z=opt.frontier===true?visit(...frontier(source,A,D,P,U,S,j,best.kind,charge,T)):best.kind==="remove"?visit(A,D|bit(j),P,U,S):visit(A|bit(j),D|B[j],P|M[j],U,S);if(z===-1)return -1;children.push({j,id:z});}
   const {js,...label}=best;return store(A,D,key,{...label,children});
  }
  try{const root=visit(0n,0n,0n,source.U,source.S);return W?{status:"WITNESS",W,cores,proof,external:opt.external,T}:{status:"REFUSED",root,cores,proof,external:opt.external,T};}
  catch(e){if(e!==stop)throw e;return {status:"UNKNOWN",root:null,cores,proof,external:opt.external,T};}
 }
 // Independent replay checks original sets, not masks or search order.
 function replay(C,n,Y,out){
  if(out.guarded===true)return replayGuarded(C,n,Y,out);
  geometry(C,n,Y);const H=new Set(Y),E=out.cores.map(c=>Phase.verify(C,n,c)).concat(externalDemands(C,n,out.external)),DAG=[],valid=j=>Number.isInteger(j)&&j>=0&&j<C.length,eq=(a,b)=>a.size===b.size&&[...a].every(j=>b.has(j));
  let alternatives=0;
  for(const p of out.proof){
   ck(typeof p.A==="string"&&typeof p.D==="string"&&/^[0-9a-f]+$/.test(p.A)&&/^[0-9a-f]+$/.test(p.D),"state");
   const A=new Set(ids(BigInt("0x"+p.A))),D=new Set(ids(BigInt("0x"+p.D)));
   ck([...A].every(j=>valid(j)&&!H.has(j))&&[...D].every(j=>H.has(j)),"state scope");
   const added=new Set();for(const j of A)for(const r of C[j]){ck(!added.has(r),"introduced disjoint");added.add(r);}
   const live=Y.filter(j=>!D.has(j));ck(live.every(j=>C[j].every(r=>!added.has(r))),"forced blocker release");
   const active=new Set([...live,...A]),count=Array(n).fill(0);for(const j of active)for(const r of C[j])count[r]++;
   const compatible=j=>!H.has(j)&&C[j].every(r=>!added.has(r));let js;
   if(p.kind==="remove"){ck(Number.isInteger(p.r)&&p.r>=0&&p.r<n&&count[p.r]>1,"surplus");js=live.filter(j=>C[j].includes(p.r));}
   else if(p.kind==="add"){ck(Number.isInteger(p.r)&&p.r>=0&&p.r<n&&count[p.r]===0,"deficit");js=C.flatMap((a,j)=>a.includes(p.r)&&compatible(j)?[j]:[]);}
   else {ck(p.kind==="demand"&&Number.isInteger(p.ref)&&p.ref>=0&&p.ref<E.length&&E[p.ref].every(j=>!active.has(j)),"necessary payment scope");js=E[p.ref].filter(compatible);}
   ck(Array.isArray(p.children)&&eq(new Set(p.children.map(c=>c.j)),new Set(js))&&p.children.length===js.length,"all original alternatives");
   for(const c of p.children){alternatives++;ck(Number.isInteger(c.id)&&c.id>=0&&c.id<DAG.length,"earlier child");const q=DAG[c.id],a=new Set(A),d=new Set(D);
    if(p.kind==="remove")d.add(c.j);else{a.add(c.j);for(const k of Y)if(C[k].some(r=>C[c.j].includes(r)))d.add(k);}
    ck(eq(a,q.A)&&eq(d,q.D),"exact child transition");
   }DAG.push({A,D});
  }
  if(out.status==="REFUSED")ck(Number.isInteger(out.root)&&out.root>=0&&out.root<DAG.length&&!DAG[out.root].A.size&&!DAG[out.root].D.size,"empty root");
  else if(out.status==="WITNESS"){const W=out.W;ck(W.length===n/3&&new Set(W).size===W.length&&W.every(valid)&&new Set(W.flatMap(j=>C[j])).size===n,"witness");}
  else ck(out.status==="UNKNOWN"&&out.root===null,"cap");
  return {nodes:DAG.length,alternatives,cores:E.length};
 }
 // Reconstruct components of the symmetric difference by original rows.
 function component(C,n,Y,W){
  geometry(C,n,Y);ck(W.length===n/3&&new Set(W).size===W.length&&W.every(j=>Number.isInteger(j)&&j>=0&&j<C.length)&&new Set(W.flatMap(j=>C[j])).size===n,"target");
  const h=new Set(Y),w=new Set(W),diff=[...Y.filter(j=>!w.has(j)),...W.filter(j=>!h.has(j))],post=Array.from({length:n},()=>[]),seen=new Set(),counts=Array(n).fill(0);
  for(const j of Y)for(const r of C[j])counts[r]++;
  for(const j of diff)for(const r of C[j])post[r].push(j);
  const pieces=[];
  for(const j of diff)if(!seen.has(j)){const q=[j],rows=new Set();seen.add(j);
   for(let i=0;i<q.length;i++)for(const r of C[q[i]]){rows.add(r);for(const k of post[r])if(!seen.has(k)){seen.add(k);q.push(k);}}
   const remove=q.filter(j=>h.has(j)),add=q.filter(j=>w.has(j)),debt=[...rows].reduce((s,r)=>s+1-counts[r],0);
   ck(3*(add.length-remove.length)===debt,"component balance");
   pieces.push({remove,add,rows:[...rows],defects:[...rows].filter(r=>counts[r]!==1),debt});
  }
  const active=pieces.filter(a=>a.defects.length),remove=new Set(active.flatMap(a=>a.remove)),Z=Y.filter(j=>!remove.has(j)).concat(active.flatMap(a=>a.add));
  ck(Z.length===n/3&&new Set(Z.flatMap(j=>C[j])).size===n,"neutral deletion");
  return {pieces,active:active.length,W:Z};
 }

 // A signed obstruction is already a global mixed-polarity clause.
 // Do not widen its negative literals into row-alternative unions.
 function admit(C,n,Y,out,chosen=null){
  ck(out.guarded===true&&!out.external,"base signed proof bank");
  replayGuarded(C,n,Y,out);
  const ids0=chosen??out.proof.map((_,i)=>i);
  ck(Array.isArray(ids0)&&new Set(ids0).size===ids0.length&&ids0.every(i=>Number.isInteger(i)&&i>=0&&i<out.proof.length),"signed proof selection");
  return ids0.map(i=>{const p=out.proof[i];return {ref:"sg:"+i,positive:[...ids(BigInt("0x"+p.neg))],negative:[...ids(BigInt("0x"+p.pos))]};});
 }
 // Explicit acyclic packet: base signed proof -> restricted exact phase
 // proof -> original necessary payment -> either exchange consumer.
 function externalDemands(C,n,external){
  if(!external)return [];
  const D=admit(C,n,external.anchor,external.base,external.chosen),M=new Map(D.map(a=>[a.ref,a]));
  ck(Array.isArray(external.certs),"phase return certificates");
  return external.certs.map(cert=>Phase.verify(C,n,cert,ref=>{ck(M.has(ref),"signed earlier premise");return M.get(ref);}));
 }
 function phaseBridge(C,n,Y,base,opts={}){
  const pins=opts.pins??[],bank=opts.bank??C.map((_,j)=>j),paid=new Set(pins.flatMap(j=>C[j])),P=new Set(pins),V=new Set(pins.concat(bank.filter(j=>C[j].every(r=>!paid.has(r)))));
  const candidates=base.proof.map((p,i)=>{
   const negative=[...ids(BigInt("0x"+p.pos))],positive=[...ids(BigInt("0x"+p.neg))],width=negative.length+positive.length;
   const tautology=negative.some(j=>!V.has(j))||positive.some(j=>P.has(j));
   const live=negative.filter(j=>!P.has(j)).length+positive.filter(j=>V.has(j)).length;
   return {i,width,tautology,live};
  });
  const selected=opts.chosen??candidates.filter(a=>!opts.relevant||!a.tautology).sort((a,b)=>(opts.relevant?a.live-b.live:0)||a.width-b.width||b.i-a.i).slice(0,opts.limit??64).map(x=>x.i);
  const D=admit(C,n,Y,base,selected),M=new Map(D.map(a=>[a.ref,a]));
  const q=Phase.acquire(C,n,pins,bank,{...opts,exact:true,demands:D});
  const certs=[q.cert,...(q.partial||[])].filter(Boolean),payments=certs.map(cert=>Phase.verify(C,n,cert,ref=>{ck(M.has(ref),"signed earlier premise");return M.get(ref);}));
  if(q.status==="WITNESS")ck(q.W.length===n/3&&new Set(q.W).size===q.W.length&&new Set(q.W.flatMap(j=>C[j])).size===n&&pins.every(j=>q.W.includes(j))&&q.W.every(j=>bank.includes(j)),"phase witness");
  return {status:q.status,q,payments,external:{anchor:Y,base,chosen:selected,certs},dependencies:certs.reduce((s,a)=>s+(a.proof||[]).filter(p=>p.kind==="demand"&&p.ref.startsWith("sg:")).length,0)};
 }
 
 // Backward endpoint -> forward attainable original exchange. No
 // search oracle: W is an independently replayed original witness.
 // Neutral components are omitted; each move is an existing original
 // deficit introduction or surplus release, guided only by W.
 function witnessTrace(C,n,Y,W){
  const g=geometry(C,n,Y),target=component(C,n,Y,W).W,F=new Set(target),steps=[];
  let A=0n,D=0n,P=0n,U=g.U,S=g.S,T={frontierUpdates:0},charge=()=>{};
  const owners=g.owners,post=g.post;
  while(U||S){
   let kind,r,j;
   if(S){kind="remove";r=[...ids(S)][0];j=owners[r].find(k=>!(D&bit(k))&&!F.has(k));}
   else{kind="add";r=[...ids(U)][0];j=post[r].find(k=>F.has(k));}
   ck(j!==undefined&& (kind==="remove"?!!(g.H&bit(j)):!(g.H&bit(j))&&!(P&g.M[j])),"endpoint-guided original move");
   const [a,d,p,u,s]=frontier(g,A,D,P,U,S,j,kind,charge,T);
   ck((a!==A||d!==D)&&[...ids(a)].every(k=>F.has(k))&&[...ids(d)].every(k=>!F.has(k)),"monotone endpoint invariant");
   steps.push({kind,r,j,released:[...ids(d&~D)]});A=a;D=d;P=p;U=u;S=s;
   ck(steps.length<=C.length,"finite endpoint guidance");
  }
  const Z=[...ids((g.H&~D)|A)];ck(Z.length===n/3&&new Set(Z.flatMap(j=>C[j])).size===n,"endpoint trace cover");
  return {target,steps,W:Z,T:{moves:steps.length,introduced:pop(A),released:pop(D),frontierUpdates:T.frontierUpdates}};
 }
 function replayWitnessTrace(C,n,Y,W,out){
  geometry(C,n,Y);
  const valid=j=>Number.isInteger(j)&&j>=0&&j<C.length,cover=w=>Array.isArray(w)&&w.length===n/3&&new Set(w).size===w.length&&w.every(valid)&&new Set(w.flatMap(j=>C[j])).size===n;
  ck(cover(W)&&cover(out.target),"backward and active target");
  // The target is allowed to retain neutral parts of the anchor, but
  // every changed original column must come from the given endpoint.
  const H=new Set(Y),B=new Set(W),F=new Set(out.target);
  ck([...F].every(j=>H.has(j)||B.has(j))&&Y.every(j=>F.has(j)||!B.has(j)),"target provenance");
  const live=new Set(Y),introduced=new Set(),removed=new Set();let checks=0;
  for(const s of out.steps){
   ck(valid(s.j)&&Number.isInteger(s.r)&&s.r>=0&&s.r<n&&C[s.j].includes(s.r),"original trace move");
   const q=[...live].filter(j=>C[j].includes(s.r));let rel;
   if(s.kind==="remove"){
    ck(q.length>1&&H.has(s.j)&&live.has(s.j)&&!F.has(s.j),"surplus release");rel=[s.j];
   }else{
    ck(s.kind==="add"&&q.length===0&&!H.has(s.j)&&F.has(s.j)&&!live.has(s.j)&&[...introduced].every(j=>C[j].every(r=>!C[s.j].includes(r))),"deficit introduction");
    rel=[...live].filter(j=>C[j].some(r=>C[s.j].includes(r)));
    ck(rel.every(j=>H.has(j)&&!F.has(j)),"all original blockers");live.add(s.j);introduced.add(s.j);
   }
   ck(Array.isArray(s.released)&&new Set(s.released).size===s.released.length&&rel.length===s.released.length&&rel.every(j=>s.released.includes(j)),"release replay");
   for(const j of rel){live.delete(j);removed.add(j);}checks++;
  }
  ck(cover(out.W)&&out.W.every(j=>live.has(j))&&live.size===out.W.length,"forward endpoint replay");
  return {moves:checks,introduced:introduced.size,released:removed.size,rows:n};
 }

 return {solve,replay,component,admit,phaseBridge,externalDemands,witnessTrace,replayWitnessTrace};
}
module.exports={engine};

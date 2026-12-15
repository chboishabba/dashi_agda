"use strict";
// Original paid-row quotient and guarded refusal DAG. Depth-scoped proof transport.
function engine(){
 const bit=i=>1n<<BigInt(i),ids=function*(b){while(b){let k=b&-b;yield k.toString(2).length-1;b^=k;}},pop=b=>{let n=0;while(b){b&=b-1n;n++;}return n;},mask=a=>a.reduce((v,j)=>v|bit(j),0n),sub=(a,b)=>(a&~b)===0n,ck=(v,m)=>{if(!v)throw Error(m)};
 function source(C,n,X){
  ck(n>=3&&n%3===0&&X.length===n/3-1&&new Set(X).size===X.length,"incumbent");
  const M=C.map(c=>{ck(c.length===3&&new Set(c).size===3&&c.every(r=>Number.isInteger(r)&&r>=0&&r<n),"column");return mask(c)});
  const owner=Array(n).fill(-1),Xset=new Set(X),post=Array.from({length:n},()=>[]);let covered=0n;
  for(const j of X){ck(M[j]!==undefined&&!(covered&M[j]),"overlap");covered|=M[j];for(const r of C[j])owner[r]=j;}
  for(let j=0;j<C.length;j++)if(!Xset.has(j))for(const r of C[j])post[r].push(j);
  return {C,n,X,M,owner,post,holes:(bit(n)-1n)^covered,release:C.map(c=>mask(c.map(r=>owner[r]).filter(j=>j>=0)))};
 }


 // Given the child requirements, minimize additional paid-row blockers
 // for this original pivot's hit branches. Exact subset DP for <=16
 // uncovered payers; greedy valid cover otherwise. No proof is weakened
 // without explicitly replacing the hit certificates.
 function minimizeHits(P,M,steps,base,T,enabled=true){
  const hits=steps.filter(e=>e.kind==="hit");let old=base;
  for(const e of hits)old|=bit(e.row);
  if(!enabled||!hits.length)return old;
  const left=hits.filter(e=>!(M[e.j]&base)),coverage=new Map();
  for(let i=0;i<left.length;i++)for(const r of ids(M[left[i].j]&P)){
   coverage.set(r,(coverage.get(r)||0n)|bit(i));
  }
  const goal=bit(left.length)-1n;let chosen=0n,covered=0n;
  if(left.length<=16){
   const states=new Map([[0n,0n]]);
   for(const [r,cover] of coverage){
    for(const [s,a] of [...states]){
     T.hitDP++;const q=s|cover,b=a|bit(r),prior=states.get(q);
     if(prior===undefined||pop(b)<pop(prior))states.set(q,b);
    }
   }
   chosen=states.get(goal);ck(chosen!==undefined,"hit cover");
  }else{
   while(covered!==goal){
    let best=-1,weight=0;
    for(const [r,v] of coverage){T.hitDP++;const k=pop(v&~covered);if(k>weight){best=r;weight=k;}}
    ck(best>=0,"greedy hit cover");chosen|=bit(best);covered|=coverage.get(best);
   }
  }
  const avail=base|chosen;let result=base;
  for(const e of hits){const b=M[e.j]&P&avail;ck(b,"replacement hit");e.row=[...ids(b&-b)][0];result|=bit(e.row);}
  T.hitRowsSaved+=pop(old)-pop(result);return result;
 }

 // Backward edge: solve the entire residual original exact-cover carrier,
 // including still-retainable incumbent columns, from the paid row set.
 // Failed branches produce a signed row guard independent of the prefix tiling.
 function backward(C,n,P,cap,priority=[],minimize=true){
  const M=C.map(mask),post=Array.from({length:n},()=>[]),all=bit(n)-1n,pr=new Set(priority);
  for(let j=0;j<C.length;j++)for(const r of C[j])post[r].push(j);
  const proofs=[],T={nodes:0,scans:0,edges:0,hitDP:0,hitRowsSaved:0};let open=false;
  function go(Q){
   if(T.nodes>=cap){open=true;return {kind:"unknown"};}
   T.nodes++;
   const U=all&~Q;if(!U)return {kind:"witness",K:[]};
   let r=-1,choices=null;
   for(const a of ids(U)){
    const p=[];for(const j of post[a]){T.scans++;if(!(M[j]&Q))p.push(j);}
    if(choices===null||p.length<choices.length){r=a;choices=p;}if(!p.length)break;
   }
   const selected=new Map();
   choices.sort((a,b)=>Number(!pr.has(a))-Number(!pr.has(b))||a-b);
   for(const j of choices){
    const z=go(Q|M[j]);if(z.kind==="unknown")return z;
    if(z.kind==="witness")return {kind:"witness",K:[j,...z.K]};
    const g=proofs[z.id],pos=BigInt("0x"+g.pos),neg=BigInt("0x"+g.neg);
    if(sub(pos,Q)&&!(neg&Q))return z;
    selected.set(j,z.id);
   }
   let pos=0n,neg=bit(r);const steps=[];
   for(const j of post[r]){
    if(M[j]&Q){const b=(M[j]&Q)&-(M[j]&Q);pos|=b;steps.push({j,kind:"hit",row:[...ids(b)][0]});}
    else{const id=selected.get(j),g=proofs[id];ck(g,"backward child");const a=BigInt("0x"+g.pos),b=BigInt("0x"+g.neg);ck(!(b&M[j]),"backward negative");pos|=a&~M[j];neg|=b;steps.push({j,kind:"child",id});}
   }
   let base=0n;for(const e of steps)if(e.kind==="child")base|=BigInt("0x"+proofs[e.id].pos)&~M[e.j];
   pos=minimizeHits(Q,M,steps,base,T,minimize);
   ck(sub(pos,Q)&&!(neg&Q),"backward guard");const id=proofs.length;T.edges+=steps.length;proofs.push({r,steps,pos:pos.toString(16),neg:neg.toString(16)});return {kind:"refused",id};
  }
  const result=go(P);return {result,proofs,T};
 }
 // Independent set-based replay of the backward original-row obstruction.
 function replayBackward(C,n,out){
  const S=C.map(c=>new Set(c)),post=Array.from({length:n},(_,r)=>C.flatMap((c,j)=>c.includes(r)?[j]:[]));
  const add=(a,b)=>{for(const x of b)a.add(x)},dis=(a,b)=>[...a].every(x=>!b.has(x)),same=(a,b)=>a.size===b.size&&[...a].every(x=>b.has(x)),parse=s=>new Set(ids(BigInt("0x"+s)));
  const G=[];let edges=0;
  for(const q of out.proofs){
   ck(Number.isInteger(q.r)&&q.r>=0&&q.r<n,"backward pivot");const pos=new Set(),neg=new Set([q.r]),choices=new Set(post[q.r]);
   for(const e of q.steps){
    ck(choices.delete(e.j),"backward payer");edges++;
    if(e.kind==="hit"){ck(S[e.j].has(e.row),"backward blocker");pos.add(e.row);}
    else{ck(e.kind==="child"&&Number.isInteger(e.id)&&e.id>=0&&e.id<G.length,"backward DAG");const g=G[e.id];ck(dis(g.neg,S[e.j]),"backward disjoint");add(pos,[...g.pos].filter(r=>!S[e.j].has(r)));add(neg,g.neg);}
   }
   ck(!choices.size&&dis(pos,neg)&&same(pos,parse(q.pos))&&same(neg,parse(q.neg)),"backward guard identity");G.push({pos,neg});
  }
  ck(out.result.kind==="refused"&&Number.isInteger(out.result.id)&&G[out.result.id],"backward root");return {g:G[out.result.id],guards:G.length,edges};
 }

 function solve(C,n,X,R,opts={}){
  const s=source(C,n,X),depth=opts.depth??n/3,cap=opts.nodes??100000,mode=opts.mode??"guard",scan=opts.scan??24;
  ck(Number.isInteger(depth)&&depth>=0&&depth<=n/3,"depth");
  const Rset=new Set(R),proofs=[],exact=new Map(),buckets=Array.from({length:n},()=>[]),anchors=Array.from({length:n+1},()=>[]);
  const T={nodes:0,choices:0,proofEdges:0,guards:0,exactHits:0,guardHits:0,guardChecks:0,guardWords:0,maxDepth:0,cap,depth,imported:0,importEdges:0,eligibleImported:0,importHits:0,backjumps:0,meetCalls:0,meetNodes:0,meetScans:0,meetEdges:0,meetRefusals:0,meetWitnesses:0,hitDP:0,hitRowsSaved:0,meetHitDP:0,meetHitRowsSaved:0,weldCalls:0,weldNodes:0,weldRefusals:0,weldWitnesses:0,weldCuts:0,weldChecks:0,weldScans:0,weldQuotientHits:0,weldComponentSplits:0,weldSeparatorCuts:0,weldSeparatorProfiles:0,weldComponentScans:0,weldComponentIncidences:0,weldSeparatorChecks:0,weldSeparatorJoins:0,weldSeparatorSupportChecks:0,weldQuotientChecks:0,weldLocalReplays:0,weldQuotientReplays:0,weldDemandChecks:0,weldDemandCrossings:0,weldDemandWork:0,weldDemandRowChecks:0,weldDemandProofs:0,weldHallWork:0,weldHallCharts:0,weldHallDeficits:0,weldHallWitnesses:0,weldHallArcScans:0,weldPhaseWork:0,weldPhasePairs:0,weldPhaseCount:0,weldPhaseProjections:0,weldPhaseRefusals:0,weldPhaseWitnesses:0,weldModularWork:0,weldModularPivots:0,weldModularEvenPivots:0,weldModularRefusals:0,weldModularWitnesses:0,weldModularCaps:0,weldPhaseExactNodes:0,weldPhaseExactBranches:0,weldPhaseExactResolutions:0,weldPhaseExactLearned:0,weldPhaseExactReuse:0,weldPhaseExactProofNodes:0,weldPhasePartialDemands:0,weldPhasePartialAliases:0,weldPhasePartialExportWork:0,weldPhasePartialProofNodes:0,weldPhaseExternalDemands:0,weldPhaseExternalUnits:0,weldPhaseExternalConflicts:0,weldPhaseExternalProofs:0,weldPhasePremiseScans:0};
  const seed=opts.seed??369,hash=j=>Math.imul((j+1)^seed,0x9e3779b1)>>>0;
  function index(r,entry){
   if(mode==="guard")buckets[r].push(entry);
   if(mode==="anchor"){
    const a=[...ids(entry.pos)];a.sort((i,j)=>s.post[i].length-s.post[j].length||i-j);
    anchors[a.length?a[0]:n].push(entry);
   }
  }
  if(opts.inventory){
   const v=replay(C,n,X,{status:"UNKNOWN",result:{kind:"unknown"},proofs:opts.inventory,T:{depth}},opts.endpointWeld);
   T.imported=v.guards;T.importEdges=v.edges;
   for(const p of opts.inventory){
    const id=proofs.length;proofs.push(p);
    if(p.limit<depth)continue;
    T.eligibleImported++;
    const entry={id,pos:BigInt("0x"+p.pos),neg:BigInt("0x"+p.neg),rel:BigInt("0x"+p.rel),limit:p.limit};
    if(mode!=="none"&&p.state!==undefined)exact.set(BigInt("0x"+p.state),entry);
    index(p.r,entry);
   }
  }
  // Fixed validated prefix: new mixed proofs can refer only to this earlier
  // inventory. The outer DAG checker verifies it once, before replaying the
  // conditioned endpoint proof, without recursively rechecking all ancestors.
  const WELD=opts.endpointWeld,prior=proofs.slice(),priorCount=prior.length;
  const facade=prefix=>({replay:(c,m,x,o)=>{
   ck(c===C&&m===n&&x===X&&o.proofs===prefix&&o.status==="UNKNOWN","validated prefix identity");
   return {guards:prefix.length,edges:0};
  }});
  function store(P,r,steps,g){
   ck(!(g.pos&g.neg),"guard clash");const id=proofs.length;
   proofs.push({r,steps,pos:g.pos.toString(16),neg:g.neg.toString(16),rel:g.rel.toString(16),limit:g.limit,state:P.toString(16)});
   T.guards++;T.guardWords+=pop(g.pos)+pop(g.neg)+pop(g.rel);T.proofEdges+=steps.length;
   const entry={id,...g};if(mode!=="none")exact.set(P,entry);index(r,entry);
   return {kind:"refused",id};
  }
  function visit(U,P,D,Y){
   if(T.nodes>=cap)return {kind:"unknown"};
   T.nodes++;T.maxDepth=Math.max(T.maxDepth,Y.length);
   if(!U){const W=X.filter(j=>!(D&bit(j))).concat(Y);ck(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n,"witness");return {kind:"witness",W,Y:Y.slice()};}
   const hit=exact.get(P);if(hit){T.exactHits++;if(hit.id<T.imported)T.importHits++;return {kind:"refused",id:hit.id};}
   if(mode==="guard"||mode==="anchor")for(const r of mode==="guard"?ids(U):[n,...ids(P)]){
    const b=mode==="guard"?buckets[r]:anchors[r];for(let k=b.length-1;k>=0&&k>=b.length-scan;k--){
     const g=b[k];T.guardChecks++;
     if(g.limit>=depth&&sub(g.pos,P)&&!(g.neg&P)&&sub(g.rel,D)){T.guardHits++;if(g.id<T.imported)T.importHits++;return {kind:"refused",id:g.id};}
    }
   }
   // The backward endpoint consumes the retained forward inventory itself.
   // A complete conditioned endpoint refusal transfers to any exterior
   // tiling of the same paid rows, by the exact residual equivalence.
   const we=opts.weldEvery??0,wt=opts.weldTotal??0;
   if(WELD&&depth===n/3&&we>0&&Y.length>=(opts.weldMin??1)&&Y.length%we===0&&T.weldNodes<wt&&T.weldCalls<(opts.weldCalls??Infinity)){
    T.weldCalls++;
    const q=WELD.solve(C,n,X,prior,facade(prior),{pins:Y,nodes:Math.min(opts.weldCap??64,wt-T.weldNodes),escape:true,escapeOnly:true,escapeSplit:true,escapeLimit:opts.weldLimit??32,preferIncumbent:true,quotient:opts.weldQuotient===true,factor:opts.weldFactor===true,separator:opts.weldSeparator===true,separatorWidth:opts.weldSeparatorWidth??1,separatorMaxRows:opts.weldSeparatorMaxRows??42,separatorCandidates:opts.weldSeparatorCandidates??8,separatorTries:opts.weldSeparatorTries??12,guardLimit:opts.weldDemandGuards??128,crossLimit:opts.weldDemandCrossLimit??256,work:opts.weldDemandWork,hallCharts:opts.weldHallCharts??0,hallWork:opts.weldHallWork??100000,phase:opts.weldPhase===true,phaseWidth:opts.weldPhaseWidth??12,phaseWork:opts.weldPhaseWork??300000,phaseExact:opts.weldPhaseExact===true,phaseNodes:opts.weldPhaseNodes??opts.weldCap??1000,phaseProofLimit:opts.weldPhaseProofLimit??150000,phaseLearnScan:opts.weldPhaseLearnScan??32,phaseSeed:opts.weldPhaseSeed??369,phaseRetainCubes:opts.weldPhaseRetainCubes===true,phaseCubeLimit:opts.weldPhaseCubeLimit??16,phaseCubeProofLimit:opts.weldPhaseCubeProofLimit??2000,phaseCubeCandidates:opts.weldPhaseCubeCandidates??64,phaseCubeExportWork:opts.weldPhaseCubeExportWork??200000,phaseUseDemands:opts.weldPhaseUseDemands===true,phaseDemandLimit:opts.weldPhaseDemandLimit??64,modular:opts.weldModular===true,moduli:opts.weldModuli??[2,4,8],modularWork:opts.weldModularWork??1000000});
    T.weldNodes+=q.T.nodes;for(const key of ["ExactNodes","ExactBranches","ExactResolutions","ExactLearned","ExactReuse","ExactProofNodes","PartialDemands","PartialAliases","PartialExportWork","PartialProofNodes","ExternalDemands","ExternalUnits","ExternalConflicts","ExternalProofs","PremiseScans"])T["weldPhase"+key]+=q.T["phase"+key]||0;T.weldModularWork+=q.T.modularWork||0;T.weldModularPivots+=q.T.modularPivots||0;T.weldModularEvenPivots+=q.T.modularEvenPivots||0;T.weldModularRefusals+=q.T.modularRefusals||0;T.weldModularWitnesses+=q.T.modularWitnesses||0;T.weldModularCaps+=q.T.modularCaps||0;T.weldPhaseWork+=q.T.phaseWork||0;T.weldPhasePairs+=q.T.phasePairs||0;T.weldPhaseCount+=q.T.phaseCount||0;T.weldPhaseProjections+=q.T.phaseProjections||0;T.weldPhaseRefusals+=q.T.phaseRefusals||0;T.weldPhaseWitnesses+=q.T.phaseWitnesses||0;T.weldHallWork+=q.T.hallWork||0;T.weldHallCharts+=q.T.hallCharts||0;T.weldHallDeficits+=q.T.hallDeficits||0;T.weldHallWitnesses+=q.T.hallWitnesses||0;T.weldHallArcScans+=q.T.hallArcScans||0;T.weldDemandChecks+=q.T.crossChecks||0;T.weldDemandWork+=q.T.work||0;T.weldDemandRowChecks+=q.T.guardRowChecks||0;T.weldDemandProofs+=q.demand?q.demand.learned.length:0;T.weldQuotientHits+=q.T.quotientHits||0;T.weldComponentSplits+=q.T.componentSplits||0;T.weldSeparatorCuts+=q.T.separatorCuts||0;T.weldSeparatorProfiles+=q.T.separatorProfiles||0;T.weldComponentScans+=q.T.componentScans||0;T.weldComponentIncidences+=q.T.componentIncidences||0;T.weldSeparatorChecks+=q.T.separatorChecks||0;T.weldSeparatorJoins+=q.T.separatorJoins||0;T.weldSeparatorSupportChecks+=q.T.separatorSupportChecks||0;T.weldQuotientChecks+=q.T.quotientChecks||0;T.weldScans+=q.T.escapeScans+q.T.escapeSupportChecks+q.T.escapeRowChecks;
    const v=WELD.replay(C,n,X,prior,facade(prior),q);T.weldCuts+=v.cuts;T.weldChecks+=v.checks;T.weldLocalReplays+=v.componentReplays||0;T.weldQuotientReplays+=v.quotientReplays||0;
    if(q.status==="WITNESS"){
     let p=q.proof;while(p.kind==="branch"||p.kind==="escape-split")p=p.children.at(-1).proof;
     const W=p.W,ext=W.filter(j=>!X.includes(j));ck(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n,"weld witness");T.weldWitnesses++;return {kind:"witness",W,Y:ext};
    }
    if(q.status==="REFUSED"){
     const id=proofs.length,pos=v.crossing?BigInt("0x"+v.crossing.pos):P,neg=v.crossing?BigInt("0x"+v.crossing.neg):(bit(n)-1n)^P,r=[...ids(neg)][0],entry={id,pos,neg,rel:0n,limit:n/3};
     ck(sub(pos,P)&&!(neg&P),"weld crossing carrier");
     proofs.push({kind:"welded",scope:v.crossing?"crossing":"exact",r,steps:[],pos:pos.toString(16),neg:neg.toString(16),rel:"0",limit:n/3,state:P.toString(16),baseCount:priorCount,endpoint:q});
     T.guards++;T.guardWords+=pop(pos)+pop(neg);T.weldRefusals++;if(v.crossing)T.weldDemandCrossings++;
     if(mode!=="none")exact.set(P,entry);index(r,entry);return {kind:"refused",id};
    }
   }
   // Only an independently replayable full backward refusal or original
   // full cover can cross this interface; capped backward work is not a cut.
   const interval=opts.meetEvery??0,meetCap=opts.meetCap??0,total=opts.meetTotal??0;
   if(depth===n/3&&interval>0&&Y.length>=(opts.meetMin??1)&&Y.length%interval===0&&T.meetNodes<total){
    T.meetCalls++;const q=backward(C,n,P,Math.min(meetCap,total-T.meetNodes),R,opts.minimize!==false);
    T.meetNodes+=q.T.nodes;T.meetScans+=q.T.scans;T.meetEdges+=q.T.edges;T.meetHitDP+=q.T.hitDP;T.meetHitRowsSaved+=q.T.hitRowsSaved;
    if(q.result.kind==="witness"){
     const W=Y.concat(q.result.K),ext=W.filter(j=>!X.includes(j));ck(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n,"meet witness");T.meetWitnesses++;return {kind:"witness",W,Y:ext};
    }
    if(q.result.kind==="refused"){
     const v=replayBackward(C,n,q),g=q.proofs[q.result.id],pos=BigInt("0x"+g.pos),neg=BigInt("0x"+g.neg);
     ck(sub(pos,P)&&!(neg&P),"meet carrier");const id=proofs.length,r=g.r;
     const entry={id,pos,neg,rel:0n,limit:n/3};
     proofs.push({kind:"endpoint",r,steps:[],pos:g.pos,neg:g.neg,rel:"0",limit:n/3,state:P.toString(16),endpoint:q});
     T.guards++;T.guardWords+=pop(pos)+pop(neg);T.meetRefusals++;
     if(mode!=="none")exact.set(P,entry);index(r,entry);return {kind:"refused",id};
    }
   }
   let pivot=-1,choices=null;
   for(const r of ids(U)){
    const p=[];for(const j of s.post[r]){T.choices++;if(!(s.M[j]&P)&&pop(D|s.release[j])+1<=depth)p.push(j);}
    if(choices===null||p.length<choices.length){pivot=r;choices=p;}
    if(choices.length===0)break;
   }
   const selected=new Map(),ordered=choices.map(j=>{
    const d=s.release[j]&~D;let rows=0n;for(const k of ids(d))rows|=s.M[k];
    return {j,d,next:(U|rows)&~(P|s.M[j]),rank:opts.preferR?Number(!Rset.has(j)):0};
   }).sort((a,b)=>pop(a.d)-pop(b.d)||pop(a.next)-pop(b.next)||a.rank-b.rank||hash(a.j)-hash(b.j));
   for(const q of ordered){
    const out=visit(q.next,P|s.M[q.j],D|q.d,Y.concat(q.j));
    if(out.kind!=="refused")return out;
    // A child guard may already refute the parent without using the
    // chosen payment. Then the complete child derivation is a parent proof.
    if(opts.backjump!==false){
     const g=proofs[out.id],pos=BigInt("0x"+g.pos),neg=BigInt("0x"+g.neg),rel=BigInt("0x"+g.rel);
     if(g.limit>=depth&&sub(pos,P)&&!(neg&P)&&sub(rel,D)){
      T.backjumps++;
      if(mode!=="none")exact.set(P,{id:out.id,pos,neg,rel,limit:g.limit});
      return out;
     }
    }
    selected.set(q.j,out.id);
   }
   let pos=0n,neg=bit(pivot),rel=s.owner[pivot]<0?0n:bit(s.owner[pivot]),limit=n/3;const steps=[];
   for(const j of s.post[pivot]){
    if(s.M[j]&P){const h=(s.M[j]&P)&-(s.M[j]&P);pos|=h;steps.push({j,kind:"hit",row:[...ids(h)][0]});}
    else if(pop(D|s.release[j])+1>depth){
     let guard=0n,count=pop(s.release[j]);
     for(const k of ids(D&~s.release[j])){if(count>=depth)break;guard|=bit(k);count++;}
     ck(count>=depth,"depth guard");limit=Math.min(limit,count);rel|=guard;steps.push({j,kind:"depth",owners:[...ids(guard)]});
    }else{
     const id=selected.get(j);ck(id!==undefined,"missing child");
     const g=proofs[id],p=BigInt("0x"+g.pos),q=BigInt("0x"+g.neg),d=BigInt("0x"+g.rel);
     ck(!(q&s.M[j]),"child negative");pos|=p&~s.M[j];neg|=q;rel|=d&~s.release[j];limit=Math.min(limit,g.limit);steps.push({j,kind:"child",id});
    }
   }
   let base=0n;for(const e of steps)if(e.kind==="child")base|=BigInt("0x"+proofs[e.id].pos)&~s.M[e.j];
   pos=minimizeHits(P,s.M,steps,base,T,opts.minimize!==false);
   ck(sub(pos,P)&&!(neg&P)&&sub(rel,D),"guard transport");
   return store(P,pivot,steps,{pos,neg,rel,limit});
  }
  const result=visit(s.holes,0n,0n,[]);
  return {status:result.kind==="witness"?"WITNESS":result.kind==="refused"?"REFUSED_AT_DEPTH":"UNKNOWN",result,proofs,T};
 }
 // Set-based checker verifies the guard derivation DAG without search or bitset operations.
 function replay(C,n,X,out,Weld){
  const depth=out.T.depth;ck(Number.isInteger(depth)&&depth>=0&&depth<=n/3,"depth");
  source(C,n,X);const S=C.map(c=>new Set(c)),owner=Array(n).fill(-1),inc=new Set(X);
  for(const j of X)for(const r of C[j])owner[r]=j;
  const release=C.map(c=>new Set(c.map(r=>owner[r]).filter(j=>j>=0))),post=Array.from({length:n},(_,r)=>C.flatMap((c,j)=>!inc.has(j)&&c.includes(r)?[j]:[]));
  const union=(a,b)=>{for(const x of b)a.add(x)},minus=(a,b)=>[...a].filter(x=>!b.has(x)),same=(a,b)=>a.size===b.size&&[...a].every(x=>b.has(x)),disjoint=(a,b)=>[...a].every(x=>!b.has(x));
  const parsed=h=>new Set(ids(BigInt("0x"+h))),G=[];let edges=0,nestedLocal=0,nestedQuotients=0;
  for(let i=0;i<out.proofs.length;i++){
   const p=out.proofs[i],r=p.r;ck(Number.isInteger(r)&&r>=0&&r<n,"pivot");
   if(p.kind==="welded"){
    const q=p.endpoint;
    const ordinary=()=>require("./check_pnp_bidi_endpoint_guard_weld_20261215.js");
    const receiver=q.demand?(Weld?.demandReceiver?Weld:typeof require==="function"?require("./check_pnp_bidi_global_payment_demands_20261215.js").engine(require("./check_pnp_bidi_watched_requirements_20261214.js"),ordinary(),require("./check_pnp_bidi_implicit_hall_payment_20261215.js"),require("./check_pnp_bidi_exact_phase_demand_20261215.js"),require("./check_pnp_bidi_prime_power_payment_20261215.js")):null):Weld||(typeof require==="function"?ordinary():null);
    ck(receiver&&Number.isInteger(p.baseCount)&&p.baseCount>=0&&p.baseCount<=i,"weld prior DAG");
    const prefix=out.proofs.slice(0,p.baseCount),P=parsed(p.state),neg=parsed(p.neg),pos=parsed(p.pos);
    ck(p.limit===n/3&&p.rel==="0"&&P.size%3===0&&[...P,...pos,...neg].every(r=>r>=0&&r<n)&&neg.has(r)&&[...pos].every(r=>P.has(r))&&disjoint(P,neg),"weld carrier");
    if(p.scope!=="crossing")ck(same(P,pos)&&P.size+neg.size===n,"weld exact carrier");
    if(q.demand)ck(Array.isArray(q.bank)&&q.bank.length===C.length&&new Set(q.bank).size===C.length&&q.bank.every(j=>Number.isInteger(j)&&j>=0&&j<C.length),"unrestricted demand bank");
    ck(q.status==="REFUSED"&&Array.isArray(q.pins)&&q.pins.every(j=>!inc.has(j)),"weld original pins");
    const paid=q.pins.flatMap(j=>C[j]);ck(paid.length===P.size&&same(new Set(paid),P),"weld paid rows");
    const v=receiver.replay(C,n,X,prefix,{replay:(c,m,x,o)=>{
     ck(c===C&&m===n&&x===X&&o.proofs===prefix&&o.status==="UNKNOWN","weld validated prefix");return {guards:prefix.length,edges:0};
    }},q);
    if(p.scope==="crossing")ck(v.crossing&&same(pos,parsed(v.crossing.pos))&&same(neg,parsed(v.crossing.neg)),"weld crossing proof");
    G.push({pos,neg,rel:new Set(),limit:n/3});edges+=v.checks+v.cuts;nestedLocal+=v.componentReplays||0;nestedQuotients+=v.quotientReplays||0;continue;
   }
   if(p.kind==="endpoint"){
    const v=replayBackward(C,n,p.endpoint),g=v.g,P=parsed(p.state);
    ck(p.limit===n/3&&p.rel==="0"&&same(g.pos,parsed(p.pos))&&same(g.neg,parsed(p.neg))&&p.endpoint.proofs[p.endpoint.result.id].r===r,"endpoint guard");
    ck([...P].every(r=>r>=0&&r<n)&&P.size%3===0&&[...g.pos].every(r=>P.has(r))&&disjoint(g.neg,P),"endpoint checkpoint");
    G.push({pos:g.pos,neg:g.neg,rel:new Set(),limit:n/3});edges+=v.edges;continue;
   }
   const pos=new Set(),neg=new Set([r]),rel=new Set(owner[r]<0?[]:[owner[r]]),choices=new Set(post[r]);let limit=n/3;
   for(const e of p.steps){
    ck(choices.delete(e.j),"branch coverage");edges++;
    if(e.kind==="hit"){ck(S[e.j].has(e.row),"hit original");pos.add(e.row);}
    else if(e.kind==="depth"){
     const a=new Set(e.owners);ck(a.size===e.owners.length&&[...a].every(j=>inc.has(j)),"depth owners");
     limit=Math.min(limit,new Set([...a,...release[e.j]]).size);union(rel,a);
    }else{
     ck(e.kind==="child"&&Number.isInteger(e.id)&&e.id>=0&&e.id<i,"DAG child");
     const g=G[e.id];ck(disjoint(g.neg,S[e.j]),"negative child");
     union(pos,minus(g.pos,S[e.j]));union(neg,g.neg);union(rel,minus(g.rel,release[e.j]));limit=Math.min(limit,g.limit);
    }
   }
   ck(!choices.size&&disjoint(pos,neg),"guard totality");
   ck(same(pos,parsed(p.pos))&&same(neg,parsed(p.neg))&&same(rel,parsed(p.rel))&&p.limit===limit,"guard identity");if(p.state!==undefined){const P=parsed(p.state),D=new Set([...P].map(r=>owner[r]).filter(j=>j>=0));ck([...P].every(r=>r>=0&&r<n)&&P.size%3===0&&[...pos].every(r=>P.has(r))&&disjoint(neg,P)&&[...rel].every(j=>D.has(j)),"checkpoint state guard");}G.push({pos,neg,rel,limit});
  }
  const a=out.result;
  if(out.status==="REFUSED_AT_DEPTH"){ck(a.kind==="refused"&&G[a.id]&&G[a.id].pos.size===0&&G[a.id].rel.size===0&&G[a.id].limit>=depth,"root guard");}
  else if(out.status==="WITNESS"){
   ck(a.kind==="witness"&&a.W.length===n/3&&new Set(a.W).size===a.W.length&&new Set(a.W.flatMap(j=>C[j])).size===n,"original witness");
   ck(a.Y.length<=depth&&a.Y.every(j=>!inc.has(j))&&new Set(a.Y).size===a.Y.length&&a.Y.every(j=>a.W.includes(j))&&a.W.every(j=>inc.has(j)||a.Y.includes(j)),"exchange depth");
  }else ck(out.status==="UNKNOWN"&&a.kind==="unknown","unknown");
  return {guards:G.length,edges,nestedLocal,nestedQuotients};
 }
 return {solve,replay,backward,replayBackward};
}
module.exports=engine();

"use strict";
// Source-global guard-to-payment demand bridge. Classical clause resolution; no uniform C1 claim.
function engine(W,ordinary=null,Hall=null,Phase=null,Modular=null){
 const ck=(x,m)=>{if(!x)throw Error(m)},bit=j=>1n<<BigInt(j),mask=a=>a.reduce((v,j)=>v|bit(j),0n),ids=function*(b){while(b){const t=b&-b;yield t.toString(2).length-1;b^=t;}},pop=b=>{let n=0;while(b){b&=b-1n;n++;}return n;},hex=x=>BigInt("0x"+x);
 function supports(C,X,g){
  const inc=new Set(X),neg=new Set(ids(hex(g.neg))),eligible=C.map((_,j)=>j).filter(j=>(g.kind==="endpoint"||g.kind==="welded"||!inc.has(j))&&C[j].every(r=>!neg.has(r)));
  return [...[...ids(hex(g.pos))].map(r=>eligible.filter(j=>C[j].includes(r))),...[...ids(hex(g.rel))].map(o=>eligible.filter(j=>C[j].some(r=>C[o].includes(r))))];
 }
 // Legacy inventories were grouped by owner. Mixed phase/watched
 // acquisition retains a single admission order for dependency replay.
 function proofOrder(d){
  const expected=(d.phase||[]).map(a=>a.ref).concat(d.learned.map(a=>a.ref)),order=d.order??expected;
  ck(Array.isArray(order)&&order.length===expected.length&&new Set(order).size===order.length,"proof order coverage");
  let p=0,w=0;
  for(const ref of order){if(ref==="p:"+p&&p<(d.phase||[]).length)p++;else if(ref==="d:"+w&&w<d.learned.length)w++;else throw Error("mixed proof order");}
  ck(p===(d.phase||[]).length&&w===d.learned.length,"proof order totals");return order;
 }
 function session(C,n,X,inventory,F,resume=null){
  F.replay(C,n,X,{status:"UNKNOWN",result:{kind:"unknown"},proofs:inventory,T:{depth:n/3}});
  const G=W.geometry(n,C),P=W.base(G),guards=[],hall=[],phase=[],modular=[],learned=[],order=[],known=new Set(P.D.values()),canonical=new Map([...P.D].map(([ref,e])=>[e,ref]));
  // Restore only completed proof nodes, independently checked against
  // the original incidence and the fixed forward guard inventory.
  if(resume){
   ck(resume.status==="UNKNOWN"&&resume.demand.root===null,"checkpoint status");
   replay(C,n,X,inventory,F,resume);
   for(const a of resume.demand.guards){
    let E=0n;const S=supports(C,X,inventory[a.guard]);
    for(let t=0;t<S.length;t++)E|=G.post[a.rows[t]]&~mask(S[t]);
    P.D.set(a.ref,E);guards.push(a);known.add(E);canonical.set(E,a.ref);
   }
   for(const a of resume.demand.hall||[]){const E=mask(Hall.demand(C,n,a));P.D.set(a.ref,E);hall.push(a);known.add(E);canonical.set(E,a.ref);}
   for(const a of resume.demand.modular||[]){ck(Modular,"modular receiver");const E=mask(Modular.verify(C,n,a.cert));P.D.set(a.ref,E);modular.push(a);known.add(E);canonical.set(E,a.ref);}
   for(const ref of proofOrder(resume.demand)){
    let E;
    if(ref.startsWith("p:")){const a=resume.demand.phase[phase.length];ck(Phase,"phase receiver");E=mask(Phase.verify(C,n,a.cert,k=>{ck(P.D.has(k),"earlier phase premise");return [...ids(P.D.get(k))];}));P.D.set(a.ref,E);phase.push(a);}
    else{const a=resume.demand.learned[learned.length];E=W.add(G,P,a.ref,a.base,a.branches);learned.push(a);}
    order.push(ref);known.add(E);canonical.set(E,ref);
   }
  }
  let specs=null;
  // A global demand must hit at least one column. If every one of its
  // columns crosses P, no exact cover can contain a tiling of P.
  function cross(E,P){
   let pos=0n,neg=0n;const pairs=[];
   for(const j of ids(E)){
    const a=G.mask[j]&P,b=G.mask[j]&~P;if(!a||!b)return null;
    const choose=(m,old)=>[...ids((m&old)||m)][0],p=choose(a,pos),q=choose(b,neg);
    pos|=bit(p);neg|=bit(q);pairs.push({j,p,q});
   }
   if(!neg){const r=[...ids((bit(n)-1n)&~P)][0];if(r===undefined)return null;neg=bit(r);}
   return {pos:pos.toString(16),neg:neg.toString(16),pairs};
  }
  function solve(opts={}){
   const pins=opts.pins||[],bank=opts.bank||C.map((_,j)=>j),st={pins,bank},v=G.carrier(st).V;
   const T={guardCandidates:0,supportChoices:0,guardRowChecks:0,guardDemands:0,guardDuplicates:0,guardWidthSum:0,retainedBefore:learned.length,crossChecks:0,crossHits:0,learnedAliases:0};
   // Bound source-global demand compilation separately from watched search.
   if(!specs)specs=inventory.flatMap((g,k)=>g.limit>=n/3?[{k,S:supports(C,X,g)}]:[]).filter(a=>a.S.every(s=>s.length)).sort((a,b)=>a.S.length-b.S.length||a.k-b.k);
   for(const {k,S} of specs.slice(0,opts.guardLimit??128)){
    T.guardCandidates++;let E=0n;const rows=[];
    for(const a of S){
     T.supportChoices++;const b=mask(a),candidate=new Set(a.flatMap(j=>C[j]));let best=-1,score=null;
     for(const r of candidate){
      const d=G.post[r]&~b,q=E|d,key=[pop(q&v),pop(q),r];T.guardRowChecks++;
      if(!score||key[0]<score[0]||key[0]===score[0]&&(key[1]<score[1]||key[1]===score[1]&&key[2]<score[2])){best=r;score=key;}
     }
     ck(best>=0,"guard payer");rows.push(best);E|=G.post[best]&~b;
    }
    if(known.has(E)){T.guardDuplicates++;continue;}
    const ref="g:"+guards.length;guards.push({ref,guard:k,rows});P.D.set(ref,E);known.add(E);canonical.set(E,ref);T.guardDemands++;T.guardWidthSum+=pop(E);
   }
   let hz=null,hroot=null;
   if(Hall&&(opts.hallCharts??0)>0&&(opts.nodes??10000)>0&&(opts.work??1)>0){
    hz=Hall.acquire(C,n,pins,bank,{charts:opts.hallCharts,work:opts.hallWork??100000});
    if(hz.status==="REFUSED"){
     for(const cert of hz.certs){
      const E=mask(Hall.demand(C,n,cert));ck(!(E&v),"Hall root scope");
      if(!canonical.has(E)){const ref="h:"+hall.length;hall.push({ref,...cert});P.D.set(ref,E);known.add(E);canonical.set(E,ref);}
      hroot={ref:canonical.get(E),exterior:[...ids(E)]};
     }
    }
   }
   let pz=null;
   if(Phase&&opts.phase===true&&!hroot&&hz?.status!=="WITNESS"&&(opts.nodes??10000)>0&&(opts.work??1)>0){
    let premises=[];
    if(opts.phaseUseDemands===true&&opts.phaseExact===true){
     // Demand-first admission: fewest available original payers, then
     // total support. Base row clauses already appear as exact equations.
     const candidate=[];T.phasePremiseScans=0;
     for(const [ref,E] of P.D){if(ref.startsWith("row:"))continue;T.phasePremiseScans++;candidate.push({ref,E,live:pop(E&v),width:pop(E)});}
     candidate.sort((a,b)=>a.live-b.live||a.width-b.width||a.ref.localeCompare(b.ref));
     premises=candidate.slice(0,opts.phaseDemandLimit??64).map(a=>({ref:a.ref,columns:[...ids(a.E)]}));
    }
    pz=Phase.acquire(C,n,pins,bank,{width:opts.phaseWidth??12,work:opts.phaseWork??300000,exact:opts.phaseExact===true,nodes:opts.phaseNodes??opts.nodes??10000,proofLimit:opts.phaseProofLimit??150000,learnScan:opts.phaseLearnScan??32,seed:opts.phaseSeed??369,retainCubes:opts.phaseRetainCubes===true,cubeLimit:opts.phaseCubeLimit??16,cubeProofLimit:opts.phaseCubeProofLimit??2000,cubeCandidates:opts.phaseCubeCandidates??64,cubeExportWork:opts.phaseCubeExportWork??200000,demands:premises,prioritizeDependent:opts.phasePrioritizeDependent===true});
    T.phasePartialDemands=0;T.phasePartialAliases=0;T.phasePartialSubsumed=0;T.phasePartialSubsumptionChecks=0;T.phasePartialDependencyAdmissions=0;
    for(const cert of pz.partial||[]){
     const E=mask(Phase.verify(C,n,cert,k=>{ck(P.D.has(k),"earlier phase premise");return [...ids(P.D.get(k))];}));
     if(canonical.has(E)){T.phasePartialAliases++;if(!(E&v))hroot={ref:canonical.get(E),exterior:[...ids(E)]};continue;}
     if(opts.phasePartialSubsumption===true){
      let prior=null;const cap=opts.phaseSubsumptionLimit??20000;
      for(const [ref,Q] of P.D){if(T.phasePartialSubsumptionChecks>=cap)break;T.phasePartialSubsumptionChecks++;if(!(Q&~E)){prior={ref,E:Q};break;}}
      if(prior){T.phasePartialSubsumed++;if(!(prior.E&v))hroot={ref:prior.ref,exterior:[...ids(prior.E)]};continue;}
     }
     const ref="p:"+phase.length;phase.push({ref,cert});order.push(ref);P.D.set(ref,E);known.add(E);canonical.set(E,ref);T.phasePartialDemands++;
     if(cert.proof?.some(p=>p.kind==="demand"))T.phasePartialDependencyAdmissions++;
     if(!(E&v))hroot={ref,exterior:[...ids(E)]};
    }
    if(pz.status==="REFUSED"){
     const E=mask(Phase.verify(C,n,pz.cert,k=>{ck(P.D.has(k),"earlier phase premise");return [...ids(P.D.get(k))];}));ck(!(E&v),"phase root scope");
     if(!canonical.has(E)){const ref="p:"+phase.length;phase.push({ref,cert:pz.cert});order.push(ref);P.D.set(ref,E);known.add(E);canonical.set(E,ref);}
     hroot={ref:canonical.get(E),exterior:[...ids(E)]};
    }
   }
   let mz=null;
   if(Modular&&opts.modular===true&&!hroot&&hz?.status!=="WITNESS"&&pz?.status!=="WITNESS"&&(opts.nodes??10000)>0&&(opts.work??1)>0){
    mz=Modular.acquire(C,n,pins,bank,{moduli:opts.moduli??[2,4,8],work:opts.modularWork??1000000});
    if(mz.status==="REFUSED"){
     const E=mask(Modular.verify(C,n,mz.cert));ck(!(E&v),"modular root scope");
     if(!canonical.has(E)){const ref="m:"+modular.length;modular.push({ref,cert:mz.cert});P.D.set(ref,E);known.add(E);canonical.set(E,ref);}
     hroot={ref:canonical.get(E),exterior:[...ids(E)]};
    }
   }
   T.modularWork=mz?.T.work??0;T.modularPivots=mz?.T.pivots??0;T.modularEvenPivots=mz?.T.evenPivots??0;T.modularRefusals=Number(mz?.status==="REFUSED");T.modularWitnesses=Number(mz?.status==="WITNESS");T.modularCaps=Number(mz?.reason==="cap");
   T.phasePartialDependentCandidates=pz?.T.partialDependentCandidates??0;T.phasePartialDependentExported=pz?.T.partialDependentExported??0;T.phasePartialExportCap=pz?.T.partialExportCap??0;T.phaseExternalDemands=pz?.T.externalDemands??0;T.phaseExternalUnits=pz?.T.externalUnits??0;T.phaseExternalConflicts=pz?.T.externalConflicts??0;T.phaseExternalProofs=pz?.T.externalProofs??0;T.phasePartialExportWork=pz?.T.partialExportWork??0;T.phasePartialProofNodes=pz?.T.partialProofNodes??0;T.phaseExactNodes=pz?.T.exactNodes??0;T.phaseExactBranches=pz?.T.exactBranches??0;T.phaseExactLearned=pz?.T.exactLearned??0;T.phaseExactReuse=pz?.T.exactReuse??0;T.phaseExactResolutions=pz?.T.exactResolutions??0;T.phaseExactProofNodes=pz?.T.exactProofNodes??0;T.phaseExactUnits=pz?.T.exactUnits??0;T.phaseWork=pz?.T.work??0;T.phasePairs=pz?.T.pairRows??0;T.phaseCount=pz?.T.phaseCount??0;T.phaseProjections=pz?.T.projections??0;T.phaseRefusals=Number(pz?.status==="REFUSED");T.phaseWitnesses=Number(pz?.status==="WITNESS");
   T.hallWork=hz?.T.work??0;T.hallCharts=hz?.T.charts??0;T.hallDeficits=hz?.T.deficits??0;T.hallWitnesses=Number(hz?.status==="WITNESS");T.hallArcScans=hz?.T.arcScans??0;
   W.dedup(P);
   const paid=pins.reduce((a,j)=>a|G.mask[j],0n);
   // Cross-source-state reuse is checked before a new conditioned search.
   // The cap bounds the number of clause candidates, not their bit cost.
   let hit=null;
   if(!hroot&&hz?.status!=="WITNESS"&&pz?.status!=="WITNESS"&&mz?.status!=="WITNESS"&&(opts.nodes??10000)>0&&(opts.work??1)>0&&opts.cross!==false){
    const candidates=P.unique.slice().sort((a,b)=>pop(a.e)-pop(b.e));
    for(const a of candidates.slice(0,opts.crossLimit??256)){
     T.crossChecks++;const q=cross(a.e,paid);if(q){hit={...q,ref:a.ref,exterior:[...ids(a.e)]};T.crossHits++;break;}
    }
   }
   const z=mz?.status==="WITNESS"?{status:"WITNESS",chosen:mz.W,completed:[],T:{nodes:1,work:0}}:pz?.status==="WITNESS"?{status:"WITNESS",chosen:pz.W,completed:[],T:{nodes:1,work:0}}:hz?.status==="WITNESS"?{status:"WITNESS",chosen:hz.W,completed:[],T:{nodes:1,work:0}}:hroot?{status:"CORE",...hroot,completed:[],T:{nodes:1,work:0}}:hit?{status:"CORE",ref:hit.ref,exterior:hit.exterior,completed:[],T:{nodes:1,work:0,watchHits:0,setupChecks:0,proofNodes:0}}:W.run(G,P,st,opts.work??Math.max(0,(opts.nodes??10000)*1500),{nodeLimit:opts.nodes??10000,retainCompleted:true,width:opts.width??12,watchLimit:opts.watchLimit??2048,extraLimit:opts.extraLimit??96,learnLimit:opts.learnLimit??10000,reverse:opts.reverse??false});
   const aliases=new Map(),rename=r=>{if(!r.startsWith("w:"))return r;const a=aliases.get(r);ck(a,"local proof order");return a;};
   for(const p of z.completed||[]){
    const a={ref:"d:"+learned.length,base:rename(p.base),branches:p.branches.map(b=>({j:b.j,ref:rename(b.ref)}))};
    const E=W.add(G,P,a.ref,a.base,a.branches);
    if(canonical.has(E)){aliases.set(p.ref,canonical.get(E));P.D.delete(a.ref);T.learnedAliases++;}
    else{learned.push(a);order.push(a.ref);known.add(E);canonical.set(E,a.ref);aliases.set(p.ref,a.ref);}
   }
   const status=z.status==="CORE"?"REFUSED":z.status;
   const crossing=status==="REFUSED"?(hit||cross(P.D.get(rename(z.ref)),paid)):null;
   const out={status,pins:pins.slice(),bank:bank.slice(),proof:status==="WITNESS"?{kind:"witness",W:z.chosen}:{kind:"demand"},demand:{guards:guards.slice(),hall:hall.slice(),phase:phase.slice(),modular:modular.slice(),learned:learned.slice(),order:order.slice(),root:z.ref===undefined?null:rename(z.ref),exterior:z.exterior??null},crossing,T:{...z.T,...T,retainedAfter:learned.length,escapeScans:0,escapeSupportChecks:0,escapeRowChecks:0}};
   return out;
  }
  function checkpoint(){return {status:"UNKNOWN",pins:[],bank:C.map((_,j)=>j),proof:{kind:"demand"},demand:{guards:guards.slice(),hall:hall.slice(),phase:phase.slice(),modular:modular.slice(),learned:learned.slice(),order:order.slice(),root:null,exterior:null},crossing:null};}
  return {solve,checkpoint};
 }
 function replay(C,n,X,inventory,F,out){
  if(!out.demand){ck(ordinary,"ordinary endpoint verifier");return ordinary.replay(C,n,X,inventory,F,out);}
  F.replay(C,n,X,{status:"UNKNOWN",result:{kind:"unknown"},proofs:inventory,T:{depth:n/3}});
  const post=Array.from({length:n},(_,r)=>new Set(C.flatMap((c,j)=>c.includes(r)?[j]:[]))),D=new Map(post.map((s,r)=>["row:"+r,s]));
  const same=(a,b)=>a.size===b.size&&[...a].every(j=>b.has(j)),conflict=(j,k)=>C[j].some(r=>C[k].includes(r));
  const valid=j=>Number.isInteger(j)&&j>=0&&j<C.length;
  const bank=new Set(out.bank),pins=new Set(out.pins),paid=new Set();ck(bank.size===out.bank.length&&pins.size===out.pins.length&&[...bank].every(valid),"bank");
  for(const j of pins){ck(bank.has(j)&&C[j].every(r=>!paid.has(r)),"pins");for(const r of C[j])paid.add(r);}
  let checks=0,incidences=0;
  const get=r=>{const d=D.get(r);ck(d,"unknown proof reference");return d};
  for(let i=0;i<out.demand.guards.length;i++){
   const a=out.demand.guards[i],g=inventory[a.guard];ck(a.ref==="g:"+i&&g&&g.limit>=n/3,"guard proof");
   const S=supports(C,X,g).map(x=>new Set(x));ck(a.rows.length===S.length,"all supports");
   const E=new Set();
   for(let t=0;t<S.length;t++){
    const r=a.rows[t];ck(Number.isInteger(r)&&r>=0&&r<n,"original payer row");
    for(const j of post[r]){incidences++;if(!S[t].has(j))E.add(j);}
   }
   D.set(a.ref,E);checks++;
  }
  for(let i=0;i<(out.demand.hall||[]).length;i++){
   const a=out.demand.hall[i],L=new Set(a.S),R=new Set(a.T);
   ck(a.ref==="h:"+i&&L.size===a.S.length&&R.size===a.T.length&&[...L,...R].every(r=>Number.isInteger(r)&&r>=0&&r<n)&&[...L].every(r=>!R.has(r))&&2*L.size>R.size,"Hall signed charge");
   const E=new Set();for(let j=0;j<C.length;j++){let w=0;for(const r of C[j]){incidences++;w+=L.has(r)?2:R.has(r)?-1:0;}if(w>0)E.add(j);}
   D.set(a.ref,E);checks++;
  }
  for(let i=0;i<(out.demand.modular||[]).length;i++){
   const a=out.demand.modular[i],{modulus:M,lambda:L}=a.cert;
   ck(a.ref==="m:"+i&&Number.isInteger(M)&&M>=2&&M<=256&&L.length===n&&L.every(x=>Number.isInteger(x)&&x>=0&&x<M)&&L.reduce((s,x)=>(s+x)%M,0)!==0,"modular charge proof");
   const E=new Set();for(let j=0;j<C.length;j++){let w=0;for(const r of C[j]){w=(w+L[r])%M;incidences++;}if(w)E.add(j);}D.set(a.ref,E);checks++;
  }
  let pi=0,di=0;
  for(const ref of proofOrder(out.demand)){
   if(ref.startsWith("p:")){
    const a=out.demand.phase[pi++];ck(a.ref===ref&&Phase,"phase proof receiver");
    const E=new Set(Phase.verify(C,n,a.cert,k=>[...get(k)]));D.set(ref,E);checks++;
    incidences+=C.reduce((s,a)=>s+a.length,0);
   }else{
    const a=out.demand.learned[di++];ck(a.ref===ref,"learned order");const base=get(a.base),E=new Set(base),seen=new Set();
    for(const b of a.branches){
     const H=get(b.ref);ck(valid(b.j)&&base.has(b.j)&&E.has(b.j)&&!seen.has(b.j)&&!H.has(b.j),"original discharge");
     seen.add(b.j);E.delete(b.j);for(const j of H){incidences++;if(!conflict(j,b.j))E.add(j);}
    }
    D.set(ref,E);checks++;
   }
  }
  if(out.status==="REFUSED"){
   const E=get(out.demand.root),V=new Set([...pins,...[...bank].filter(j=>C[j].every(r=>!paid.has(r)))]);
   ck(Array.isArray(out.demand.exterior)&&out.demand.exterior.length===E.size&&same(E,new Set(out.demand.exterior))&&[...E].every(j=>!V.has(j)),"root demand");
  }else if(out.status==="WITNESS"){
   const W=out.proof.W;ck(Array.isArray(W)&&W.length===n/3&&new Set(W).size===W.length&&W.every(j=>bank.has(j))&&[...pins].every(j=>W.includes(j))&&new Set(W.flatMap(j=>C[j])).size===n,"original witness");
  }else ck(out.status==="UNKNOWN"&&out.demand.root===null,"unknown");
  let crossing=null;
  if(out.crossing){
   ck(out.status==="REFUSED","cross status");
   const E=get(out.demand.root),q=out.crossing,pos=new Set(),neg=new Set(),seen=new Set();
   for(const a of q.pairs){
    ck(E.has(a.j)&&!seen.has(a.j)&&C[a.j].includes(a.p)&&C[a.j].includes(a.q)&&paid.has(a.p)&&!paid.has(a.q),"cross original row");
    seen.add(a.j);pos.add(a.p);neg.add(a.q);
   }
   ck(same(seen,E),"cross demand coverage");
   if(!neg.size){const a=[...ids(hex(q.neg))];ck(a.length===1&&a[0]<n&&!paid.has(a[0]),"empty demand scope");neg.add(a[0]);}
   ck(same(pos,new Set(ids(hex(q.pos))))&&same(neg,new Set(ids(hex(q.neg)))),"cross guard identity");
   crossing={pos:q.pos,neg:q.neg};checks+=q.pairs.length;
  }
  return {checks,cuts:0,incidences,clauses:D.size,crossing};
 }
 // A forward campaign uses one immutable earlier proof prefix. Keep the
 // positive demand bank across its different conditioned calls.
 let cached=null;
 function solve(C,n,X,inventory,F,opts={}){
  if(!cached||cached.C!==C||cached.X!==X||cached.inventory!==inventory){
   cached={C,X,inventory,S:session(C,n,X,inventory,F)};
  }
  return cached.S.solve(opts);
 }
 return {session,solve,replay,demandReceiver:true};
}
module.exports={engine};

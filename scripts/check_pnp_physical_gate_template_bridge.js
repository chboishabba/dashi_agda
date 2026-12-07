'use strict';
// Johl Brown / DASHI, agent-assisted. Reuse the original fixed gate producer,
// physical register compiler and exact Cook template producer. Prepared mode
// emits selector records from the physical q register, never from host data.
// State-disjoint dispatch represents a single finite tape transition table.
function compose(G,P){
 const go=(q,s,d=0)=>[q,s,d],bad=s=>go("FAULT",s);
 function delta(q,s){
  if(q.startsWith("g/")){
   const z=G.rules.get(q.slice(2)+"|"+s);
   if(!z)return bad(s);
   return go(z[0]==="DONE"?"scanO":["REJECT","FAULT"].includes(z[0])?z[0]:"g/"+z[0],z[1],z[2])
  }
  if(q.startsWith("p/")){
   const z=P.rules.get(q.slice(2)+"|"+s);
   if(!z)return bad(s);
   return go(["DONE","FAULT"].includes(z[0])?z[0]:"p/"+z[0],z[1],z[2])
  }
  switch(q){
   case "scanO":return s==="O"?go("scanZ",s,1):s==="_"||s==="Z"?bad(s):go(q,s,1);
   case "scanZ":return s==="Z"?go("backI","_",-1):s==="_"?bad(s):go(q,s,1);
   case "backI":return s==="P/I"?go("p/"+P.entry,s):s==="O"||s==="_"?bad(s):go(q,s,-1);
   default:return bad(s)
  }
 }
 return {entry:"g/"+G.entry,delta,controlStates:[...G.states.map(s=>"g/"+s),...P.states.map(s=>"p/"+s),"scanO","scanZ","backI"]}
}
function execute(G,P,input,cap=100000000){
 const C=compose(G,P),start=7,S=new Map([[start-1,"outside"],...G.frame(input).map((s,i)=>[start+i,s])]);
 let q=C.entry,h=start,t=0,extent=start,prepared=null,frameStart=null,phaseSteps={gate:0,bridge:0,template:0};
 while(!["DONE","REJECT","FAULT"].includes(q)&&t<cap){
  if(h<start)throw Error("prefix crossed");
  if(q==="p/"+P.entry&&frameStart===null){
   frameStart=h;prepared=[];
   for(let i=h;S.get(i)!==undefined&&S.get(i)!=="_";i++)prepared.push(S.get(i))
  }
  phaseSteps[q.startsWith("g/")?"gate":q.startsWith("p/")?"template":"bridge"]++;
  const z=C.delta(q,S.get(h)??"_");S.set(h,z[1]);q=z[0];h+=z[2];t++;extent=Math.max(extent,h)
 }
 if(S.get(start-1)!=="outside")throw Error("outside changed");
 let out=[];
 if(q==="DONE"){for(let i=h;i<=extent;i++){const s=S.get(i);if(s===undefined||s==="_")break;out.push(s)}}
 return {q,out,prepared,steps:t,extent:extent-start,phaseSteps,frameStart:frameStart===null?null:frameStart-start}
}
function campaign(V,J,G,A,P,T,K,Mix,Tab){
 const d=G.gateProgram(J.assembler,true,true),M=V.compiler(d.program,d.regs,d.io),C=P.producer(A.cookCNFLocal(),false);
 let cases=0,words=0,clauses=0,checks=0,maxSteps=0,maxExtent=0;
 const ck=(b,m)=>{if(!b)throw Error(m)};
 for(const [n,s,k,b,old] of [[1,0,0n,0,{gates:[],out:0}],[2,0,2n,1,{gates:[],out:1}],[1,1,1n,1,{gates:[[3,0,0]],out:1}]]){
  const z=execute(M,C,G.gateInput(n,s,k,b,old));
  ck(z.q==="DONE","gate->template "+JSON.stringify({n,s,q:z.q,steps:z.steps}));
  const B=new Mix.Work(100000000),Q=K.compileQuantifiedMerge(n,s,old,k,b,B),ids=Q.D.selectorInputs,split=z.prepared.indexOf("B");
  ck(split>=0&&z.prepared.at(-1)==="E","prepared boundaries");
  const F=Tab.parseCNF(z.prepared.slice(split+1,-1)),nv=Math.max(1,...F.flat().map(Math.abs));
  ck(JSON.stringify(z.prepared)===JSON.stringify(P.sourceFrame(F,ids,0n)),"physical source ABI");
  const W=K.mismatchCookTemplate({D:{F,selectorInputs:ids}},B);
  ck(JSON.stringify(z.out)===JSON.stringify(T.frame(W,0n)),"exact dense mismatch template");
  for(let seed=0n;seed<1n<<BigInt(ids.length);seed++)for(let addr=0n;addr<1n<<BigInt(n);addr++){
   const x=seed|(addr<<BigInt(ids.length));
   ck(Tab.propagation(F,x,ids.length+n,nv)===Mix.valid(Q.D.F,Q.D.extend(x).x),"original predicate");checks++
  }
  cases++;words+=W.bits.length;clauses+=F.length;maxSteps=Math.max(maxSteps,z.steps);maxExtent=Math.max(maxExtent,z.extent)
 }
 return {cases,words,clauses,checks,maxSteps,maxExtent,gateRules:M.rules.size,templateRules:C.rules.size}
}

 // §91 independent source meter for original prepared gate frame,
 // actual same-tape scan/erase/dispatch bridge and template entry.
 function bridgeMeterCampaign(V,J,G,A,P,Meter){
  const ck=(p,m)=>{if(!p)throw Error(m)};
  const d=G.gateProgram(J.assembler,true,true),M=V.compiler(d.program,d.regs,d.io),C=P.producer(A.cookCNFLocal(),false);
  let cases=[];
  for(const [n,s,k,b,old] of [[1,0,0n,0,{gates:[],out:0}],[2,0,2n,1,{gates:[],out:1}],[1,1,1n,1,{gates:[[3,0,0]],out:1}]]){
   let input=G.gateInput(n,s,k,b,old),want=Meter.sourceMeter(d,input),z=execute(M,C,input,100000000);
   ck(want.q==="DONE"&&z.q==="DONE","gate/template completion");
   let p=want.extent-want.out.length,bridge=2*want.extent-p+1;
   ck(z.phaseSteps.gate===want.steps&&z.phaseSteps.bridge===bridge&&z.frameStart===p,"exact bridge row and origin");
   ck(JSON.stringify(z.prepared)===JSON.stringify(want.out),"literal prepared frame, no host handoff");
   ck(Object.values(z.phaseSteps).reduce((a,b)=>a+b,0)===z.steps,"phase conservation");
   cases.push({n,s,gate:z.phaseSteps.gate,bridge:z.phaseSteps.bridge,template:z.phaseSteps.template,total:z.steps,frameStart:p,gateExtent:want.extent,prepared:want.out.length,extent:z.extent});
  }
  return {cases,steps:cases.reduce((a,b)=>a+b.total,0),bridgeSteps:cases.reduce((a,b)=>a+b.bridge,0)}
 }

module.exports={compose,execute,campaign,bridgeMeterCampaign};
if(require.main===module){const Mix=require("./check_pnp_mixed_source_certificate_20261129.js");console.log(JSON.stringify(campaign(require("./check_pnp_physical_selector_decode.js"),require("./check_pnp_physical_tableau_join.js"),require("./check_pnp_physical_gate_cnf.js"),require("./check_pnp_terminal_archive_compiler.js"),require("./check_pnp_physical_nested_template_producer.js"),require("./check_pnp_physical_mismatch_template.js"),require("./check_pnp_section103_full_circuit_hit_20261202.js")(Mix),Mix,require("./check_pnp_physical_clocked_tableau.js"))))}

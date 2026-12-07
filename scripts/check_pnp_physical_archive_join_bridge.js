'use strict';
// Johl Brown / DASHI agent-assisted. Fixed continuation of actual A and
// D producers, Cook template, clocked rejection tableau and shared-ID join.
// No host transfer of source, selector count, clock or CNF between stages.
// A's retained compact incumbent tail is checked by the downstream D owner.
function compose(A,D,DP,B,T,J,dregs,jregs){
 const Z="Q/end",M="Q/mark:",go=(q,s,d=0)=>[q,s,d],bad=s=>go("FAULT",s);
 const frame=r=>["H",...r.map(x=>"R/"+x),"I"];
 const actions=[],ids=new Map();
 // Fixed alphabet/recipes only. The finite control stores one symbol or
 // fixed header; it never stores a data-dependent string or coordinate.
 function emit(s,a,next){
  const key=JSON.stringify([a,next]);if(!ids.has(key)){ids.set(key,actions.length);actions.push({a,next})}
  return go("seek/"+ids.get(key),M+s,1)
 }
 const src=new Set(["u","e","0","1","G","A","R","N","o"]);
 const cnf=new Set(["C","+","-","u","v"]),aout=new Set([...cnf,"e"]);
 const terminal=new Set(["DONE","REJECT","FAULT"]);
 function delegate(P,p,q,s,next){
  const z=P.rules.get(q.slice(p.length+1)+"|"+s);if(!z)return bad(s);
  return go(z[0]==="DONE"?next:terminal.has(z[0])?z[0]:p+"/"+z[0],z[1],z[2])
 }
 function delta(q,s){
  const [p,i,j]=q.split("/"),n=(q,d=0)=>go(q,s,d),id=Number(i);
  if(p==="A")return delegate(A,p,q,s,"markA");
  if(p==="D"){
   const z=DP.delta(q.slice(2),s);return go(z[0]==="DONE"?"B/"+B.entry:terminal.has(z[0])?z[0]:"D/"+z[0],z[1],z[2])
  }
  if(p==="B")return delegate(B,p,q,s,"T/"+T.entry);
  if(p==="T")return delegate(T,p,q,s,"markT");
  if(p==="J")return delegate(J,p,q,s,"DONE");
  if(p==="seek")return s===Z?n("write/"+id+"/0"):n(q,1);
  if(p==="write"){const {a}=actions[id],k=Number(j);return k===a.length?go("back/"+id,Z,-1):go("write/"+id+"/"+(k+1),a[k],1)}
  if(p==="back")return s.startsWith(M)?go(actions[id].next,s.slice(M.length)):n(q,-1);
  switch(p){
   case "markA":return s==="H"?go("findAO","Q/AH",1):bad(s);
   case "findAO":return s==="O"?go("findAZ","Q/AO",1):s==="_"?bad(s):n(q,1);
   case "findAZ":return s==="Z"?go("aEnd","Q/AZ",1):s==="_"?bad(s):n(q,1);
   case "aEnd":return s==="_"?go("aHome",Z,-1):bad(s);
   case "aHome":return s==="Q/AH"?emit(s,frame(dregs),"findAI"):n(q,-1);
   case "findAI":return s==="I"?n("copyInput",1):n(q,1);
   case "copyInput":
    if(s==="Q/AO")return emit(s,["O","Z"],"dRetire");
    return s.startsWith("M")&&src.has(s.slice(1))?emit(s,[s.slice(1)],"inputNext"):bad(s);
   case "inputNext":return n("copyInput",1);
   case "dRetire":return s===Z?go("dHome","_",-1):n(q,1);
   case "dHome":return s==="H"?n("D/"+DP.entry):n(q,-1);
   case "markT":return s==="H"?go("findTO","Q/TH",1):bad(s);
   case "findTO":return s==="O"?go("findTZ","Q/TO",1):s==="_"?bad(s):n(q,1);
   case "findTZ":return s==="Z"?go("tEnd","Q/TZ",1):s==="_"?bad(s):n(q,1);
   case "tEnd":return s==="_"?go("joinHome",Z,-1):bad(s);
   case "joinHome":return s==="Q/AO"?emit(s,frame(jregs),"aOutNext"):s==="Q/AH"?bad(s):n(q,-1);
   case "aOutNext":return n("aOut",1);
   case "aOut":
    if(s==="Q/AZ")return emit(s,["X"],"seekTO");
    return aout.has(s)?emit(s,[s],"aOutNext"):bad(s);
   case "seekTO":return s==="Q/TO"?n("tOut",1):s===Z?bad(s):n(q,1);
   case "tOut":
    if(s==="Q/TZ")return emit(s,["O","Z"],"jRetire");
    return cnf.has(s)?emit(s,[s],"tOutNext"):bad(s);
   case "tOutNext":return n("tOut",1);
   case "jRetire":return s===Z?go("jHome","_",-1):n(q,1);
   case "jHome":return s==="H"?n("J/"+J.entry):n(q,-1);
   default:return bad(s)
  }
 }
 // Pre-enumerate the only data-dependent choices (one symbol from a fixed
 // alphabet) and fixed headers. No dynamic recipe creation at execution.
 for(const [a,next] of [[frame(dregs),"findAI"],[["O","Z"],"dRetire"],[frame(jregs),"aOutNext"],[["X"],"seekTO"],[["O","Z"],"jRetire"]])emit("_",a,next);
 for(const s of src)emit("_",[s],"inputNext");
 for(const s of aout)emit("_",[s],"aOutNext");
 for(const s of cnf)emit("_",[s],"tOutNext");
 const count=actions.length;
 const controlStates=[...A.states.map(s=>"A/"+s),...DP.controlStates.map(s=>"D/"+s),...B.states.map(s=>"B/"+s),...T.states.map(s=>"T/"+s),...J.states.map(s=>"J/"+s),"markA","findAO","findAZ","aEnd","aHome","findAI","copyInput","inputNext","dRetire","dHome","markT","findTO","findTZ","tEnd","joinHome","aOutNext","aOut","seekTO","tOut","tOutNext","jRetire","jHome",...actions.flatMap((r,i)=>["seek/"+i,"back/"+i,...Array.from({length:r.a.length+1},(_,j)=>"write/"+i+"/"+j)])];
 return {entry:"A/"+A.entry,controlStates,delta(q,s){let z=delta(q,s);if(actions.length!==count)throw Error("uncompiled recipe");return z},recipeCount:count}
}
function campaign(V,J,G,Tab,P,Arc,GB,CB,K,Mix){
 const ck=(b,m)=>{if(!b)throw Error(m)};
 const a=G.gateProgram(J.assembler,false,false,true),A=V.compiler(a.program,a.regs,a.io);
 const d=G.gateProgram(J.assembler,true,true),D=V.compiler(d.program,d.regs,d.io),DP=GB.compose(D,P.producer(Arc.cookCNFLocal(),false));
 const M={states:2,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:1,step(q,a){return q===0?[0,a,0]:null}};
 const td=Tab.tableauProgram(J.assembler,M),T=V.compiler(td.program,td.regs,td.io),B=CB.bridge(Arc.polynomialClockLocal(1,0),td.regs);
 const jd=J.joinProgram(),JM=V.compiler(jd.program,jd.regs,jd.io),C=compose(A,D,DP,B,T,JM,d.regs,jd.regs);
 let cases=0,checks=0,clauses=0,maxSteps=0,maxExtent=0;
 // Only diagnostic one-step clock; no claim of an actual SAT decider.
 for(const [n,s,k,b,old] of [[1,0,0n,0,{gates:[],out:0}]]){
  const start=7,S=new Map([[start-1,"outside"],...A.frame(G.gateInput(n,s,k,b,old)).map((s,i)=>[start+i,s])]);
  let q=C.entry,h=start,t=0,extent=start,joinInput=null;
  while(!["DONE","FAULT","REJECT"].includes(q)&&t<180000000){
   ck(h>=start,"prefix");
   if(q==="J/"+JM.entry&&joinInput===null){let i=h;while(S.get(i)!=="I")i++;joinInput=[];for(i++;S.get(i)!=="O";i++)joinInput.push(S.get(i))}
   const z=C.delta(q,S.get(h)??"_");S.set(h,z[1]);q=z[0];h+=z[2];t++;extent=Math.max(extent,h)
  }
  ck(q==="DONE","physical A/D tableau join "+JSON.stringify({q,h,t,extent,s:S.get(h)}));
  ck(S.get(start-1)==="outside","outside");
  let i=h;while(S.get(i)!=="O")i++;let out=[];for(i++;S.get(i)!=="Z";i++)out.push(S.get(i));
  let j=0;while(joinInput[j]==="u")j++;const nv=j;ck(joinInput[j++]==="e","nv");let qn=0;while(joinInput[j]==="u"){j++;qn++}ck(joinInput[j++]==="e","q");
  const split=joinInput.indexOf("X",j),AF=Tab.parseCNF(joinInput.slice(j,split)),TF=Tab.parseCNF(joinInput.slice(split+1));
  const BW=new Mix.Work(100000000),Q=K.compileQuantifiedMerge(n,s,old,k,b,BW);
  ck(qn===Q.A.inputs.length&&nv>=Math.max(...AF.flat().map(Math.abs)),"actual physical header");
  const F=AF.concat(TF.map(c=>c.map(l=>{let v=Math.abs(l),r=v===1?nv+1:v<=qn+1?v:nv+v-qn;return l<0?-r:r})));
  ck(JSON.stringify(out)===JSON.stringify(P.sourceFrame(F,Q.A.inputs,0n)),"literal shared-ID join");checks++;
  for(let seed=0n;seed<1n<<BigInt(qn);seed++){
   ck(Tab.propagation(AF,seed,qn,nv)===Mix.valid(Q.A.F,Q.A.extend(seed).x),"original A predicate");checks++;
  }
  cases++;clauses+=F.length;maxSteps=Math.max(maxSteps,t);maxExtent=Math.max(maxExtent,extent-start)
 }
 return {cases,checks,clauses,maxSteps,maxExtent,recipeCount:C.recipeCount}
}
module.exports={compose,campaign};
if(require.main===module){const Mix=require("./check_pnp_mixed_source_certificate_20261129.js");console.log(JSON.stringify(campaign(require("./check_pnp_physical_selector_decode.js"),require("./check_pnp_physical_tableau_join.js"),require("./check_pnp_physical_gate_cnf.js"),require("./check_pnp_physical_clocked_tableau.js"),require("./check_pnp_physical_nested_template_producer.js"),require("./check_pnp_terminal_archive_compiler.js"),require("./check_pnp_physical_gate_template_bridge.js"),require("./check_pnp_physical_template_clock_tableau_bridge.js"),require("./check_pnp_section103_full_circuit_hit_20261202.js")(Mix),Mix)))}

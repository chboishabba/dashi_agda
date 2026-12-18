'use strict';
// Johl Brown / DASHI agent-assisted. Physical WITNESS continuation to the
// existing circuit decoder and local scratch retirement. This is NOT yet
// the original moving archive recurrence. Publication is admitted only at
// DONE, never by interpreting UNKNOWN or a malformed receipt as false.
function retirement(){
 const go=(q,s,d=0)=>[q,s,d],bad=s=>go("FAULT",s),symbols=new Set(["G","A","R","N","u","e","o"]);
 return {entry:"seekO",controlStates:["seekO","seekLeft","init","source","read","append","return","finishLeft","clear","home",...[...symbols].map(s=>"copy/"+s)],delta(q,s){
  if(q.startsWith("copy/")){
   const v=q.slice(5);
   if(s==="Q/new")return go("append",v,1);
   if(s==="Q/inc"||s==="Q/AH")return bad(s);
   return go(q,s,-1)
  }
  switch(q){
   case "seekO":return s==="O"?go("seekLeft","Q/source",-1):s==="_"?bad(s):go(q,s,1);
   case "seekLeft":return s==="Q/AH"?go("init","Q/inc",1):go(q,s,-1);
   case "init":return s==="Q/source"?bad(s):go("source","Q/new",1);
   case "source":return s==="Q/source"?go("read",s,1):go(q,s,1);
   case "read":
    if(s==="Z")return go("finishLeft","Q/right",-1);
    return symbols.has(s)?go("copy/"+s,"Q/copied",-1):bad(s);
   case "append":return s==="Q/source"||s==="Q/copied"||s==="Q/right"?bad(s):go("return","Q/new",1);
   case "return":return s==="Q/copied"?go("read","_",1):go(q,s,1);
   case "finishLeft":return s==="Q/new"?go("clear","Q/incEnd",1):go(q,s,-1);
   case "clear":return s==="Q/right"?go("home","_",-1):go(q,"_",1);
   case "home":return s==="Q/inc"?go("DONE",s):go(q,s,-1);
   default:return bad(s)
  }
 }}
}
function compose(Q,B,D,R){
 const go=(q,s,d=0)=>[q,s,d],terms=new Set(["EMPTY","UNKNOWN","FAULT","REJECT"]);
 return {entry:"outer/"+Q.entry,controlStates:Q.controlStates&&R.controlStates?[...Q.controlStates.map(s=>"outer/"+s),...B.states.map(s=>"decodeBridge/"+s),...D.states.map(s=>"decode/"+s),...R.controlStates.map(s=>"retire/"+s)]:null,delta(q,s){
  if(q.startsWith("outer/")){
   const z=Q.delta(q.slice(6),s);
   return go(z[0]==="WITNESS"?"decodeBridge/"+B.entry:terms.has(z[0])?z[0]:"outer/"+z[0],z[1],z[2])
  }
  if(q.startsWith("decodeBridge/")){
   const z=B.rules.get(q.slice(13)+"|"+s);if(!z)return go("FAULT",s);
   return go(z[0]==="DECODE"?"decode/"+D.entry:terms.has(z[0])?z[0]:"decodeBridge/"+z[0],z[1],z[2])
  }
  if(q.startsWith("decode/")){
   const z=D.rules.get(q.slice(7)+"|"+s);if(!z)return go("FAULT",s);
   return go(z[0]==="DONE"?"retire/"+R.entry:terms.has(z[0])?z[0]:"decode/"+z[0],z[1],z[2])
  }
  if(q.startsWith("retire/")){
   const z=R.delta(q.slice(7),s);return go(z[0]==="DONE"||terms.has(z[0])?z[0]:"retire/"+z[0],z[1],z[2])
  }
  return go("FAULT",s)
 }}
}
function campaign(Base,G,V,J,Tab,P,Arc,GB,CB,Sel,Tem,Outer,Index,Decode,n=1){
 if(n!==1&&n!==2)throw Error('diagnostic n');
 const ck=(b,m)=>{if(!b)throw Error(m)};
 const a=G.gateProgram(J.assembler,false,false,true),A=V.compiler(a.program,a.regs,a.io);
 const d=G.gateProgram(J.assembler,true,true),D=V.compiler(d.program,d.regs,d.io),IP=P.producer(Arc.cookCNFLocal(),false),DP=GB.compose(D,IP);
 const inner={states:2,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:1,step(q,a){return q===0?[0,a,0]:null}};
 const td=Tab.tableauProgram(J.assembler,inner),T=V.compiler(td.program,td.regs,td.io),B=CB.bridge(Arc.polynomialClockLocal(1,0),td.regs);
 const jd=J.joinProgram(),JM=V.compiler(jd.program,jd.regs,jd.io),C=Base.compose(A,D,DP,B,T,JM,d.regs,jd.regs);
 const outer={states:2,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:1,step(q,a){return [1,a,0]}};
 const OP=P.producer(Arc.cookCNFLocal(),true),JP=GB.compose(JM,OP),TP=Tem.templateMachine(Arc.canonicalStandardCall(outer,1,0),0),S=Sel.selectorMachine(TP),Q=Outer.compose(C,JP,S);
 const dd=V.decoderProgram(),DC=V.compiler(dd.program,dd.regs,dd.io);
 const extra=[...A.tags,...D.tags,...T.tags,...JM.tags,...IP.tags,...OP.tags,...B.tags,...TP.tags,"Q/AH","Q/AO","Q/AZ","Q/TH","Q/TO","Q/TZ","Q/end"];
 const DB=Decode.bridge(DC,dd.regs,TP.tags.flatMap(s=>[s,...["-","U","T","D"].map(m=>s+"@"+m)]),true,extra);
 const F=compose(Q,DB,DC,retirement());
 let joinClock=null,decisionClock=null,decodeClock=null,decoderWord=null,templateEnd=null,selected=null,decisionCalls=0;
 const input=A.frame(G.gateInput(n,0,0n,0,{gates:[],out:0}));
 const result=Index.run(F,input,{cap:n===1?2000000000:20000000000,width:128,observe({q,h,t,T}){
  if(q==="outer/outer/scanO"&&joinClock===null)joinClock=t;
  if(/^outer\/sel\/ready[ANI]$/.test(q))decisionCalls++;
  if(q==="decodeBridge/start"&&decisionClock===null){decisionClock=t;selected=n===1?[]:T.snapshot(h-2,h-1)}
  if(q==="retire/seekO"&&decodeClock===null){decodeClock=t;let i=h;while(T.get(i)!=="O")i++;decoderWord=[];for(i++;T.get(i)!=="Z";i++)decoderWord.push(T.get(i));templateEnd=i}
 }});
 const {T:mem,...r}=result;
 ck(r.q==="DONE","whole local result "+JSON.stringify(r));
 if(n===1)ck(joinClock===102908474&&decisionClock===1652060094,"original clocks");
 ck(decisionCalls===(n===1?1:2),"actual selector calls");
 if(n===2)ck(JSON.stringify(selected)===JSON.stringify(["T/v1@D","T/v0"]),"actual zero-first selector");
 ck(JSON.stringify(decoderWord)===JSON.stringify(["o","e"]),"original zero gate circuit");
 ck(r.h===7&&JSON.stringify(mem.snapshot(7,10))===JSON.stringify(["Q/inc","o","e","Q/incEnd"]),"local incumbent publication");
 ck(mem.snapshot(11,r.extent).every(s=>s==="_"),"complete local scratch retirement");mem.audit();
 return {...r,joinClock,decisionClock,decodeClock,decoderWord,templateEnd,selected,decisionCalls,fixture:{n,s:0,k:0,b:0,selectors:n-1,innerClock:1,outerClock:1}}
}
module.exports={retirement,compose,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_physical_archive_join_bridge.js"),require("./check_pnp_physical_gate_cnf.js"),require("./check_pnp_physical_selector_decode.js"),require("./check_pnp_physical_tableau_join.js"),require("./check_pnp_physical_clocked_tableau.js"),require("./check_pnp_physical_nested_template_producer.js"),require("./check_pnp_terminal_archive_compiler.js"),require("./check_pnp_physical_gate_template_bridge.js"),require("./check_pnp_physical_template_clock_tableau_bridge.js"),require("./check_pnp_physical_guarded_selector.js"),require("./check_pnp_physical_mismatch_template.js"),require("./check_pnp_physical_archive_outer_bridge.js"),require("./check_pnp_physical_interval_tape.js"),require("./check_pnp_physical_selector_decode_bridge.js"),Number(process.argv[2]??1))));

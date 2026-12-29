'use strict';
// Johl Brown / DASHI agent-assisted. Whole compact source -> physical A/D,
// actual clocked tableau -> shared join -> guarded outer clocked decision.
// Fixed diagnostic inner and outer tables, not general SAT decisions.
function campaign(Base,G,V,J,Tab,P,Arc,GB,CB,Sel,Tem,Outer,Index){
 const ck=(b,m)=>{if(!b)throw Error(m)};
 const a=G.gateProgram(J.assembler,false,false,true),A=V.compiler(a.program,a.regs,a.io);
 const d=G.gateProgram(J.assembler,true,true),D=V.compiler(d.program,d.regs,d.io),DP=GB.compose(D,P.producer(Arc.cookCNFLocal(),false));
 const inner={states:2,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:1,step(q,a){return q===0?[0,a,0]:null}};
 const td=Tab.tableauProgram(J.assembler,inner),T=V.compiler(td.program,td.regs,td.io),B=CB.bridge(Arc.polynomialClockLocal(1,0),td.regs);
 const jd=J.joinProgram(),JM=V.compiler(jd.program,jd.regs,jd.io),C=Base.compose(A,D,DP,B,T,JM,d.regs,jd.regs);
 const outer={states:2,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:1,step(q,a){return [1,a,0]}};
 const JP=GB.compose(JM,P.producer(Arc.cookCNFLocal(),true)),S=Sel.selectorMachine(Tem.templateMachine(Arc.canonicalStandardCall(outer,1,0),0)),Q=Outer.compose(C,JP,S);
 let joined=null,W=null,home=null,end=null,baseClock=null,templateClock=null,calls=0;
 const input=A.frame(G.gateInput(1,0,0n,0,{gates:[],out:0}));
 const result=Index.run(Q,input,{cap:2000000000,width:128,observe({q,h,t,T}){
  if(q==="outer/scanO"&&baseClock===null)baseClock=t;
  if(q==="outer/p/start"&&joined===null){
   joined=[];for(let i=h;T.get(i)!=="_";i++)joined.push(T.get(i));
   const b=joined.indexOf("B");ck(b>=0&&joined.at(-1)==="E","joined boundary");
   const F=Tab.parseCNF(joined.slice(b+1,-1));ck(F.length===93,"93 actual joined clauses");
   W=Sel.outerTemplate({F,selectors:[]});
  }
  if(q==="mark/start"&&home===null){const frame=Tem.frame(W,0n);ck(frame.every((v,i)=>T.get(h+i)===v),"actual outer template");home=h;end=h+frame.length-1;templateClock=t}
  if(/^sel\/ready[ANI]$/.test(q))calls++;
 }});
 const {T:mem,...r}=result;
 ck(r.q==="WITNESS"&&calls===1&&r.h===home+1,"full chain "+JSON.stringify(r));
 ck(baseClock===102908474,"original expanded join clock");
 ck(mem.snapshot(end+1,r.extent).every(s=>s==="_"),"call scratch retired");
 mem.audit();
 return {...r,baseClock,templateClock,calls,joinedClauses:93,wordBits:W.bits.length,fixture:{n:1,s:0,k:0,b:0,selectors:0,innerClock:1,outerClock:1}}
}
module.exports={campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_physical_archive_join_bridge.js"),require("./check_pnp_physical_gate_cnf.js"),require("./check_pnp_physical_selector_decode.js"),require("./check_pnp_physical_tableau_join.js"),require("./check_pnp_physical_clocked_tableau.js"),require("./check_pnp_physical_nested_template_producer.js"),require("./check_pnp_terminal_archive_compiler.js"),require("./check_pnp_physical_gate_template_bridge.js"),require("./check_pnp_physical_template_clock_tableau_bridge.js"),require("./check_pnp_physical_guarded_selector.js"),require("./check_pnp_physical_mismatch_template.js"),require("./check_pnp_physical_archive_outer_bridge.js"),require("./check_pnp_physical_interval_tape.js"))));

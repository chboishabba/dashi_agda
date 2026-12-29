'use strict';
// Johl Brown / DASHI agent-assisted. Compose retained physical join and
// guarded outer template/call. C is the existing full archive join machine
// or a join-only fixture with identical DONE-at-H continuation.
// Blaze #1560 wide_affine_transfer.hpp inspires exact logical clock/reopen;
// this tape adapter uses homogeneous identity scans, not valuation transfer.
function compose(C,JP,S){
 const go=(q,s,d=0)=>[q,s,d],bad=s=>go("FAULT",s),terms=new Set(["WITNESS","EMPTY","UNKNOWN","FAULT","REJECT"]);
 const plain=s=>s.endsWith("@-")?s.slice(0,-2):s,tag=s=>/@[-UTD]$/.test(s)?s:s+"@-";
 function delta(q,s){
  if(q.startsWith("base/")){
   const z=C.delta(q.slice(5),s);return go(z[0]==="DONE"?"outer/scanO":terms.has(z[0])?z[0]:"base/"+z[0],z[1],z[2])
  }
  if(q.startsWith("outer/")){
   const z=JP.delta(q.slice(6),s);return go(z[0]==="DONE"?"mark/start":terms.has(z[0])?z[0]:"outer/"+z[0],z[1],z[2])
  }
  if(q.startsWith("sel/")){
   const z=S.rules.get(q.slice(4)+"|"+tag(s));if(!z)return bad(s);
   return go(terms.has(z[0])?z[0]:"sel/"+z[0],plain(z[1]),z[2])
  }
  switch(q){
   case "mark/start":return s==="T/I"?go("mark/e",s,1):bad(s);
   case "mark/e":return s==="T/v0"?go("mark/b","T/v0@U",1):s==="T/E"?go("mark/back",s,-1):bad(s);
   case "mark/b":return s==="T/v0"?go("mark/e",s,1):bad(s);
   case "mark/back":return s==="T/I"?go("sel/"+S.entry,s):s==="T/v0"||s==="T/v0@U"?go(q,s,-1):bad(s);
   default:return bad(s)
  }
 }
 return {entry:"base/"+C.entry,delta,controlStates:C.controlStates&&JP.controlStates&&S.controlStates?[...C.controlStates.map(s=>"base/"+s),...JP.controlStates.map(s=>"outer/"+s),...S.controlStates.map(s=>"sel/"+s),"mark/start","mark/e","mark/b","mark/back"]:null}
}
// Each inspected cell has the same read symbol and original deterministic
// identity self-loop. Logical cost remains k, not one; inspections charged.
function scan(delta,tape,q,h,start,left,transition=null){
 if(left<1||h<start)return null;
 const s=tape[h]??"_",z=transition??delta(q,s);
 if(z[0]!==q||z[1]!==s||![-1,1].includes(z[2])||h+z[2]<start)return null;
 const d=z[2];let k=1;
 while(k<left&&h+d*(k+1)>=start&&(tape[h+d*k]??"_")===s)k++;
 return {q,s,h,d,k}
}
function reopen(c,k){if(!Number.isSafeInteger(k)||k<0||k>c.k)return null;return {q:c.q,h:c.h+c.d*k}}
function certify(delta,tape,c,start,left){
 if(!c||!Number.isSafeInteger(c.k)||c.k<1||c.k>left||![-1,1].includes(c.d)||c.h<start||c.h+c.d*c.k<start)return false;
 const z=delta(c.q,c.s);if(z[0]!==c.q||z[1]!==c.s||z[2]!==c.d)return false;
 for(let k=0;k<c.k;k++)if((tape[c.h+c.d*k]??"_")!==c.s)return false;
 return true
}
function execute(Q,input,expected,terminal,contract,cap=30000000){
 const ck=(b,m)=>{if(!b)throw Error(m)},start=7,tape=[];tape[start-1]="outside";
 input.forEach((s,i)=>tape[start+i]=s);
 let q=Q.entry,h=start,t=0,dispatch=0,scans=0,scanCells=0,extent=start,home=null,end=null,calls=0;
 const terms=new Set(["WITNESS","EMPTY","UNKNOWN","FAULT","REJECT"]);
 while(!terms.has(q)&&t<cap){
  ck(h>=start,"prefix");
  if(q==="mark/start"&&home===null){const frame=expected;ck(frame.every((v,i)=>tape[h+i]===v),"outer template");home=h;end=h+frame.length-1}
  if(/^sel\/ready[ANI]$/.test(q))calls++;
  const z=Q.delta(q,tape[h]??"_");dispatch++;
  let c=contract?scan(Q.delta,tape,q,h,start,cap-t,z):null;
  if(c&&c.k>1){scans++;scanCells+=c.k;h=reopen(c,c.k).h;t+=c.k}
  else{tape[h]=z[1];q=z[0];h+=z[2];t++}
  extent=Math.max(extent,h)
 }
 ck(q===terminal,"outer terminal "+JSON.stringify({q,h,t,home,calls}));ck(home!==null&&tape[start-1]==="outside","retained source");
 ck(tape.slice(end+1).every(s=>s===undefined||s==="_"),"call scratch retired");
 return {q,h,t,dispatch,scans,scanCells,extent,calls,tape:Array.from({length:extent+1},(_,i)=>tape[i]??"_")}
}
function campaign(V,J,P,A,GB,Sel,T,K,Mix){
 const ck=(b,m)=>{if(!b)throw Error(m)},jd=J.joinProgram(),JM=V.compiler(jd.program,jd.regs,jd.io);
 const C={entry:JM.entry,delta:(q,s)=>JM.rules.get(q+"|"+s)??["FAULT",s,0]},JP=GB.compose(JM,P.producer(A.cookCNFLocal(),true));
 let cases=0,calls=0,bits=0,logical=0,dispatch=0,scanCells=0,segments=0,reopens=0,refusals=0;
 for(const [n,mode] of [[1,"WITNESS"],[2,"WITNESS"],[1,"EMPTY"],[1,"UNKNOWN"]]){
  const B=new Mix.Work(100000000),Q=K.compileQuantifiedMerge(n,0,{gates:[],out:0},0n,0,B),Z=K.compileStandardNestedOuter(Q,{step(q,a){return [0,a,0]}},2,3,0,{blank:2,zero:0,one:1,initial:0,accept:1},B);
  const M={states:2,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:1,step(q,a){return mode==="UNKNOWN"?null:[mode==="WITNESS"?1:0,a,0]}};
  const S=Sel.selectorMachine(T.templateMachine(A.canonicalStandardCall(M,1,0),0)),F=compose(C,JP,S),W=Sel.outerTemplate(Z),input=JM.frame(J.input(Q.A,Z.tableau));
  // Full physical join, outer producer, selector and actual finite-table
  // clocked call; prepared A/tableau, synthetic decision outcomes.
  const x=execute(F,input,T.frame(W,0n),mode,false),y=execute(F,input,T.frame(W,0n),mode,true);
  ck(x.q===y.q&&x.h===y.h&&x.t===y.t&&x.calls===y.calls&&JSON.stringify(x.tape)===JSON.stringify(y.tape),"contracted exact physical replay");
  ck(y.calls===(mode==="WITNESS"?Z.selectors.length+1:1),"receipt count");
  cases++;calls+=y.calls;bits+=W.bits.length;logical+=y.t;dispatch+=y.dispatch;scanCells+=y.scanCells;segments+=y.scans
 }
 const delta=(q,s)=>s==="u"?[q,s,1]:["stop",s,0],tape=["outside","u","u","u","e"],c=scan(delta,tape,"q",1,1,20);
 ck(c.k===3&&certify(delta,tape,c,1,20),"scan certificate");
 for(let k=0;k<=3;k++){ck(reopen(c,k).h===1+k,"point");reopens++}
 for(const bad of [{...c,k:4},{...c,d:-1},{...c,s:"e"},{...c,h:0}]){ck(!certify(delta,tape,bad,1,20),"tamper");refusals++}
 ck(!certify(delta,tape,c,1,2)&&reopen(c,4)===null,"budget");refusals+=2;
 return {cases,calls,bits,logical,dispatch,scanCells,segments,reopens,refusals}
}
module.exports={compose,scan,certify,reopen,execute,campaign};
if(require.main===module){const Mix=require("./check_pnp_mixed_source_certificate_20261129.js");console.log(JSON.stringify(campaign(require("./check_pnp_physical_selector_decode.js"),require("./check_pnp_physical_tableau_join.js"),require("./check_pnp_physical_nested_template_producer.js"),require("./check_pnp_terminal_archive_compiler.js"),require("./check_pnp_physical_gate_template_bridge.js"),require("./check_pnp_physical_guarded_selector.js"),require("./check_pnp_physical_mismatch_template.js"),require("./check_pnp_section103_full_circuit_hit_20261202.js")(Mix),Mix)))}

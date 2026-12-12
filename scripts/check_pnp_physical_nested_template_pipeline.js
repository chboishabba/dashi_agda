'use strict';
// Johl Brown / DASHI agent-assisted. Same-tape physical template production,
// materialization, clocked calls and selector driver. Synthetic decision table;
// prepared original CNF/selector source, not full nested tableau production.
function compose(P,C,outer){
 const R=new Map(),out=(s,m="-")=>s+"@"+m;
 for(const [key,z] of P.rules){const i=key.indexOf("|"),q=key.slice(0,i),s=key.slice(i+1);R.set("p/"+q+"|"+out(s),[z[0]==="DONE"?(outer?"mark/start":"c/"+C.entry):z[0]==="FAULT"?"FAULT":"p/"+z[0],out(z[1]),z[2]])}
 for(const [key,z] of C.rules){const i=key.indexOf("|"),q=key.slice(0,i),s=key.slice(i+1),end=/^(ready[ANI]|WITNESS|EMPTY|UNKNOWN|FAULT)$/.test(z[0]); // ready receipts must remain internal in outer driver.
  const terminal=outer?/^(WITNESS|EMPTY|UNKNOWN|FAULT)$/.test(z[0]):end;
  R.set("c/"+q+"|"+(outer?s:out(s)),[terminal?z[0]:"c/"+z[0],outer?z[1]:out(z[1]),z[2]])}
 if(outer){
  R.set("mark/start|T/I@-",["mark/e","T/I@-",1]);
  R.set("mark/e|T/v0@-",["mark/b","T/v0@U",1]);
  R.set("mark/b|T/v0@-",["mark/e","T/v0@-",1]);
  R.set("mark/e|T/E@-",["mark/back","T/E@-",-1]);
  for(const s of ["T/v0@-","T/v0@U"])R.set("mark/back|"+s,["mark/back",s,-1]);
  R.set("mark/back|T/I@-",["c/"+C.entry,"T/I@-",0])
 }
 return {entry:"p/"+P.entry,rules:R}
}
function campaign(archive,K,Mix,T,G,P){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 const M={states:2,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:1,step(q,a){return[1,a,0]}}, C=archive.canonicalStandardCall(M,1,0),E=archive.cookCNFLocal();
 let fixtures=0,inner=0,outer=0,maxSteps=0,maxRules=0,actualWords=0;
 function test(F,selectors,seed,W,mode){
  const base=P.producer(E,mode),call=T.templateMachine(C,0),driver=mode?G.selectorMachine(call):call,table=compose(base,driver,mode);
  const src=P.sourceFrame(F,selectors,seed),want=T.frame(W,mode?0n:seed),start=11,S=new Map([[start-1,"outside"],...src.map((v,i)=>[start+i,v+"@-"])]);
  let q=table.entry,h=start,t=0,home=null,end=null,materialized=false,observed=0;
  while(!["readyA","readyN","readyI","WITNESS","EMPTY","UNKNOWN","FAULT"].includes(q)){
   ck(h>=start&&t<50000000,"composed cap "+q);
   if(home===null&&(q==="mark/start"||q==="c/"+call.entry)){home=h;end=h+want.length-1;ck(want.every((v,i)=>S.get(h+i)===v+"@-"),"producer direct frame");materialized=true}
   if(q==="c/call/tagBits"&&h===end+2){observed++;actualWords++}
   const z=table.rules.get(q+"|"+(S.get(h)??"_@-"));ck(z,"composed table "+q+" "+h+" "+S.get(h));S.set(h,z[1]);q=z[0];h+=z[2];t++
  }
  ck(materialized&&S.get(start-1)==="outside"&&[...S].every(([p,s])=>p<=end||s==="_@-"),"composed reset");
  if(mode){ck(q==="WITNESS"&&observed===selectors.length+1,"outer driver ready");
   for(let i=0;i<selectors.length;i++)ck(S.get(home+1+2*i)==="T/v1@D"&&S.get(home+2+2*i)==="T/v0@-","fixed zero-first controls");outer++
  }else{ck(q==="readyA"&&observed===1&&h===home,"inner receipt");inner++}
  fixtures++;maxSteps=Math.max(maxSteps,t);maxRules=Math.max(maxRules,table.rules.size)
 }
 for(let n=1;n<=2;n++){
  let B=new Mix.Work(100000000),Q=K.compileQuantifiedMerge(n,0,{gates:[],out:0},0n,0,B),W=K.mismatchCookTemplate(Q,B);test(Q.D.F,Q.D.selectorInputs,0n,W,false);
  let Z=K.compileStandardNestedOuter(Q,{step(q,a){return[0,a,0]}},2,3,1,{blank:2,zero:0,one:1,initial:0,accept:1},B);test(Z.F,Z.selectors,0n,G.outerTemplate(Z),true)
 }
 return {fixtures,inner,outer,actualWords,maxSteps,maxRules}
}
module.exports={compose,campaign};
if(require.main===module){const M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(require('./check_pnp_terminal_archive_compiler.js'),require('./check_pnp_section103_full_circuit_hit_20261202.js')(M),M,require('./check_pnp_physical_mismatch_template.js'),require('./check_pnp_physical_guarded_selector.js'),require('./check_pnp_physical_nested_template_producer.js'))))}

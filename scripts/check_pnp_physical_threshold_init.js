'use strict';
// Johl Brown / DASHI, agent-assisted; classical binary arithmetic.
// Fixed positive b, finite alphabet and finite transition table.
// C candidate, P power, A accumulator, J multiplier. Width n+1.
const ck=(x,m)=>{if(!x)throw Error(m||"threshold")};
function threshold(b){
 ck(Number.isSafeInteger(b)&&b>=1,"fixed denominator");
 const H="W/H",E="W/e",S="W/S";
 const tags=[H,E,S,"W/end","W/0","W/old","W/c:o","W/c:e"];
 for(let t of ["B","T"])for(let i=0;i<16;i++)tags.push("K/"+t+"/"+i);
 const rules=new Map(),homes=new Set(["mul/0","emitTest","increment"]);
 const g=(q,s,d=0)=>[q,s,d],bad=s=>g("unknown",s);
 const row=s=>/^K\/[BT]\/(?:[0-9]|1[0-5])$/.test(s),top=s=>s.startsWith("K/T/"),val=s=>Number(s.slice(4));
 const put=(s,v)=>"K/"+(top(s)?"T":"B")+"/"+v;
 const bit=(v,i)=>(v>>i)&1,write=(v,i,x)=>(v&~(1<<i))|(x<<i);
 const state=(q,f)=>{ck(!rules.has(q),"duplicate "+q);rules.set(q,f)};
 const home=q=>"home/"+q;
 function sweep(q,initial,domain,step,finish){
  for(let c of domain)homes.add(finish(c));
  for(let c of domain)state(q+"/"+c,s=>{
   if(!row(s))return bad(s);
   let [v,d]=step(val(s),c,top(s));
   return g(top(s)?home(finish(d)):q+"/"+d,put(s,v),top(s)?-1:1)
  });
  return q+"/"+initial
 }
 const bin=[0,1],flags=[0,1,2,3];
 const inc=sweep("incC",1,bin,(v,c)=>[write(v,0,bit(v,0)^c),bit(v,0)&c],c=>c?"fault":"power");
 state("power",s=>row(s)?g(top(s)?home("mul/0"):"powerRest",put(s,(val(s)&1)|2),top(s)?-1:1):bad(s));
 state("powerRest",s=>row(s)?g(top(s)?home("mul/0"):"powerRest",put(s,val(s)&1),top(s)?-1:1):bad(s));
 for(let i=0;i<b;i++){
  const m="mul/"+i,t="test/"+i,a="add/"+i,d="dec/"+i,p="copy/"+i;
  const ms=sweep("ms/"+i,0,[0],v=>[write(write(v,2,0),3,bit(v,0)),0],()=>t);
  const ts=sweep("ts/"+i,0,bin,(v,c)=>[v,c|bit(v,3)],c=>c?a:p);
  const as=sweep("as/"+i,0,bin,(v,c)=>{let u=bit(v,2)+bit(v,1)+c;return [write(v,2,u&1),u>>1]},c=>c?"failed":d);
  const ds=sweep("ds/"+i,1,bin,(v,c)=>[write(v,3,bit(v,3)^c),c&(1-bit(v,3))],c=>c?"fault":t);
  const ps=sweep("ps/"+i,0,[0],v=>[write(v,1,bit(v,2)),0],()=>i+1===b?"compare":"mul/"+(i+1));
  for(let [q,e] of [[m,ms],[t,ts],[a,as],[d,ds],[p,ps]])state(q,s=>g(e,s));
 }
 const cmp=sweep("cmp",0,flags,(v,c,t)=>[v,t?(c|(bit(v,1)?2:0)):(c|bit(v,1))],c=>c===3?"failed":"increment");
 state("compare",s=>g(cmp,s));state("increment",s=>g(inc,s));
 const fail=sweep("decC",1,bin,(v,c)=>[write(v,0,bit(v,0)^c),c&(1-bit(v,0))],c=>c?"fault":"emitTest");
 state("failed",s=>g(fail,s));
 const test=sweep("emitZero",0,bin,(v,c)=>[v,c|bit(v,0)],c=>c?"emitDec":"convert");
 const dec=sweep("emitSubtract",1,bin,(v,c)=>[write(v,0,bit(v,0)^c),c&(1-bit(v,0))],c=>c?"fault":"append");
 state("emitTest",s=>g(test,s));state("emitDec",s=>g(dec,s));
 state("append",s=>row(s)||s===S?g("append",s,1):s==="_"?g(home("emitTest"),S,-1):bad(s));
 state("convert",s=>row(s)?g(top(s)?"finish":"convert",top(s)?E:"W/0",1):bad(s));
 state("finish",s=>s===S?g("finish",s,1):s==="_"?g("tail/0",E,1):bad(s));
 const tail=["W/old","W/c:o","W/c:e","W/end"];
 for(let i=0;i<tail.length;i++)state("tail/"+i,s=>s==="_"?g(i+1===tail.length?"back":"tail/"+(i+1),tail[i],i+1===tail.length?-1:1):bad(s));
 state("back",s=>s===H?g("done",s):g("back",s,-1));
 state("fault",bad);
 state("init",s=>s==="U"?g("rows",H,1):bad(s));
 state("rows",s=>s==="U"?g("rows","K/B/0",1):s==="_"?g("top","K/B/0",1):bad(s));
 state("top",s=>s==="_"?g(home("increment"),"K/T/0",-1):bad(s));
 for(let q of homes)state(home(q),s=>s===H?g(q,s,1):row(s)||s===S?g(home(q),s,-1):bad(s));
 const alphabet=["_","U",...tags],states=[...rules.keys()],table=new Map();
 for(let q of states)for(let s of alphabet){let z=rules.get(q)(s);ck(z&&(["done","unknown"].includes(z[0])||rules.has(z[0]))&&alphabet.includes(z[1])&&[-1,0,1].includes(z[2]),"finite rule "+JSON.stringify({q,s,z}));table.set(q+"|"+s,z)}
 return {states,tags,entry:"init",delta(q,s){return table.get(q+"|"+s)??bad(s)},rules:table.size};
}
const enc=s=>s==="U"||s==="_"?s:"D:"+s;
function diagnostic(K){return {states:[...K.states,"update"],data:K.tags.map(enc),init:K.entry,update:"update",delta(q,s){if(q==="update")return ["done",s,0];let z=K.delta(q,s.startsWith("D:")?s.slice(2):s);return [z[0],enc(z[1]),z[2]]}}}
function campaign(Arc,Recur,Index,reference){
 let rows=[],checks=0,tableChecks=0;
 for(let b of [1,2,3,5,11,101]){
  const K=threshold(b),P=diagnostic(K),Y=Arc.compile(P,{symbolic:true});
  if(b<=2){
   const M=Arc.compile(P);
   for(let q=0;q<M.states.length;q++)for(let w=0;w<M.symbols.length;w++)for(let a=0;a<3;a++){let z=M.step(q,w,a),v=Y.dispatch(M.states[q],M.symbols[w],a);ck(JSON.stringify([z[0]<0?z[0]:M.states[z[0]],M.symbols[z[1]],z[2],z[3]])===JSON.stringify(v),"emitted rule");tableChecks++}
  }
  for(let n=1;n<=(b===1?6:10);n++){
   const N=2**n,word=Array.from({length:N},(_,i)=>i&1);let first=null;
   const z=Recur.run(Y,word,Index,100000000,({q,h,t,T,uncell})=>{if(first||q[0]!=="read")return;let a=[];for(let i=h;i<h+N+n+10;i++){let s=uncell(T.get(i))[2];a.push(s);if(s===enc("W/end"))break}first={t,a}});
   let expected=reference(n,b);ck(first&&z.q==="-1"&&z.shifts===N,"original archive");
   const want=[enc("W/H"),...Array(n).fill(enc("W/0")),enc("W/e"),...Array(expected).fill(enc("W/S")),enc("W/e"),enc("W/old"),enc("W/c:o"),enc("W/c:e"),enc("W/end")];
   ck(JSON.stringify(first.a)===JSON.stringify(want),"threshold publication "+JSON.stringify({b,n,first,expected}));
   let init=first.t-((2*n+4)*N+n*n+5*n+7);
   ck(init<=100*(b+1)*(n+2)*(expected+2)**2,"physical initialization ceiling");
   rows.push({b,n,s:expected,init,steps:z.t,states:K.states.length,rules:K.rules});checks++;
  }
 }
 return {checks,tableChecks,rows};
}
module.exports={threshold,diagnostic,campaign};
if(require.main===module){
 const Mix=require("./check_pnp_mixed_source_certificate_20261129.js"),R=require("./check_pnp_section103_full_circuit_hit_20261202.js")(Mix);
 console.log(JSON.stringify(campaign(require("./check_pnp_terminal_archive_compiler.js"),require("./check_pnp_physical_archive_recurrent_bridge.js"),require("./check_pnp_physical_interval_tape.js"),(n,b)=>Number(R.calibratedNumbers(n,1,b,1,new Mix.Work(10000000)).s))))
}

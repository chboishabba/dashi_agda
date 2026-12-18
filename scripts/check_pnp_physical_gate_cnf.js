'use strict';
// Johl Brown / DASHI agent-assisted. Fixed physical universal gate CNF and
// symbolic prefix mismatch producer. Original standard basis, selector
// numbering/clamping and semantic source owner §103 at f1c8e9e2.
// Dense clauses equivalent on fixed selectors/address, not hash-cons identity.
function gateProgram(assembler,symbolic,preparedTemplate=false,paired=false){
 if(paired&&symbolic)throw Error('paired header belongs to A');
 if(preparedTemplate&&!symbolic)throw Error('mismatch template requires symbolic input');
 const a=assembler(["n","s","m","gleft","q","w","pow","dbl","base","gate","a","b","out","sel","code","fleft","target","work","half","bitvar","bitsLeft","var","input","left","flag","prev","nextLess","oldbase","oldgate","oldinput","oldmax","oa","ob","tmp","x","y"],["u","e","0","1","G","A","R","N","o","C","+","-","v",...(preparedTemplate?["P/I","P/R0","P/u","P/v","P/S","B","E"]:[])]);
 const {label,read,inc,emit,jump,dec,copy,loop,clear,add,lt,consume,put,fresh}=a;
 const plus=(r,n)=>{for(let i=0;i<n;i++)inc(r)},set=(r,n)=>{clear(r);plus(r,n)};
 const lit=(sign,r,offset=0)=>{emit(sign);copy(r,"var");plus("var",offset);loop("var",()=>emit("u"));emit("v")};
 const clause=ls=>{emit("C");for(const [s,r,o] of ls)lit(s,r,o??0)};
 function width(){set("pow",1);clear("w");let l=fresh(),b=fresh(),e=fresh();label(l);lt("pow","m",b,e);label(b);copy("pow","dbl");loop("dbl",()=>inc("pow"));inc("w");jump(l);label(e)}
 function guard(){
  copy("code","work");copy("w","bitsLeft");copy("sel","bitvar");
  loop("bitsLeft",()=>{
   clear("half");let l=fresh(),pair=fresh(),even=fresh(),odd=fresh(),again=fresh(),end=fresh();
   label(l);dec("work",even,pair);label(pair);dec("work",odd,again);label(again);inc("half");jump(l);
   label(even);lit("+","bitvar");jump(end);label(odd);lit("-","bitvar");label(end);copy("half","work");inc("bitvar")
  })
 }
 function field(dst){
  width();clear("code");copy("pow","fleft");
  loop("fleft",()=>{
   let ok=fresh(),clamp=fresh(),merge=fresh();lt("code","m",ok,clamp);label(ok);copy("code","target");jump(merge);label(clamp);copy("m","target");consume("target");label(merge);add("base","target");
   emit("C");guard();lit("-","target");lit("+",dst);
   emit("C");guard();lit("+","target");lit("-",dst);
   inc("code")
  });add("w","sel")
 }
 function opClauses(op,y,x,z){
  if(op==="A")return [[["-",y],["+",x]],[["-",y],["+",z]],[["+",y],["-",x],["-",z]]];
  if(op==="R")return [[["+",y],["-",x]],[["+",y],["-",z]],[["-",y],["+",x],["+",z]]];
  return [[["-",y],["-",x]],[["+",y],["+",x]]]
 }
 function opField(){for(let op=0;op<4;op++)for(const ls of opClauses(["A","R","N","N"][op],"gate","a","b"))clause([[op&1?"-":"+","sel"],[op&2?"-":"+","sel",1],...ls]);plus("sel",2)}
 function readUnary(r,next){clear(r);let l=fresh(),i=fresh();label(l);read({u:i,e:next,EOF:"bad"});label(i);inc(r);jump(l)}
 label("n");read({u:"nInc",e:"s",EOF:"bad"});label("nInc");inc("n");jump("n");
 label("s");read({u:"sInc",e:"checkn",EOF:"bad"});label("sInc");inc("s");jump("s");label("checkn");consume("n");inc("n");
 copy("n","m");copy("s","gleft");loop("gleft",()=>{width();add("w","q");add("w","q");plus("q",2);inc("m")});width();add("w","q");
 copy("q","base");inc("base");copy("base","gate");add("n","gate");copy("gate","a");add("s","a");copy("a","b");inc("b");copy("a","out");add("s","out");add("s","out");
 if(symbolic){copy("out","nextLess");inc("nextLess");copy("nextLess","oldbase");add("n","oldbase");copy("oldbase","oldinput");copy("oldbase","oldgate");add("n","oldgate");copy("n","oldmax")}
 // Actual reserved upper variable ID and shared selector count.
 if(paired){copy("out","var");inc("var");loop("var",()=>emit("u"));emit("e");copy("q","var");loop("var",()=>emit("u"));emit("e")}
 // q is the actual physically computed selector count; IDs are 2..q+1.
 if(preparedTemplate){
  emit("P/I");copy("q","left");set("input",1);
  loop("left",()=>{emit("P/R0");copy("input","var");loop("var",()=>emit("P/u"));emit("P/v");inc("input")});
  emit("P/S");emit("B")
 }
 emit("C");emit("-");emit("v");copy("base","input");copy("n","left");
 label("kLoop");dec("left","readB","kRead");label("kRead");read({"0":"k0","1":"k1",EOF:"bad"});
 for(let bit=0;bit<2;bit++){
  label("k"+bit);
  if(!symbolic)clause([[bit?"+":"-","input"]]);
  else{
   if(bit){clause([["+","nextLess"],["+","input"]]);clause([["+","nextLess"],["-","prev"]]);clause([["-","nextLess"],["-","input"],["+","prev"]])}
   else{clause([["-","nextLess"],["-","input"]]);clause([["-","nextLess"],["+","prev"]]);clause([["+","nextLess"],["+","input"],["-","prev"]])}
   clause([["-","oldinput"],["+","input"]]);clause([["+","oldinput"],["-","input"]]);copy("nextLess","prev");inc("nextLess");inc("oldinput")
  }jump("kNext")
 }
 label("kNext");inc("input");jump("kLoop");
 label("readB");read({"0":"b0","1":"b1",EOF:"bad"});label("b0");jump("gateInit");label("b1");inc("flag");jump("gateInit");
 label("gateInit");copy("n","m");copy("s","gleft");set("sel",1);
 label("gateLoop");dec("gleft","output","gateBody");label("gateBody");field("a");field("b");opField();plus("a",2);plus("b",2);inc("m");inc("gate");jump("gateLoop");
 label("output");field("out");
 if(!symbolic){
  dec("flag","out0","out1");label("out0");clause([["-","out"]]);jump("finish");label("out1");clause([["+","out"]]);jump("finish");
 }else{
  clause([["+","prev"]]);label("old");read({G:"oldOp",o:"oldOut",EOF:"bad"});label("oldOp");clear("flag");read({A:"oldA",R:"oldR",N:"oldN",EOF:"bad"});label("oldA");jump("oldArgA");label("oldR");inc("flag");jump("oldArgA");label("oldN");plus("flag",2);jump("oldArgA");
  label("oldArgA");readUnary("oa","oldArgB");label("oldArgB");readUnary("ob","oldCheckA");
  label("oldCheckA");lt("oa","oldmax","oldCheckB","bad");label("oldCheckB");lt("ob","oldmax","oldMap","bad");
  label("oldMap");add("oldbase","oa");add("oldbase","ob");dec("flag","oldAnd","oldElse");label("oldElse");dec("flag","oldOr","oldNot");
  for(const [name,op] of [["oldAnd","A"],["oldOr","R"],["oldNot","N"]]){label(name);for(const ls of opClauses(op,"oldgate","oa","ob"))clause(ls);jump("oldNext")}
  label("oldNext");inc("oldgate");inc("oldmax");jump("old");
  label("oldOut");readUnary("oa","oldOutCheck");label("oldOutCheck");lt("oa","oldmax","oldOutMap","bad");label("oldOutMap");add("oldbase","oa");clause([["+","oa"],["+","out"]]);clause([["-","oa"],["-","out"]]);jump("finish")
 }
 label("finish");if(paired){read({G:"finish",A:"finish",R:"finish",N:"finish",o:"finish",u:"finish",e:"finish",EOF:"done"})}else read({EOF:"done"});label("done");if(preparedTemplate)emit("E");put("halt","DONE");label("bad");put("halt","REJECT");return a.finish()
}
function gateInput(n,s,k,b,old=null){let a=[...Array(n).fill("u"),"e",...Array(s).fill("u"),"e",...Array.from({length:n},(_,i)=>String(Number(k>>BigInt(i)&1n))),String(b)];if(old)a.push(...old.gates.flatMap(([op,x,y])=>["G",op===8?"A":op===14?"R":"N",...Array(x).fill("u"),"e",...Array(y).fill("u"),"e"]),"o",...Array(old.out).fill("u"),"e");return a}
function campaign(V,J,T,K,Mix){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 let cases=0,checks=0,clauses=0,maxSteps=0,maxExtent=0,states=[],rules=[],program=[];
 for(const symbolic of [false,true]){
  const d=gateProgram(J.assembler,symbolic),P=V.compiler(d.program,d.regs,d.io);states.push(P.states.length);rules.push(P.rules.size);program.push(d.program.length);
  for(const [n,s,k,b,old] of [[1,0,0n,0,{gates:[],out:0}],[1,1,1n,1,{gates:[[3,0,0]],out:1}],[2,1,2n,1,{gates:[[14,0,1]],out:2}]]){
   const B=new Mix.Work(100000000),Q=K.compileQuantifiedMerge(n,s,old,k,b,B),ref=symbolic?Q.D:Q.A,q=Q.A.inputs.length;
   let z=V.execute(P,gateInput(n,s,k,b,symbolic?old:null),250000000);ck(z.q==="DONE","gate generator "+JSON.stringify({symbolic,n,s,q:z.q,steps:z.steps,extent:z.extent}));
   const F=T.parseCNF(z.out),nv=Math.max(1,...F.flat().map(Math.abs));
   for(let seed=0n;seed<1n<<BigInt(q);seed++){
    for(let addr=0n;addr<(symbolic?1n<<BigInt(n):1n);addr++){
     const x=seed|(addr<<BigInt(q)),want=Mix.valid(ref.F,ref.extend(x).x);
     ck(T.propagation(F,x,q+(symbolic?n:0),nv)===want,"original gate source differential "+JSON.stringify({symbolic,n,s,seed:String(seed),addr:String(addr)}));checks++
    }
   }
   cases++;clauses+=F.length;maxSteps=Math.max(maxSteps,z.steps);maxExtent=Math.max(maxExtent,z.extent);
  }
 }
 return {cases,checks,clauses,maxSteps,maxExtent,states,rules,program}
}
module.exports={gateProgram,gateInput,campaign};
if(require.main===module){const M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(require('./check_pnp_physical_selector_decode.js'),require('./check_pnp_physical_tableau_join.js'),require('./check_pnp_physical_clocked_tableau.js'),require('./check_pnp_section103_full_circuit_hit_20261202.js')(M),M)))}

'use strict';
// Johl Brown / DASHI agent-assisted. Exact original compileStandardNestedOuter
// shared-selector renaming with consecutive IDs. Prepared A/D CNF source;
// no host renaming during execution. Reuses fixed physical register compiler.
function assembler(regs,io){
 const P=[],labels=new Map();let k=0;const fresh=()=>"$"+k++,label=l=>labels.set(l,P.length),put=(...z)=>P.push(z);
 const jump=l=>put("jmp",l),inc=r=>{let l=fresh();put("inc",r,l);label(l)},dec=(r,z,n)=>put("dec",r,z,n),emit=s=>{let l=fresh();put("emit",s,l);label(l)},read=map=>put("read",map);
 const loop=(r,body)=>{let a=fresh(),b=fresh(),e=fresh();label(a);dec(r,e,b);label(b);body();jump(a);label(e)};
 const clear=r=>loop(r,()=>{}),copy=(a,b)=>{clear(b);clear("tmp");loop(a,()=>{inc(b);inc("tmp")});loop("tmp",()=>inc(a))};
 const add=(a,b)=>{clear("tmp");loop(a,()=>{inc(b);inc("tmp")});loop("tmp",()=>inc(a))};
 const lt=(a,b,yes,no)=>{copy(a,"x");copy(b,"y");let l=fresh(),r=fresh(),z=fresh(),n=fresh();label(l);dec("x",z,r);label(r);dec("y",no,l);label(z);dec("y",no,n);label(n);jump(yes)};
 const consume=(r)=>{let z=fresh();dec(r,"bad",z);label(z)};
 const finish=()=>{const addr=x=>{if(!labels.has(x))throw Error("label "+x);return labels.get(x)};return {regs,io,program:P.map(z=>z[0]==="read"?[z[0],Object.fromEntries(Object.entries(z[1]).map(([a,b])=>[a,addr(b)]))]:z[0]==="inc"||z[0]==="emit"?[z[0],z[1],addr(z[2])]:z[0]==="dec"?[z[0],z[1],addr(z[2]),addr(z[3])]:z[0]==="jmp"?[z[0],addr(z[1])]:z)}};
 return {fresh,label,put,jump,inc,dec,emit,read,loop,clear,copy,add,lt,consume,finish}
}
function joinProgram(){
 const A=assembler(["a","q","left","i","v","tmp","x","y"],["u","v","C","+","-","e","X","P/I","P/R0","P/u","P/v","P/S","B","E"]);
 const {label,read,inc,emit,jump,dec,copy,loop,clear,add,lt,consume,put}=A;
 label("a");read({u:"aInc",e:"q",EOF:"bad"});label("aInc");inc("a");jump("a");
 label("q");read({u:"qInc",e:"header",EOF:"bad"});label("qInc");inc("q");jump("q");
 label("header");emit("P/I");copy("q","left");inc("i");
 label("record");dec("left","body","recordBody");label("recordBody");emit("P/R0");copy("i","v");loop("v",()=>emit("P/u"));emit("P/v");inc("i");jump("record");
 label("body");emit("P/S");emit("B");label("copyA");read({C:"ac","+":"ap","-":"am",u:"au",v:"av",X:"copyD",EOF:"bad"});
 for(let [l,s] of [["ac","C"],["ap","+"],["am","-"],["au","u"],["av","v"]]){label(l);emit(s);jump("copyA")}
 label("copyD");read({C:"dc","+":"dp","-":"dm",EOF:"finish"});label("dc");emit("C");jump("copyD");label("dp");emit("+");jump("literal");label("dm");emit("-");jump("literal");
 label("literal");clear("v");label("digit");read({u:"digitInc",v:"map",EOF:"bad"});label("digitInc");inc("v");jump("digit");
 label("map");dec("v","constant","notconstant");
 label("constant");copy("a","v");jump("write");
 label("notconstant");inc("v");lt("q","v","aux","shared");
 label("shared");jump("write");
 label("aux");copy("q","left");loop("left",()=>consume("v"));add("a","v");
 label("write");loop("v",()=>emit("u"));emit("v");jump("copyD");
 label("finish");emit("E");put("halt","DONE");label("bad");put("halt","REJECT");return A.finish()
}
function input(A,D){let F=F=>F.flatMap(c=>["C",...c.flatMap(l=>[l>0?"+":"-",...Array(Math.abs(l)-1).fill("u"),"v"])]);return [...Array(A.nv).fill("u"),"e",...Array(A.inputs.length).fill("u"),"e",...F(A.F),"X",...F(D.F)]}
function campaign(V,K,Mix,P){
 const J=joinProgram(),M=V.compiler(J.program,J.regs,J.io);let cases=0,clauses=0,selectors=0,maxSteps=0,maxExtent=0;
 const ck=(x,m)=>{if(!x)throw Error(m)};
 for(let n=1;n<=2;n++)for(let s=0;s<=1;s++)for(let b=0;b<2;b++){
  let B=new Mix.Work(100000000),Q=K.compileQuantifiedMerge(n,s,{gates:[],out:0},0n,b,B);
  // Real clock-complete tableau; the zero-step case exercises the shared
  // input IDs without creating an enormous unary output in this fixture.
  let abi={blank:2,zero:0,one:1,initial:0,accept:1},Z=K.compileStandardNestedOuter(Q,{step(q,a){return [0,a,0]}},2,3,0,abi,B);
  ck(Q.A.inputs.every((v,i)=>v===i+2)&&Z.tableau.inputs.every((v,i)=>v===i+2),"actual numbering");
  let want=P.sourceFrame(Z.F,Z.selectors,0n),z=V.execute(M,input(Q.A,Z.tableau),50000000);
  ck(z.q==="DONE"&&JSON.stringify(z.out)===JSON.stringify(want),"literal join "+JSON.stringify({n,s,b,q:z.q,steps:z.steps}));cases++;clauses+=Z.F.length;selectors+=Z.selectors.length;maxSteps=Math.max(maxSteps,z.steps);maxExtent=Math.max(maxExtent,z.extent)
 }
 // Explicit auxiliary renaming beyond the shared selector block.
 const A={nv:5,inputs:[2,3],F:[[-1],[2,-4]]},D={F:[[-1],[2,-3,4,-5],[]]},F=[...A.F,[-6],[2,-3,7,-8],[]],z=V.execute(M,input(A,D));
 ck(z.q==="DONE"&&JSON.stringify(z.out)===JSON.stringify(P.sourceFrame(F,A.inputs,0n)),"fresh auxiliaries");
 cases++;clauses+=F.length;selectors+=2;maxSteps=Math.max(maxSteps,z.steps);maxExtent=Math.max(maxExtent,z.extent);
 return {cases,clauses,selectors,maxSteps,maxExtent,states:M.states.length,rules:M.rules.size,program:J.program.length}
}
module.exports={assembler,joinProgram,input,campaign};
if(require.main===module){const M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(require('./check_pnp_physical_selector_decode.js'),require('./check_pnp_section103_full_circuit_hit_20261202.js')(M),M,require('./check_pnp_physical_nested_template_producer.js'))))}

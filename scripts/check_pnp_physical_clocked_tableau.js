'use strict';
// Johl Brown / DASHI agent-assisted. Literal deterministic clock-complete
// nonacceptance tableau on the actual original symbolic mismatch word.
// Cook (1971), Levin (1973), original JMD/DASHI and §103 owner retain
// provenance. Dense local CNF is semantically equivalent, not hash-consed
// clause identity. Prepared symbolic template and unary exact clock input.
function tableauProgram(assembler,M){
 const Q=M.states,A=M.alphabet;
 if(Q<1||A<3||new Set([M.zero,M.one,M.blank]).size!==3)throw Error("ABI");
 const a=assembler(["sel","T","S","remaining","base","stride","next","head","sym","head1","sym1","pos","left","initCount","count","i","j","outer","inner","var","hole","tmp","x","y"],["u","e","0","1","h+","h-","C","+","-","v"]);
 const {label,read,inc,emit,jump,dec,copy,loop,clear,add,consume,put,fresh}=a;
 const plus=(r,n)=>{for(let i=0;i<n;i++)inc(r)};
 const set=(r,n)=>{clear(r);plus(r,n)};
 const lit=(sign,r,offset=0)=>{emit(sign);copy(r,"var");if(offset>=0)plus("var",offset);else for(let i=0;i< -offset;i++)consume("var");loop("var",()=>emit("u"));emit("v")};
 const unit=(sign,r,o=0)=>{emit("C");lit(sign,r,o)};
 const clause=ls=>{emit("C");for(const [s,r,o] of ls)lit(s,r,o??0)};
 // Exactly-one, contiguous zero-based variable indices.
 function oneHot(start,count){
  emit("C");copy(start,"i");copy(count,"outer");loop("outer",()=>{lit("+","i");inc("i")});
  copy(start,"i");copy(count,"outer");loop("outer",()=>{copy("outer","inner");copy("i","j");inc("j");loop("inner",()=>{clause([["-","i"],["-","j"]]);inc("j")});inc("i")})
 }
 function layout(){copy("base","head");plus("head",Q);copy("head","sym");add("S","sym")}
 label("sel");read({u:"selInc",e:"time",EOF:"bad"});label("selInc");inc("sel");jump("sel");
 label("time");read({u:"timeInc",e:"init",EOF:"bad"});label("timeInc");inc("T");jump("time");
 label("init");copy("T","S");add("T","S");inc("S");copy("T","remaining");copy("sel","base");inc("base");set("stride",Q);for(let i=0;i<A+1;i++)add("S","stride");
 emit("C");emit("-");emit("v"); // constant false, v=1
 layout();unit("+","base",M.initial);copy("head","pos");add("T","pos");unit("+","pos");
 // Initial tape positions -T ... T. Beyond T no cell can be read
 // before the exact clock ends; omitted input suffix is irrelevant.
 copy("T","initCount");loop("initCount",()=>{unit("+","sym",M.blank);plus("sym",A)});
 copy("T","initCount");inc("initCount");
 label("initLoop");dec("initCount","row","initialRead");
 label("initialRead");read({"0":"init0","1":"init1","h+":"holePlus","h-":"holeMinus",EOF:"initBlank"});
 for(const [name,sym] of [["init0",M.zero],["init1",M.one],["initBlank",M.blank]]){label(name);unit("+","sym",sym);jump("initialNext")}
 for(const sign of ["+","-"]){
  label(sign==="+"?"holePlus":"holeMinus");set("hole",1);let r=fresh(),m=fresh(),f=fresh();label(r);read({u:m,e:f,EOF:"bad"});label(m);inc("hole");jump(r);label(f);
  clause([[sign,"hole"],["+","sym",M.zero]]);clause([[sign==="+"?"-":"+","hole"],["+","sym",M.one]]);jump("initialNext")
 }
 label("initialNext");plus("sym",A);jump("initLoop");
 label("row");layout();set("count",Q);oneHot("base","count");oneHot("head","S");copy("S","left");set("count",A);
 loop("left",()=>{oneHot("sym","count");plus("sym",A)});
 label("timeCheck");dec("remaining","final","transition");
 label("transition");layout();copy("base","next");add("stride","next");copy("next","head1");plus("head1",Q);copy("head1","sym1");add("S","sym1");
 copy("S","left");
 loop("left",()=>{
  for(let v=0;v<A;v++)clause([["+","head"],["-","sym",v],["+","sym1",v]]);
  for(let r=0;r<Q;r++)for(let v=0;v<A;v++){
   const z=M.step(r,v),ante=[["-","base",r],["-","head"],["-","sym",v]];
   if(z===null){clause(ante);continue}
   const [rr,w,d]=z;if(rr<0||rr>=Q||w<0||w>=A||![-1,0,1].includes(d))throw Error("table");
   clause(ante.concat([["+","next",rr]]));clause(ante.concat([["+","head1",d]]));clause(ante.concat([["+","sym1",w]]))
  }
  inc("head");inc("head1");plus("sym",A);plus("sym1",A)
 });
 copy("next","base");jump("row");
 label("final");unit("-","base",M.accept);put("halt","DONE");label("bad");put("halt","REJECT");return a.finish()
}
function tableauInput(W,T){return [...Array(W.width).fill("u"),"e",...Array(T).fill("u"),"e",...W.bits.flatMap(b=>typeof b==="number"?[String(b)]:[b.neg?"h-":"h+",...Array(b.i).fill("u"),"e"])]}
function parseCNF(out){const F=[];let i=0;while(i<out.length){if(out[i++]!=="C")throw Error("clause");let c=[];while(i<out.length&&out[i]!=="C"){let sign=out[i++];if(sign!=="+"&&sign!=="-")throw Error("sign");let v=1;while(out[i]==="u"){v++;i++}if(out[i++]!=="v")throw Error("var");c.push(sign==="+"?v:-v)}F.push(c)}return F}
function propagation(F,seed,width,nv){
 let a=new Int8Array(nv+1);a.fill(-1);for(let i=0;i<width;i++)a[i+2]=Number(seed>>BigInt(i)&1n);
 let changed=true;while(changed){changed=false;for(const c of F){let count=0,last=0,ok=false;for(const l of c){const b=a[Math.abs(l)];if(b<0){count++;last=l}else if(b===Number(l>0)){ok=true;break}}if(ok)continue;if(count===0)return false;if(count===1){let v=Math.abs(last),b=Number(last>0);if(a[v]!==b){a[v]=b;changed=true}}}}
 if(!F.every(c=>c.some(l=>a[Math.abs(l)]===Number(l>0))))throw Error("unit propagation did not finish deterministic tableau");
 return true
}
function campaign(V,J,K,Mix){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 const M={states:2,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:1,step(q,a){return q===0?a===0?[1,1,1]:a===1?[0,0,-1]:null:null}};
 const d=tableauProgram(J.assembler,M),P=V.compiler(d.program,d.regs,d.io);
 let fixtures=0,comparisons=0,maxSteps=0,maxExtent=0,clauses=0,variables=0,counts={accept:0,nonaccept:0,incomplete:0};
 const W1={width:2,bits:[{i:1,neg:false},{i:0,neg:true},1]};
 const B=new Mix.Work(100000000),Q=K.compileQuantifiedMerge(1,0,{gates:[],out:0},0n,0,B),W2=K.mismatchCookTemplate(Q,B);
 for(const [W,T] of [[W1,0],[W1,1],[{width:0,bits:[]},1],[W2,1]]){
  const z=V.execute(P,tableauInput(W,T),250000000);
  ck(z.q==="DONE","tableau "+JSON.stringify({T,len:W.bits.length,q:z.q,steps:z.steps,extent:z.extent}));
  const F=parseCNF(z.out),nv=W.width+1+(T+1)*(M.states+(M.alphabet+1)*(2*T+1));
  ck(F.flat().every(v=>Math.abs(v)<=nv),"variable bound");
  const C=K.compile({step:(q,a)=>{let r=M.step(q,a);return r===null?null:[...r,false]}},M.states,1,0,T,B,true,M.alphabet,"template-clock-nonaccept",{...W,blank:M.blank,zero:M.zero,one:M.one,initial:M.initial,accept:M.accept});
  for(let seed=0n;seed<1n<<BigInt(W.width);seed++){
   let bits=K.materializeTemplate(W,seed,B),tape=new Map(bits.map((b,i)=>[i,b?M.one:M.zero])),q=M.initial,h=0,complete=true;
   for(let t=0;t<T;t++){let r=M.step(q,tape.get(h)??M.blank);if(!r){complete=false;break}q=r[0];tape.set(h,r[1]);h+=r[2]}
   let kind=!complete?"incomplete":q===M.accept?"accept":"nonaccept",want=kind==="nonaccept";
   ck(propagation(F,seed,W.width,nv)===want&&Mix.valid(C.F,C.extend(seed).x)===want,"actual source differential "+kind);counts[kind]++;comparisons++
  }
  fixtures++;maxSteps=Math.max(maxSteps,z.steps);maxExtent=Math.max(maxExtent,z.extent);clauses+=F.length;variables=Math.max(variables,nv);
 }
 return {fixtures,comparisons,counts,clauses,variables,maxSteps,maxExtent,states:P.states.length,rules:P.rules.size,program:d.program.length}
}
module.exports={tableauProgram,tableauInput,parseCNF,propagation,campaign};
if(require.main===module){const M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(require('./check_pnp_physical_selector_decode.js'),require('./check_pnp_physical_tableau_join.js'),require('./check_pnp_section103_full_circuit_hit_20261202.js')(M),M)))}

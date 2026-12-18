'use strict';
// Johl Brown / DASHI, agent-assisted. Guarded outer pins on the original
// compileStandardNestedOuter CNF. Physical selector driver consumes a fixed
// template; finite relation controls, not a polynomial SAT decider.
function outerTemplate(Z){
 // Exact original prefix AST, with a guarded pin for each selector.
 // e_i=0 disables the pin, e_i=1 enforces v_i=b_i.
 const bits=[],tok=t=>bits.push(t>>2&1,t>>1&1,t&1);
 const variable=v=>{tok(2);for(let i=1;i<v;i++)tok(1);tok(0)};
 const lit=l=>{if(l<0)tok(5);variable(Math.abs(l))};
 const hole=(i,neg)=>bits.push({i,neg},{i,neg:!neg},{i,neg:!neg});
 for(const c of Z.F){tok(6);for(const l of c){tok(7);lit(l)}tok(3)}
 for(let i=0;i<Z.selectors.length;i++){
  let v=Z.selectors[i];tok(6);tok(7);hole(2*i,true);
  tok(7);tok(6);variable(v);hole(2*i+1,false);
  tok(6);tok(5);variable(v);hole(2*i+1,true);
 }
 tok(4);return {width:2*Z.selectors.length,bits}
}
function selectorMachine(P){
 // Independent marker track at enable cells. The underlying physical
 // template machine never observes marks and never modifies them.
 const marks=["-","U","T","D"],symbols=P.tags.flatMap(s=>marks.map(m=>s+"@"+m)),rules=new Map(),states=new Set();
 const out=(s,m)=>s+"@"+m,go=(q,s,m,d=0)=>[q,out(s,m),d],fail=(s,m)=>go("FAULT",s,m);
 const input=(q,s,m)=>{
  if(q==="readyI")return go("UNKNOWN",s,m);
  if(q==="readyA"||q==="readyN")return s==="T/I"?go("check/"+q.at(-1),s,m,1):fail(s,m);
  if(q.startsWith("check/")){
   let a=q.at(-1);
   if(m==="T")return s==="T/v1"?go("final/"+a,s,"D",1):fail(s,m);
   if(s==="T/E")return a==="N"?go("EMPTY",s,m):go("backNext",s,m,-1);
   return go(q,s,m,1)
  }
  if(q.startsWith("final/"))return s==="T/v0"?go("backNext","T/v"+Number(q.endsWith("N")),m,-1):fail(s,m);
  if(q==="backNext")return s==="T/I"?go("next",s,m,1):go(q,s,m,-1);
  if(q==="next"){
   if(s==="T/E")return go("WITNESS",s,m);
   if(m==="U")return s==="T/v0"?go("zeroTrial","T/v1","T",1):fail(s,m);
   return go(q,s,m,1)
  }
  if(q==="zeroTrial")return s==="T/v0"?go("backCall",s,m,-1):fail(s,m);
  if(q==="backCall")return s==="T/I"?go(P.entry,s,m):go(q,s,m,-1);
  const z=P.rules.get(q+"|"+s);return z?go(z[0],z[1],m,z[2]):fail(s,m)
 };
 const terminal=new Set(["FAULT","EMPTY","UNKNOWN","WITNESS"]),queue=[P.entry];states.add(P.entry);
 for(let j=0;j<queue.length;j++)for(const a of symbols){let pos=a.lastIndexOf("@"),s=a.slice(0,pos),m=a.slice(pos+1),z=input(queue[j],s,m);rules.set(queue[j]+"|"+a,z);
  if(!terminal.has(z[0])&&!states.has(z[0])){states.add(z[0]);queue.push(z[0])}}
 return {rules,entry:P.entry,states:states.size,controlStates:[...states],symbols:symbols.length}
}
function campaign(archive,K,Mix,T){
 const ck=(v,m)=>{if(!v)throw Error(m)};
 // Independent bounded exact oracle over two candidate bits. Input
 // carries [enable0,bit0,enable1,bit1]. This is NOT a SAT decider;
 // it exercises both branch receipts and the invariant on a small family.
 // One fixed finite table per relation (not per query or prefix).
 function oracle(relation,broken=false){
  const states=33,accept=31,reject=32;
  return {states,alphabet:3,blank:2,zero:0,one:1,initial:0,accept,
   step(q,a){
    if(q===accept||q===reject)return [q,a,0];
    if(a===2)return null;
    if(q<7)return [2*q+1+a,a,1]; // first three bits
    if(q<15){let w=2*(q-7)+a;if(broken&&w===8)return null;
     let e0=w>>3&1,b0=w>>2&1,e1=w>>1&1,b1=w&1;
     let yes=false;for(let z=0;z<4;z++)if((relation>>z&1)&&(!e0||b0===(z>>1&1))&&(!e1||b1===(z&1)))yes=true;
     return [yes?accept:reject,a,0]}
    return null
   }}
 }
 let cases=0,yes=0,no=0,unknown=0,maxSteps=0,maxRules=0,calls=0,outerChecks=0,outerBits=0,outerClauses=0,frameChecks=0;
 for(let relation=0;relation<16;relation++){
  let M=oracle(relation),C=archive.canonicalStandardCall(M,4,0),P=T.templateMachine(C,0),S=selectorMachine(P);
  // Frame contains the literal four-bit template for the oracle.
  let W={width:4,bits:Array.from({length:4},(_,i)=>({i,neg:false}))},raw=T.frame(W,0n),end=raw.length-1;
  let tape=new Map(raw.map((s,i)=>[i,s+"@"+(i===1||i===3?"U":"-")])),q=S.entry,h=0,t=0,receipts=0;
  while(!["WITNESS","EMPTY","UNKNOWN","FAULT"].includes(q)){
   ck(h>=0&&t<1000000,"selector physical bound");
   if(/^ready[ANI]$/.test(q))receipts++;
   let z=S.rules.get(q+"|"+(tape.get(h)??"_@-"));ck(z,"literal transition");tape.set(h,z[1]);q=z[0];h+=z[2];t++
  }
  ck([...tape].every(([p,s])=>p<=end||s==="_@-"),"scratch retired");
  ck(q===(relation?"WITNESS":"EMPTY"),"selector exact");
  if(relation){let a=Number(tape.get(2).split("@")[0].at(-1)),b=Number(tape.get(4).split("@")[0].at(-1));let k=2*a+b;ck((relation>>k&1)&&k===Array.from({length:4},(_,i)=>i).find(i=>relation>>i&1),"lex first exact selector");ck(receipts===3,"q+1 calls");yes++}else{ck(receipts===1,"empty call");no++}
  cases++;calls+=receipts;maxSteps=Math.max(maxSteps,t);maxRules=Math.max(maxRules,S.rules.size)
 }
 // Missing rule at first query (all flags zero) must stop UNKNOWN.
 {const M={states:2,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:1,step(){return null}},C=archive.canonicalStandardCall(M,1,0),S=selectorMachine(T.templateMachine(C,0)),W={width:2,bits:[{i:0,neg:false}]},raw=T.frame(W,0n),tape=new Map(raw.map((s,i)=>[i,s+"@"+(i===1?"U":"-")]));let q=S.entry,h=0,t=0;while(!["UNKNOWN","FAULT","EMPTY","WITNESS"].includes(q)){ck(t++<100000,"invalid cap");let z=S.rules.get(q+"|"+(tape.get(h)??"_@-"));ck(z,"invalid local table");tape.set(h,z[1]);q=z[0];h+=z[2]}ck(q==="UNKNOWN","invalid never NO");unknown++}
 // Initial feasible, then the first zero trial returns INVALID.
 {const M=oracle(15,true),C=archive.canonicalStandardCall(M,4,0),S=selectorMachine(T.templateMachine(C,0)),W={width:4,bits:Array.from({length:4},(_,i)=>({i,neg:false}))},raw=T.frame(W,0n),tape=new Map(raw.map((s,i)=>[i,s+"@"+(i===1||i===3?"U":"-")]));let q=S.entry,h=0,t=0;while(!["UNKNOWN","FAULT","EMPTY","WITNESS"].includes(q)){ck(t++<100000,"trial invalid cap");let z=S.rules.get(q+"|"+(tape.get(h)??"_@-"));ck(z,"trial invalid local table");tape.set(h,z[1]);q=z[0];h+=z[2]}ck(q==="UNKNOWN"&&tape.get(1)==="T/v1@T"&&tape.get(2)==="T/v0@-"&&tape.get(3)==="T/v0@U","trial invalid cannot choose one");unknown++}
 // Actual original nested outer matrices, retaining exact source.
 // Test guarded template semantics on concrete tableau assignments and
 // all mask/value combinations. Host reference only, no physical SAT.
 function evaluate(bits,x){let p=0;const tok=()=>{let z=4*bits[p]+2*bits[p+1]+bits[p+2];p+=3;return z};
  // iterative reverse-token evaluation avoids deep JS recursion.
  let tokens=[];while(p<bits.length){let z=tok();if(z===2){let v=0,a;while((a=tok())===1)v++;ck(a===0,"var");tokens.push([2,v])}else tokens.push([z])}
  let st=[];for(let i=tokens.length-1;i>=0;i--){let [z,v]=tokens[i];if(z===2)st.push(Boolean(x>>BigInt(v)&1n));else if(z===3||z===4)st.push(z===4);else if(z===5)st.push(!st.pop());else{ck(z===6||z===7,"token");let a=st.pop(),b=st.pop();st.push(z===6?a&&b:a||b)}}ck(st.length===1,"ast");return st[0]
 }
 for(let n=1;n<=2;n++){
  const B=new Mix.Work(100000000),Q=K.compileQuantifiedMerge(n,0,{gates:[],out:0},0n,0,B),M={step(q,a){return [0,a,0]}},abi={blank:2,zero:0,one:1,initial:0,accept:1};
  const Z=K.compileStandardNestedOuter(Q,M,2,3,1,abi,B),W=outerTemplate(Z);outerBits+=W.bits.length;outerClauses+=Z.F.length;
  const q=Z.selectors.length,base=3+Z.F.reduce((a,c)=>a+6+c.reduce((t,l)=>t+3*(Math.abs(l)+2)+3*Number(l<0),0),0);
  ck(W.bits.length===base+Z.selectors.reduce((a,v)=>a+6*v+33,0),"exact guarded word length");
  ck(T.frame(W,0n).length===W.bits.length+9*q*q+8*q+3,"exact physical frame length");frameChecks++;
  for(let seed=0n;seed<1n<<BigInt(Z.selectors.length);seed++){
   let x=Q.A.extend(seed).x,y=Z.tableau.extend(seed).x;
   for(const [v,w] of Z.map)if(y>>BigInt(v-1)&1n)x|=1n<<BigInt(w-1);
   for(let mask=0n;mask<1n<<BigInt(W.width);mask++){
    let want=Mix.valid(Z.F,x)&&Z.selectors.every((v,i)=>!(mask>>BigInt(2*i)&1n)||Boolean(x>>BigInt(v-1)&1n)===Boolean(mask>>BigInt(2*i+1)&1n));
    ck(evaluate(K.materializeTemplate(W,mask,B),x)===want,"actual guarded outer query");outerChecks++
   }
  }
 }
 return {cases,yes,no,unknown,calls,maxSteps,maxRules,outerChecks,outerBits,outerClauses,frameChecks}
}
module.exports={outerTemplate,selectorMachine,campaign};
if(require.main===module){const M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(require('./check_pnp_terminal_archive_compiler.js'),require('./check_pnp_section103_full_circuit_hit_20261202.js')(M),M,require('./check_pnp_physical_mismatch_template.js'))))}

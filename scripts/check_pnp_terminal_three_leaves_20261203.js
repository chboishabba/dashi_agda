// Terminal-definition controls. Not a proof of any universal endpoint,
// a native kernel test, or a paid standard-machine compiler.
"use strict";
const ck=(v,m)=>{if(!v)throw Error(m)},seq=n=>Array.from({length:n},(_,i)=>i);
const bit=(x,i)=>Boolean(x>>i&1);
function codeTable(n,gates,out,free){
 let V=(free?[0,(1<<(1<<n))-1]:[]).concat(seq(n).map(j=>seq(1<<n).reduce((v,i)=>v|(Number(bit(i,j))<<i),0)));
 for(const [op,a,b] of gates){
  ck(a>=0&&b>=0&&a<V.length&&b<V.length,"legal wire");
  let z=0;
  for(let i=0;i<1<<n;i++)z|=Number(bit(op,2*Number(bit(V[a],i))+Number(bit(V[b],i))))<<i;
  V.push(z)
 }
 ck(out>=0&&out<V.length,"legal output");return V[out];
}
function standardFamily(n,s){
 let F=new Set(),V=seq(n).map(j=>seq(1<<n).reduce((v,i)=>v|(Number(bit(i,j))<<i),0)),mask=(1<<(1<<n))-1;
 function rec(v,k){
  v.forEach(x=>F.add(x));if(!k)return;
  for(let a of v)rec(v.concat((~a)&mask),k-1);
  for(let a of v)for(let b of v){rec(v.concat(a&b),k-1);rec(v.concat(a|b),k-1)}
 }
 rec(V,s);return F
}
// Explicit standard-basis DNF for every table; paid NOT/AND/OR,
// including a paid zero if no minterm occurs.
function dnf(n,x){
 let G=[],emit=(op,a,b)=>{let out=n+G.length;G.push([op,a,b]);return out};
 let neg=seq(n).map(i=>emit(3,i,i)),terms=[];
 for(let a=0;a<1<<n;a++)if(bit(x,a)){
  let wires=seq(n).map(i=>bit(a,i)?i:neg[i]);
  terms.push(wires.slice(1).reduce((r,b)=>emit(8,r,b),wires[0]))
 }
 let out=terms.length?terms.slice(1).reduce((r,b)=>emit(14,r,b),terms[0]):emit(8,0,neg[0]);
 return {G,out}
}
function campaign(M,tape,enumerator){
 let S={sources:0,sourceChecks:0,completeControls:0,missCollisions:0,orientationControls:0,
 masks:0,basisSeparation:0,dnfChecks:0,tapeChecks:0,timeout:0,falseNegative:0,falsePositive:0,correct:0,finalCapChecks:0,rows:[]};
 // Actual original ordered CNF verifier. A bounded raw producer may
 // refuse or return invalid data; neither becomes a witness.
 for(let n=1;n<=3;n++){
  let C=seq(n).flatMap(i=>[[i+1],[-i-1]]).concat([[],[1,-1]]);
  let sources=seq(1<<C.length).map(m=>C.filter((_,i)=>bit(m,i)));
  let truth=sources.map(F=>seq(1<<n).some(x=>M.valid(F,BigInt(x))));
  let empty=truth.indexOf(false);ck(empty>=0,"empty anchor");
  const raw=[()=>null,()=>0n,()=>BigInt((1<<n)-1),
    (F,T)=>{for(let x=0;x<Math.min(T,1<<n);x++)if(M.valid(F,BigInt(x)))return BigInt(x);return null}];
  for(let p of raw)for(let T of [0,1,2,1<<n]){
   let obs=sources.map(F=>{let w=p(F,T);return w!==null&&M.valid(F,w)});
   let complete=truth.every((v,i)=>!v||obs[i]);
   let sufficient=obs.every((a,i)=>obs.every((b,j)=>a!==b||truth[i]===truth[j]));
   ck(complete===sufficient,"sound success-bit completeness iff sufficiency with empty anchor");
   if(complete)S.completeControls++;
   for(let i=0;i<sources.length;i++){
    ck(!obs[i]||truth[i],"original soundness");
    if(truth[i]&&!obs[i]){ck(obs[i]===obs[empty]&&truth[i]!==truth[empty],"actual miss collision");S.missCollisions++}
    S.sourceChecks++
   }
   // Mere sufficiency is not identity-oriented correctness for arbitrary
   // unverified output: complement carries all distinctions but is wrong.
   let comp=truth.map(x=>!x);ck(comp.every((a,i)=>comp.every((b,j)=>a!==b||truth[i]===truth[j]))&&comp.every((a,i)=>a!==truth[i]),"orientation");
   S.orientationControls++
  }
  S.sources+=sources.length
 }
 const machines=[
  {read:()=>false,step:(q,v,x)=>[q,v,0]},
  {read:()=>false,step:(q,v,x)=>[-1,v,0]},
  {read:()=>false,step:(q,v,x)=>[-2,v,0]},
  {read:()=>true,step:(q,v,x)=>x===2?[q?-2:-1,v,0]:[q^x,v,1]}
 ];
 for(let n=1;n<=3;n++){
  let N=1<<n;
  for(let x=0;x<1<<N;x++){
   let {G,out}=dnf(n,x);ck(codeTable(n,G,out,false)===x,"actual standard DNF");
   ck(G.length<=(n+1)*N+n+2,"DNF bound");S.dnfChecks++
  }
  for(let s=0;s<=2;s++){
   let std=standardFamily(n,s),b2=enumerator.tables(n,s).D;
   ck([...std].every(x=>b2.has(x)),"basis inclusion at matched cap");
   S.basisSeparation+=b2.size-std.size;S.rows.push({n,s,standard:std.size,b2:b2.size});
   for(let machine of machines)for(let t of [0,1,N,N+1])for(let x=0;x<1<<N;x++){
    let r=tape.run(machine,x,N,t),last=r.rows.at(-1),q=last[3],low=std.has(x);
    let verdict=q>=0?"timeout":q===-1?(low?"correct":"falsePositive"):(low?"falseNegative":"correct");
    ck((verdict==="correct")===(q<0&&(q===-1)===low),"three disjoint failure branches");
    if(q>=0)ck(last[0]===t,"actual cap");
    if(q<0&&last[0]===t)S.finalCapChecks++;
    S[verdict]++;S.tapeChecks++
   }
  }
 }
 ck(S.missCollisions&&S.completeControls&&S.basisSeparation&&S.timeout&&S.falsePositive&&S.falseNegative&&S.finalCapChecks,"all controls");
 return S
}
module.exports={campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_mixed_source_certificate_20261129.js"),require("./check_pnp_actual_tape_hyperfabric_20261130.js")(true),require("./check_pnp_mcsp_antichecker_reference_20261129.js")),null,2));

// Section111: paid local ordinary discrepancy producer, reusing Section103
// B2/Tseitin semantics and actual mixed-source certificate solver.
// No assumption of cheap UNSAT, no refusal promoted to agreement.
"use strict";
const ck=(x,m)=>{if(!x)throw Error(m||"check")},seq=n=>Array.from({length:n},(_,i)=>i);
function kernel(Mix){
 function evalCode(n,C,x,B){
  const V=[0,1,...seq(n).map(i=>Number(x>>BigInt(i)&1n))];
  if(B)B.pay(1+n);
  for(const [op,a,b] of C.gates){if(B)B.pay(4);V.push(op>>(2*V[a]+V[b])&1)}
  return V[C.out]
 }
 function compile(n,A,C,lo,hi,B){
  ck(Number.isSafeInteger(n)&&n>=1&&n<=256&&typeof lo==="bigint"&&typeof hi==="bigint"&&lo>=0n&&lo<=hi&&hi<=1n<<BigInt(n),"interval");
  let nv=n+1,F=[],zero=n+1,one=-zero;
  function add(c){B.pay(1+c.length);F.push(c)}
  add([-zero]);
  function encode(P){
   ck(P&&Array.isArray(P.gates)&&Number.isSafeInteger(P.out),"code");
   let V=[zero,one,...seq(n).map(i=>i+1)];
   B.pay(1+n);
   for(let g of P.gates){
    ck(Array.isArray(g)&&g.length===3&&g.every(Number.isSafeInteger),"gate");
    let [op,a,b]=g;ck(op>=0&&op<16&&a>=0&&a<V.length&&b>=0&&b<V.length,"gate range");
    B.pay(1);let z=++nv;
    for(let i=0;i<2;i++)for(let j=0;j<2;j++)add([i?-V[a]:V[a],j?-V[b]:V[b],op>>(2*i+j)&1?z:-z]);
    V.push(z);
   }
   ck(P.out>=0&&P.out<V.length,"output");return V[P.out]
  }
  let a=encode(A),b=encode(C);
  // Lexicographic comparator on actual shared address variables.
  function upper(k){
   if(k===1n<<BigInt(n))return;
   let p=[];
   for(let i=n-1;i>=0;i--){let v=i+1,bit=Number(k>>BigInt(i)&1n);if(!bit)add([...p,-v]);p.push(bit?-v:v);B.pay(1)}
   add(p)
  }
  function lower(k){
   if(k===1n<<BigInt(n)){add([]);return}
   let p=[];
   for(let i=n-1;i>=0;i--){let v=i+1,bit=Number(k>>BigInt(i)&1n);if(bit)add([...p,v]);p.push(bit?-v:v);B.pay(1)}
  }
  upper(hi);lower(lo);add([a,b]);add([-a,-b]);
  return {nv,F}
 }
 function solve(n,A,C,lo,hi,cap,mode="watched"){
  const B=new Mix.Work(cap);let stage="compile",inner=null;
  const result=(status,extra={})=>({status,stage,work:cap-B.left,...extra});
  try{
   let {nv,F}=compile(n,A,C,lo,hi,B);
   let checkCost=1+nv+F.reduce((t,c)=>t+1+c.length,0)+2*(1+n)+4*(A.gates.length+C.gates.length);
   stage="acquire";
   if(B.left<checkCost)throw new Mix.Refusal("verification allowance");
   // Reserve half remaining slack for independent proof replay. All
   // failed work remains charged to the same outer ledger.
   let q=Mix.unitGeometrySolve(nv,F,Math.floor((B.left-checkCost)/2),mode);B.pay(q.work);inner=q.status;
   stage="verify";
   if(q.status==="WITNESS"){
    let w=BigInt(q.witness),x=w&((1n<<BigInt(n))-1n);B.pay(1+nv+F.reduce((t,c)=>t+1+c.length,0));
    ck(Mix.valid(F,w)&&x>=lo&&x<hi&&evalCode(n,A,x,B)!==evalCode(n,C,x,B),"original discrepancy");
    return result("DISAGREE",{address:String(x),variables:nv,clauses:F.length,inner})
   }
   if(q.status==="EMPTY"){
    ck(Mix.verifyUnit(nv,F,q.receipt,B),"independent empty replay");
    return result("AGREE",{variables:nv,clauses:F.length,inner})
   }
   return result("UNKNOWN",{inner})
  }catch(e){if(e instanceof Mix.Refusal||e instanceof RangeError)return result("UNKNOWN",{inner});throw e}
 }
 // F's own witness is the discrepancy between its Boolean circuit and 0.
 // No truth-table construction in the reduction.
 function cnfCircuit(n,F){
  let gates=[],emit=(op,a,b)=>{let i=n+2+gates.length;gates.push([op,a,b]);return i},out=1;
  for(let c of F){let row=0;
   for(let l of c){let v=Math.abs(l)+1;if(l<0)v=emit(3,v,v);row=emit(14,row,v)}
   out=emit(8,out,row)
  }
  return {gates,out}
 }
 return {compile,evalCode,solve,cnfCircuit}
}
function campaign(K,Mix,enumK){
 let seed=111369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)};
 let stats={queries:0,agree:0,disagree:0,fullUnknown:0,fullUnknownSat:0,fullUnknownUnsat:0,watchedUnknown:0,learnedUnknown:0,learnedRescues:0,watchedRescues:0,unknownCases:[],unknown:0,zero:0,capChecks:0,reduction:0,reductionSat:0,reductionUnsat:0,pointChecks:0,work:0,maxVars:0,maxClauses:0};
 function test(n,A,C,lo,hi,expect=null){
  let points=[];for(let x=lo;x<hi;x++){if(K.evalCode(n,A,x)!==K.evalCode(n,C,x))points.push(x);stats.pointChecks++}
  if(expect!==null)ck(Boolean(points.length)===expect,"literal source reduction");
  let a=K.solve(n,A,C,lo,hi,2000000,"watched"),b=K.solve(n,A,C,lo,hi,2000000,"learned");
  for(let z of [a,b])if(z.status!=="UNKNOWN"){
   ck((z.status==="DISAGREE")===Boolean(points.length),"paid agreement decision");
   if(z.status==="DISAGREE")ck(points.includes(BigInt(z.address)),"actual discrepancy")
  }
  stats.watchedUnknown+=+(a.status==="UNKNOWN");stats.learnedUnknown+=+(b.status==="UNKNOWN");
  stats.learnedRescues+=+(a.status==="UNKNOWN"&&b.status!=="UNKNOWN");
  stats.watchedRescues+=+(b.status==="UNKNOWN"&&a.status!=="UNKNOWN");
  let z=a.status!=="UNKNOWN"?a:b;
  if(z.status==="DISAGREE")stats.disagree++;
  else if(z.status==="AGREE")stats.agree++;
  else{stats.fullUnknown++;stats.fullUnknownSat+=+!!points.length;stats.fullUnknownUnsat+=+!points.length;
   stats.unknownCases.push({n,A,C,lo:String(lo),hi:String(hi),discrepancy:!!points.length,watched:a,learned:b})}
  stats.queries++;stats.work+=a.work+b.work;stats.maxVars=Math.max(stats.maxVars,z.variables??0);stats.maxClauses=Math.max(stats.maxClauses,z.clauses??0);
  for(let cap of [0,64,256]){
   let p=K.solve(n,A,C,lo,hi,cap);ck(p.work<=cap,"shared ledger");
   if(cap===0){ck(p.status==="UNKNOWN","zero cap");stats.zero++}
   if(p.status==="UNKNOWN")stats.unknown++;else {ck((p.status==="DISAGREE")===Boolean(points.length),"no false agreement");if(p.status==="DISAGREE")ck(points.includes(BigInt(p.address)),"small cap discrepancy")}
   stats.capChecks++
  }
 }
 for(let n=1;n<=3;n++){
  let A=[...enumK.tables(n,2).D.values()],N=1<<n;
  for(let t=0;t<80;t++){
   let a=A[rnd(A.length)],b=t%4===0?a:A[rnd(A.length)],lo=rnd(N+1),hi=lo+rnd(N-lo+1);
   test(n,a,b,BigInt(lo),BigInt(hi))
  }
 }
 for(let n=1;n<=6;n++)for(let t=0;t<32;t++){
  let F=seq(rnd(2*n+1)).map(()=>seq(rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));
  let A=K.cnfCircuit(n,F),Z={gates:[],out:0},N=1<<n,sat=false;
  for(let x=0;x<N;x++){let v=Mix.valid(F,BigInt(x));ck(Boolean(K.evalCode(n,A,BigInt(x)))===v,"literal original CNF to circuit");sat||=v;stats.pointChecks++}
  test(n,Z,A,0n,BigInt(N),sat);stats.reduction++;stats.reductionSat+=+sat;stats.reductionUnsat+=+!sat
 }
 ck(stats.agree>0&&stats.disagree>0&&stats.reductionSat>0&&stats.reductionUnsat>0&&stats.queries===stats.agree+stats.disagree+stats.fullUnknown,"controls");
 return stats
}
module.exports={kernel,campaign};
if(require.main===module){let M=require("./check_pnp_mixed_source_certificate_20261129.js");console.log(JSON.stringify(campaign(kernel(M),M,require("./check_pnp_mcsp_antichecker_reference_20261129.js")),null,2))}

// Section62 exact transport of tractable source refutations into C56.
function weldCampaign(S,K,T,C,kernelOnly){
"use strict";
const ck=(x,m="check")=>{if(!x)throw Error(m)},seq=n=>Array.from({length:n},(_,i)=>i),bit=i=>1n<<BigInt(i),key=c=>[...new Set(c)].sort((a,b)=>a-b).join(","),eq=l=>[String(bit(Math.abs(l)-1)),Number(l>0)],neg=([a,b])=>[a,1-b],par=x=>{let z=0;while(x){x&=x-1;z^=1}return z};
function translate(source,receipt){
let lines=[],D=new Map(source.map((c,i)=>[key(c),i])),put=l=>source.length+lines.push(l)-1;
for(let c of receipt.rup){let i=put({rule:"rup",lits:c});D.set(key(c),i)}
if(receipt.tree.tag==="clause"){ck(D.has(""));return {defs:[],root:{lines,end:{tag:"conflict",line:D.get("")}}}}
ck(receipt.tree.tag==="xor","unsupported M53 fragment");
let mask=BigInt(receipt.tree.mask),sum=null,ref=null;
for(let [j,row] of receipt.rows.entries())if(mask&bit(j)){
let {ids,b}=row,e=[String(ids.reduce((a,v)=>a|bit(v-1),0n)),b];
function prove(d,x,lits){
if(d===ids.length){let a=[...lits.map(eq),e];if(par(x)===b)return put({rule:"taut",C:a});let i=D.get(key(lits));ck(i!==undefined,"parity source");return put({rule:"weaken",from:i,C:a})}
let v=ids[d],i=prove(d+1,x,[...lits,v]),k=prove(d+1,x|(1<<d),[...lits,-v]);return put({rule:"resolve",left:i,right:k,pivot:eq(v)})}
let q=prove(0,0,[]);
if(sum===null){sum=e;ref=q;continue}
if(sum[0]==="0"){ck(sum[1]===0);sum=e;ref=q;continue}
if(sum[0]===e[0]){if(sum[1]!==e[1]){let z=put({rule:"resolve",left:ref,right:q,pivot:sum});return {defs:[],root:{lines,end:{tag:"conflict",line:z}}}}sum=["0",0];ref=put({rule:"taut",C:[sum]});continue}
let out=[String(BigInt(sum[0])^BigInt(e[0])),sum[1]^e[1]],a=put({rule:"taut",C:[neg(sum),neg(e),out]}),bref=put({rule:"resolve",left:ref,right:a,pivot:sum});ref=put({rule:"resolve",left:q,right:bref,pivot:e});sum=out;
}
ck(sum&&sum[0]==="0"&&sum[1]===1,"xor conclusion");let z=put({rule:"weaken",from:ref,C:[]});return {defs:[],root:{lines,end:{tag:"conflict",line:z}}}
}
if(kernelOnly)return {translate};
let stats={cases:0,lines:0,work:0,byKind:{},large:[],tamper:0},seed=6101,rnd=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
function check(n,L,F,kind,large=false){let Q=S.solve(n,L,F,kind);if(Q.status!=="UNSAT")return;let {source,receipt}=T.translate(n,L,F,Q),P=translate(source,receipt),r=C.verify(n,source,P,30000000);ck(r.status==="VERIFIED",JSON.stringify(r));if(large)stats.large.push({kind,n,sourceClauses:source.length,lines:r.lines,work:r.work,proof:P});else{stats.cases++;stats.lines+=r.lines;stats.work+=r.work;stats.byKind[kind]=(stats.byKind[kind]||0)+1;let bad={...P,root:{...P.root,end:{tag:"conflict",line:-1}}};ck(C.verify(n,source,bad,30000000).status==="REJECTED");stats.tamper++}}
for(let kind of ["zero","one","horn","dual","bijunctive","affine"]){let candidates=[];for(let z=0;z<256;z++){let R=seq(8).filter(x=>z>>x&1);if(S.classify(3,R).classes.includes(kind))candidates.push({k:3,R})}
for(let j=0;j<48;j++){let n=1+rnd(8),L=seq(3).map(()=>candidates[rnd(candidates.length)]),F=seq(1+rnd(16)).map(()=>({r:rnd(L.length),ids:seq(3).map(()=>rnd(n))}));check(n,L,F,kind)}}
for(let kind of ["horn","dual","bijunctive","affine"]){let n=256,L=[{k:1,R:[1]},{k:1,R:[0]},{k:2,R:kind==="affine"?[0,3]:kind==="dual"?[0,1,3]:[0,2,3]}],F=[{r:kind==="dual"?1:0,ids:[0]},{r:kind==="dual"?0:1,ids:[n-1]},...seq(n-1).map(i=>({r:2,ids:[i,i+1]}))];check(n,L,F,kind,true)}
return {status:"PASS",stats,scope:"Section61 same original CNF receipts translated to C56 explicit RUP and parity lines; selected affine clauses compiled via truth-table resolution; no new axioms"};
}
const deps=['./check_pnp_schaefer_reference_20261129.js','./check_pnp_mixed_source_certificate_20261129.js','./check_pnp_schaefer_mixed_weld_20261129.js','./check_pnp_c56_compositional_20261129.js'].map(p=>require(p));
if(require.main===module)console.log(JSON.stringify(weldCampaign(...deps),null,2));
module.exports=weldCampaign(...deps,true);

// Section61 original relation CNF to existing M53 RUP/affine certificate transport.
function transportCampaign(S,K,kernelOnly){
"use strict";
const seq=n=>Array.from({length:n},(_,i)=>i),ck=(v,m)=>{if(!v)throw Error(m||"check")},bit=i=>1n<<BigInt(i),key=c=>[...c].sort((a,b)=>a-b).join(",");
function translate(n,L,F,Q){
ck(S.verify(n,L,F,Q)&&Q.status==="UNSAT","source receipt");
let scopes=[],source=[],rup=[],D=new Set();
for(let {r,ids} of F){let I=[...new Set(ids)].sort((a,b)=>a-b),B=new Set();for(let x=0;x<2**I.length;x++){let y=0n;for(let j=0;j<I.length;j++)if(x>>j&1)y|=bit(I[j]);if(!S.valid(L,[{r,ids}],y)){let c=I.map((v,j)=>x>>j&1?-v-1:v+1);source.push(c);B.add(key(c));D.add(key(c))}}scopes.push({I,B})}
function add(c){let k=key(c);if(!D.has(k)){rup.push(c);D.add(k)}}
function derive(i,c){let {I,B}=scopes[i],J=I.filter(v=>!c.some(l=>Math.abs(l)===v+1));function go(j,d){if(j===J.length){ck(B.has(key(d)),"local entailed source");return}let v=J[j]+1;go(j+1,[...d,v]);go(j+1,[...d,-v]);add(d)}go(0,c)}
let C=S.compile(n,L,F,Q.kind),rows=[],tree;
if(Q.kind==="affine"){
let mask=BigInt(Q.proof.mask);
for(let j=0;j<C.A.length;j++)if(mask&bit(j)){let [a,b]=C.A[j],ids=seq(n).filter(i=>a&bit(i)).map(i=>i+1);if(!ids.length){if(b){derive(C.origin[j],[]);tree={tag:"clause",i:source.length+rup.findIndex(c=>!c.length),e:[]};if(D.has("")&&rup.findIndex(c=>!c.length)<0)tree.i=source.findIndex(c=>!c.length);break}continue}
for(let c of K.clauses(ids,b))derive(C.origin[j],c);rows.push({ids,b})}
if(!tree)tree={tag:"xor",mask:String(bit(rows.length)-1n)};
}else{
for(let j=0;j<C.C.length;j++)derive(C.origin[j],C.C[j]);
if(Q.kind==="bijunctive"&&Q.proof.empty===undefined){let v=Q.proof.i+1;add([v]);add([-v])}
add([]);let i=source.findIndex(c=>!c.length);tree={tag:"clause",i:i>=0?i:source.length+rup.findIndex(c=>!c.length),e:[]}
}
return {source,receipt:{rows,rup,tree}};
}
if(kernelOnly)return {translate};
let seed=6101,rnd=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n},stats={cases:0,sourceClauses:0,rup:0,affineRows:0,replayWork:0,tamper:0,byKind:{},large:[]};
for(let kind of ["zero","one","horn","dual","bijunctive","affine"]){let candidates=[];for(let z=0;z<256;z++){let R=seq(8).filter(x=>z>>x&1);if(S.classify(3,R).classes.includes(kind))candidates.push({k:3,R})}
for(let j=0;j<48;j++){let n=1+rnd(8),L=seq(3).map(()=>candidates[rnd(candidates.length)]),F=seq(1+rnd(16)).map(()=>({r:rnd(L.length),ids:seq(3).map(()=>rnd(n))})),Q=S.solve(n,L,F,kind);if(Q.status!=="UNSAT")continue;let {source,receipt}=translate(n,L,F,Q),B=new K.Work(10000000);ck(K.verify(n,source,receipt,B),"mixed replay "+kind);stats.cases++;stats.sourceClauses+=source.length;stats.rup+=receipt.rup.length;stats.affineRows+=receipt.rows.length;stats.replayWork+=10000000-B.left;stats.byKind[kind]=(stats.byKind[kind]||0)+1;ck(!K.verify(n,source,{...receipt,tree:{tag:"xor",mask:"0"}},new K.Work(10000000)));stats.tamper++}}
for(let kind of ["horn","dual","bijunctive","affine"]){let n=256,L=[{k:1,R:[1]},{k:1,R:[0]},{k:2,R:kind==="affine"?[0,3]:kind==="dual"?[0,1,3]:[0,2,3]}],F=[{r:kind==="dual"?1:0,ids:[0]},{r:kind==="dual"?0:1,ids:[n-1]},...seq(n-1).map(i=>({r:2,ids:[i,i+1]}))];let Q=S.solve(n,L,F,kind),{source,receipt}=translate(n,L,F,Q),B=new K.Work(10000000);ck(K.verify(n,source,receipt,B),"large replay");stats.large.push({kind,n,sourceClauses:source.length,rup:receipt.rup.length,rows:receipt.rows.length,work:10000000-B.left,receipt})}
return {status:"PASS",stats,scope:"explicit local relation CNF, RUP compilation and existing M53 source checker; affine combination selected original consequences; fixed arity <=3 controls"};
}
if(require.main===module)console.log(JSON.stringify(transportCampaign(require('./check_pnp_schaefer_reference_20261129.js'),require('./check_pnp_mixed_source_certificate_20261129.js')),null,2));
module.exports=transportCampaign(require('./check_pnp_schaefer_reference_20261129.js'),require('./check_pnp_mixed_source_certificate_20261129.js'),true);

// Section62 binary capacity compiled to frozen C56 definitions, resolution and CP.
function binaryCampaign(C,kernelOnly){
"use strict";
const seq=n=>Array.from({length:n},(_,i)=>i),bit=i=>1n<<BigInt(i-1),eq=l=>[String(bit(Math.abs(l))),Number(l>0)],ck=(x,m="check")=>{if(!x)throw Error(m)};
function produce(l){
let h=2**l,p=h+1,n=p*l,defs=[],F=[],source=new Map(),k=(i,j,t)=>[i,j,t].join(","),v=(i,b)=>i*l+b+1,y=(i,t)=>n+i*h+t+1,L=(i,t)=>seq(l).map(b=>t>>b&1?v(i,b):-v(i,b));
for(let i=0;i<p;i++)for(let j=i+1;j<p;j++)for(let t=0;t<h;t++){source.set(k(i,j,t),F.length);F.push([...L(i,t),...L(j,t)].map(x=>-x))}
for(let i=0;i<p;i++)for(let t=0;t<h;t++)defs.push({kind:"and",lits:L(i,t)});
let base=F.length+defs.length*(l+1),lines=[],put=x=>base+lines.push(x)-1,axiom=(i,t,b)=>F.length+(i*h+t)*(l+1)+b,demands=[],exclude=new Map();
for(let i=0;i<p;i++){
let all=seq(h).map(t=>eq(y(i,t)));
function rec(b,t){if(b===l)return put({rule:"weaken",from:axiom(i,t,l),C:[...all,...L(i,t).map(x=>eq(-x))]});let a=rec(b+1,t),z=rec(b+1,t|(1<<b));return put({rule:"resolve",left:a,right:z,pivot:eq(v(i,b))})}
demands.push(rec(0,0))}
for(let t=0;t<h;t++)for(let i=0;i<p;i++)for(let j=i+1;j<p;j++){let a=source.get(k(i,j,t));for(let q of [i,j])for(let b=0;b<l;b++)a=put({rule:"resolve",left:a,right:axiom(q,t,b),pivot:eq(-L(q,t)[b])});exclude.set(k(i,j,t),a)}
let P=C.php(h),map=[...demands];for(let t=0;t<h;t++)for(let i=0;i<p;i++)for(let j=i+1;j<p;j++)map.push(exclude.get(k(i,j,t)));
ck(map.length===P.F.length,"source correspondence");
for(let line of P.P.root.lines){let q={...line};for(let name of ["from","left","right"])if(name in q)q[name]=map[q[name]];map.push(put(q))}
return {n,F,P:{defs,root:{lines,end:{tag:"conflict",line:map[P.P.root.end.line]}}},h,p}
}
if(kernelOnly)return {produce};
let cases=[],negative=0;for(let l of [1,2,3,4]){let {n,F,P,h,p}=produce(l),R=C.verify(n,F,P,30000000);ck(R.status==="VERIFIED",JSON.stringify(R));cases.push({l,h,p,n,clauses:F.length,definitions:P.defs.length,lines:R.lines,work:R.work,proofBytes:JSON.stringify(P).length});let bad=JSON.parse(JSON.stringify(P));bad.defs[0].lits[0]*=-1;ck(C.verify(n,F,bad,30000000).status==="REJECTED");negative++}
return {status:"PASS",cases,negative,scope:"C56 restricted flat indicator definitions, explicit original collision resolution and actual CP pigeonhole derivation; no new rule"};
}
if(require.main===module)console.log(JSON.stringify(binaryCampaign(require('./check_pnp_c56_compositional_20261129.js')),null,2));
module.exports=binaryCampaign(require('./check_pnp_c56_compositional_20261129.js'),true);

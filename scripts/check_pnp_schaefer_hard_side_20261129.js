// Classical Schaefer hard side via finite clone and canonical pp gadgets.
function hardCampaign(S,kernelOnly){
"use strict";
const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m="check")=>{if(!x)throw Error(m)},bit=i=>1n<<BigInt(i),E=[1,2,4],P=[170,204,240],targets=[136,238,232,150];
function compose(f,a,b,c){let z=0;for(let j=0;j<8;j++)z|=((f>>((a>>j&1)+2*(b>>j&1)+4*(c>>j&1)))&1)<<j;return z}
function clone(f){let D=new Map(P.map((a,i)=>[a,{op:"projection",i}])),A=P.slice();for(let i=0;i<A.length;i++){for(let j=0;j<A.length;j++)for(let k=0;k<A.length;k++){for(let [a,b,c] of [[A[i],A[j],A[k]],[A[j],A[i],A[k]],[A[j],A[k],A[i]]]){let z=compose(f,a,b,c);if(!D.has(z)){D.set(z,{op:"compose",args:[a,b,c]});A.push(z)}}}let t=targets.find(x=>D.has(x));if(t!==undefined){let used=new Set(),lines=[];function visit(x){if(used.has(x))return;let q=D.get(x);if(q.args)q.args.forEach(visit);used.add(x);lines.push({table:x,...q})}visit(t);return {target:t,lines}}}return null}
function checkClone(f,R){let D=new Set();for(let l of R.lines){if(l.op==="projection"){if(P[l.i]!==l.table)return false}else{if(!l.args.every(x=>D.has(x))||compose(f,...l.args)!==l.table)return false}D.add(l.table)}return D.has(R.target)&&targets.includes(R.target)}
function relation(L,r,ids,x){return L[r].R.includes(ids.reduce((s,v,j)=>s+((x>>BigInt(v)&1n)?2**j:0),0))}
function evalF(L,F,x){return F.every(({r,ids})=>relation(L,r,ids,x))}
function make(L){
ck(L.every(r=>r.R.length>0),"nonempty relations only");
let C=L.map(r=>S.classify(r.k,r.R)),classes=["zero","one","horn","dual","bijunctive","affine"].filter(k=>C.every(q=>q.classes.includes(k)));if(classes.length)return {status:"TRACTABLE",classes};
let F=[],seen=new Set();function add(r,ids){let k=r+":"+ids.join(",");if(!seen.has(k)){seen.add(k);F.push({r,ids})}}
for(let [r,{k,R}] of L.entries())for(let a of R)for(let b of R)for(let c of R)add(r,seq(k).map(j=>(a>>j&1)+2*(b>>j&1)+4*(c>>j&1)));
let pins=[];let zero=C.findIndex(q=>!q.classes.includes("zero")),one=C.findIndex(q=>!q.classes.includes("one"));for(let r of [zero,one]){let {k,R}=L[r];pins.push({r,ids:seq(k).map(j=>R[0]>>j&1)})}
let oriented=false;for(let [r,{k,R}] of L.entries()){let a=R.find(x=>!R.includes(x^((1<<k)-1)));if(a!==undefined){pins.push({r,ids:seq(k).map(j=>a>>j&1)});oriented=true;break}}
let Q={status:"HARD_TEMPLATE",F,pins,oriented,outputs:E};return Q}
function verifyTemplate(L,Q){let outs=new Set(),rev=new Set(),pinAllowed=[];for(let x=0n;x<4n;x++)if(evalF(L,Q.pins,x))pinAllowed.push(Number(x));ck(pinAllowed.join()===(Q.oriented?"2":"1,2"),"pin relation");for(let x=0n;x<256n;x++)if(evalF(L,Q.F,x)){let a=Number(x&1n),b=Number(x>>7n&1n),y=E.reduce((s,v,j)=>s+Number(x>>BigInt(v)&1n)*2**j,0);if(!a&&b)outs.add(y);if(a&&!b)rev.add(y)}
ck([...outs].sort().join()==="1,2,4","forward projection");if(!Q.oriented)ck([...rev].sort().join()==="3,5,6","reverse projection");return {normal:[...outs],reverse:[...rev],pins:pinAllowed}}
function oneInThree(n,F){let next=2*n+2,z=2*n,o=z+1,C=[[z,z,o]],neg=v=>v<n?v+n:v-n;
for(let i=0;i<n;i++)C.push([i,i+n,z]);
for(let c of F){ck(c.length===3);let s=seq(3).map(()=>next++);C.push(s);for(let j=0;j<3;j++){let l=c[j],v=l>0?l-1:n-l-1;C.push([s[j],neg(v),next++])}}
return {n:next,C}}
function reduce(L,Q,n,C){let a=n,b=n+1,next=n+2,F=Q.pins.map(({r,ids})=>({r,ids:ids.map(i=>i?b:a)})),gadgets=[];
for(let c of C){let map=seq(8).map(i=>i===0?a:i===7?b:E.includes(i)?c[E.indexOf(i)]:next++);gadgets.push(map);for(let {r,ids} of Q.F)F.push({r,ids:ids.map(i=>map[i])})}return {n:next,F,gadgets,a,b}}
function validCNF(F,x){return F.every(c=>c.some(l=>Boolean(x&bit(Math.abs(l)-1))===(l>0)))}
function extend3(n,F,x){if(!validCNF(F,x))return null;let Q=oneInThree(n,F),y=x|bit(2*n+1);for(let i=0;i<n;i++)if(!(x&bit(i)))y|=bit(n+i);let next=2*n+2;for(let c of F){let j=c.findIndex(l=>Boolean(x&bit(Math.abs(l)-1))===(l>0));y|=bit(next+j);next+=3;for(let i=0;i<3;i++){let b=Number(Boolean(x&bit(Math.abs(c[i])-1))===(c[i]>0));if(b&&i!==j)y|=bit(next);next++}}ck(Q.C.every(c=>c.reduce((s,v)=>s+Number(y>>BigInt(v)&1n),0)===1),"one-in-three extension");return y}
function reopen(L,Q,n,C,R,y,reverse=false){let x=y|(reverse?bit(R.a):bit(R.b));if(reverse)x^=bit(n)-1n;
for(let [i,c] of C.entries()){let j=c.findIndex(v=>y&bit(v));ck(j>=0&&c.filter(v=>y&bit(v)).length===1);for(let t=0;t<8;t++){let b=Boolean(t&(1<<j))!==reverse,v=R.gadgets[i][t];if(b)x|=bit(v)}}
ck(evalF(L,R.F,x),"original target");return x}
function dispatch(n,L,F){
let index=F.findIndex(c=>L[c.r].R.length===0);
if(index>=0)return {status:"UNSAT",proof:{emptyConstraint:index}};
let kept=L.map((r,i)=>r.R.length?i:-1).filter(i=>i>=0),J=new Map(kept.map((i,j)=>[i,j])),L1=kept.map(i=>L[i]),F1=F.map(c=>({...c,r:J.get(c.r)})),Q=make(L1);
if(Q.status==="TRACTABLE"){let R=S.solve(n,L1,F1);ck(S.verify(n,L1,F1,R));if(R.status==="SAT")ck(evalF(L,F,BigInt(R.x)));return {...R,relationMap:kept}}
return {status:"RESIDUAL",template:Q,relationMap:kept};
}
if(kernelOnly)return {make,verifyTemplate,oneInThree,reduce,extend3,reopen,evalF,dispatch};
let stats={idempotentOperations:0,cloneReceipts:[],singleLanguages:0,hardSingles:0,mixedLanguages:0,hardMixed:0,templates:0,templatePoints:0,reductions:0,sourceAssignments:0,extensions:0,reverseExtensions:0,maxTemplateClauses:0,hardEmptyControl:0};
for(let f=0;f<256;f++)if(!(f&1)&&(f&128)&&!P.includes(f)){let R=clone(f);ck(R&&checkClone(f,R),"idempotent clone "+f);stats.idempotentOperations++;stats.cloneReceipts.push({f,...R})}
let relations=seq(255).map(i=>({k:3,R:seq(8).filter(x=>(i+1)>>x&1)})),hard=[];
for(let r of relations){let L=[r],Q=make(L);stats.singleLanguages++;if(Q.status==="HARD_TEMPLATE"){verifyTemplate(L,Q);hard.push([L,Q]);stats.hardSingles++;stats.templates++;stats.templatePoints+=256;stats.maxTemplateClauses=Math.max(stats.maxTemplateClauses,Q.F.length)}}
let seed=6201,rnd=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
for(let i=0;i<128;i++){let L=seq(2+rnd(3)).map(()=>relations[rnd(relations.length)]),Q=make(L);stats.mixedLanguages++;if(Q.status==="HARD_TEMPLATE"){verifyTemplate(L,Q);hard.push([L,Q]);stats.hardMixed++;stats.templates++;stats.templatePoints+=256;stats.maxTemplateClauses=Math.max(stats.maxTemplateClauses,Q.F.length)}}
for(let i=0;i<96;i++){let n=2+rnd(5),F=seq(1+rnd(8)).map(()=>seq(3).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),A=oneInThree(n,F),[L,Q]=hard[i%hard.length],R=reduce(L,Q,A.n,A.C);stats.reductions++;
for(let x=0n;x<bit(n);x++){let y=extend3(n,F,x);ck((y!==null)===validCNF(F,x));stats.sourceAssignments++;if(y===null)continue;reopen(L,Q,A.n,A.C,R,y);stats.extensions++;if(!Q.oriented){reopen(L,Q,A.n,A.C,R,y,true);stats.reverseExtensions++}}}
let r=relations.find(r=>S.classify(r.k,r.R).classes.join()==="zero");ck(r,"zero-only language");let L=[{k:1,R:[]},r],F=[{r:1,ids:[0,1,2]}];
ck(S.solve(3,L,F).status==="RESIDUAL");let u=dispatch(3,L,F);ck(u.status==="SAT"&&u.x==="0"&&evalF(L,F,0n));let v=dispatch(3,L,[...F,{r:0,ids:[0]}]);ck(v.status==="UNSAT"&&v.proof.emptyConstraint===1);stats.hardEmptyControl=2;
return {status:"PASS",stats,scope:"finite ternary idempotent clone certificates, canonical pp exact-one gadgets, shared pin orientation, 3CNF-to-positive-exact-one reduction; source witness extensions; no general SAT speedup"};
}
if(require.main===module)console.log(JSON.stringify(hardCampaign(require('./check_pnp_schaefer_reference_20261129.js')),null,2));
module.exports=hardCampaign(require('./check_pnp_schaefer_reference_20261129.js'),true);

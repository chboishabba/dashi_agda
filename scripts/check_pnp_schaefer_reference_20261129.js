// Classical Schaefer tractable cases; exact local source compilation and receipt replay.
function schaeferCampaign(kernelOnly){
"use strict";
const seq=n=>Array.from({length:n},(_,i)=>i),bit=i=>1n<<BigInt(i),ck=(x,m="check")=>{if(!x)throw Error(m)},par=x=>{let p=0;while(x){x&=x-1n;p^=1}return p};
const kinds=["zero","one","horn","dual","bijunctive","affine"];
function classify(k,R){ck(k>=0&&k<=8&&R.every(x=>Number.isInteger(x)&&x>=0&&x<2**k));let S=new Set(R),bad={};
if(!S.has(0))bad.zero=[0];if(!S.has(2**k-1))bad.one=[2**k-1];
for(let x of S)for(let y of S){if(!S.has(x&y)&&!bad.horn)bad.horn=[x,y,x&y];if(!S.has(x|y)&&!bad.dual)bad.dual=[x,y,x|y];for(let z of S){let a=(x&y)|(x&z)|(y&z),b=x^y^z;if(!S.has(a)&&!bad.bijunctive)bad.bijunctive=[x,y,z,a];if(!S.has(b)&&!bad.affine)bad.affine=[x,y,z,b]}}
return {classes:kinds.filter(t=>!bad[t]),bad}}
function local(k,R,kind){let C=[],A=[];
if(kind==="affine"){for(let a=0;a<2**k;a++)for(let b=0;b<2;b++)if(R.every(x=>par(BigInt(x&a))===b))A.push([a,b]);return {A}}
for(let z=0;z<3**k;z++){let q=z,c=[],p=0,m=0;for(let i=0;i<k;i++){let v=q%3;q=Math.floor(q/3);if(v===1){c.push(i+1);p++}if(v===2){c.push(-i-1);m++}}
if((kind==="horn"&&p>1)||(kind==="dual"&&m>1)||(kind==="bijunctive"&&p+m>2))continue;
if(R.every(x=>c.some(l=>Boolean(x&(1<<(Math.abs(l)-1)))===(l>0))))C.push(c)}
return {C}}
function norm(c){let s=new Set(c);if([...s].some(l=>s.has(-l)))return null;return [...s].sort((a,b)=>a-b)}
function compile(n,L,F,kind){let C=[],A=[],origin=[],T=L.map(r=>local(r.k,r.R,kind));
for(let [i,{r,ids}] of F.entries()){ck(L[r]&&ids.length===L[r].k&&ids.every(v=>Number.isInteger(v)&&v>=0&&v<n));
if(kind==="affine"){for(let [a,b] of T[r].A){let x=0n;for(let j=0;j<ids.length;j++)if(a>>j&1)x^=bit(ids[j]);A.push([x,b]);origin.push(i)}}else for(let c of T[r].C){let d=norm(c.map(l=>Math.sign(l)*(ids[Math.abs(l)-1]+1)));if(d!==null){C.push(d);origin.push(i)}}}
return {C,A,origin}}
function valid(L,F,x){return F.every(({r,ids})=>L[r].R.includes(ids.reduce((s,v,j)=>s+(x&bit(v)?2**j:0),0)))}
function horn(n,C,dual){let D=dual?C.map(c=>c.map(l=>-l)):C,x=0n,steps=[];
for(let j=0;j<=n;j++){let changed=false;for(let i=0;i<D.length;i++){let c=D[i],head=c.find(l=>l>0),N=c.filter(l=>l<0);if(N.every(l=>x&bit(-l-1))){if(head===undefined)return {status:"UNSAT",proof:{steps,conflict:i}};if(!(x&bit(head-1))){x|=bit(head-1);steps.push(i);changed=true}}}if(!changed)return {status:"SAT",x:String(dual?x^(bit(n)-1n):x)}}throw Error("closure")}
function graph(n,C){let E=seq(2*n).map(()=>[]),v=l=>2*(Math.abs(l)-1)+Number(l<0);
for(let i=0;i<C.length;i++){let c=C[i];if(!c.length)return {empty:i};let a=v(c[0]),b=v(c.at(-1));E[a^1].push([b,i]);E[b^1].push([a,i])}return {E}}
function path(E,s,t){let Q=[s],P=new Map([[s,null]]);for(let j=0;j<Q.length&&!P.has(t);j++)for(let [v,i] of E[Q[j]])if(!P.has(v)){P.set(v,[Q[j],i]);Q.push(v)}if(!P.has(t))return null;let R=[];while(t!==s){let [u,i]=P.get(t);R.push([u,t,i]);t=u}return R.reverse()}
function contradiction(n,C){let G=graph(n,C);if(G.empty!==undefined)return {empty:G.empty};for(let i=0;i<n;i++){let p=path(G.E,2*i,2*i+1),q=path(G.E,2*i+1,2*i);if(p&&q)return {i,p,q}}return null}
function two(n,C){let bad=contradiction(n,C);if(bad)return {status:"UNSAT",proof:bad};let D=C.slice(),x=0n;for(let i=0;i<n;i++){let d=[-i-1];if(contradiction(n,[...D,d])){D.push([i+1]);x|=bit(i)}else D.push(d)}return {status:"SAT",x:String(x)}}
function affine(n,A){let M=new Map();for(let i=0;i<A.length;i++){let [a,b]=A[i],p=bit(i);while(a){let j=a.toString(2).length-1;if(!M.has(j)){M.set(j,[a,b,p]);break}let [c,d,q]=M.get(j);a^=c;b^=d;p^=q}if(!a&&b)return {status:"UNSAT",proof:{mask:String(p)}}}
let x=0n;for(let [j,[a,b]] of [...M].sort((a,b)=>a[0]-b[0]))if(par(a&x)!==b)x|=bit(j);return {status:"SAT",x:String(x)}}
function solve(n,L,F,force){let C=L.map(r=>classify(r.k,r.R)),classes=kinds.filter(k=>C.every(x=>x.classes.includes(k))),kind=force||classes[0];if(!classes.includes(kind))return {status:"RESIDUAL",classes,obstructions:C.map(x=>x.bad)};
let q=kind==="zero"||kind==="one"?{status:"SAT",x:String(kind==="zero"?0n:bit(n)-1n)}:(()=>{let D=compile(n,L,F,kind);return kind==="affine"?affine(n,D.A):kind==="bijunctive"?two(n,D.C):horn(n,D.C,kind==="dual")})();
return {...q,kind,classes}}
function verify(n,L,F,Q){try{
if(!kinds.includes(Q.kind)||!L.every(r=>classify(r.k,r.R).classes.includes(Q.kind)))return false;
if(Q.status==="SAT"){let x=BigInt(Q.x);return x>=0n&&x<bit(n)&&valid(L,F,x)}
if(Q.status!=="UNSAT")return false;let {C,A}=compile(n,L,F,Q.kind),p=Q.proof;
if(Q.kind==="affine"){let t=BigInt(p.mask);if(t<=0n||t>>BigInt(A.length))return false;let a=0n,b=0;for(let i=0;i<A.length;i++)if(t&bit(i)){a^=A[i][0];b^=A[i][1]}return a===0n&&b===1}
if(Q.kind==="bijunctive"){if(p.empty!==undefined)return C[p.empty]?.length===0;let G=graph(n,C);function check(P,s,t){for(let [u,v,i] of P){if(u!==s||!G.E[u]?.some(([w,j])=>w===v&&i===j))return false;s=v}return s===t}return Number.isInteger(p.i)&&p.i>=0&&p.i<n&&check(p.p,2*p.i,2*p.i+1)&&check(p.q,2*p.i+1,2*p.i)}
if(Q.kind==="horn"||Q.kind==="dual"){let D=Q.kind==="dual"?C.map(c=>c.map(l=>-l)):C,x=0n;for(let i of p.steps){let c=D[i],head=c?.find(l=>l>0);if(!head||x&bit(head-1)||!c.filter(l=>l<0).every(l=>x&bit(-l-1)))return false;x|=bit(head-1)}let c=D[p.conflict];return !!c&&c.every(l=>l<0&&Boolean(x&bit(-l-1)))}
return false}catch(e){return false}}
if(kernelOnly)return {classify,local,compile,solve,verify,valid};
let S={relations:0,relationChecks:0,closureCounts:{},systems:0,sat:0,unsat:0,points:0,tamper:0,large:[],residual:0},seed=6101;
function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
for(let k=0;k<=3;k++){let N=2**k,counts=Object.fromEntries(kinds.map(t=>[t,0]));for(let z=0;z<2**N;z++){let R=seq(N).filter(x=>z>>x&1),C=classify(k,R);S.relations++;for(let t of kinds){if(C.classes.includes(t)){counts[t]++;if(t==="zero"||t==="one")continue;let D=local(k,R,t);for(let x=0;x<N;x++){let a=t==="affine"?D.A.every(([a,b])=>par(BigInt(a&x))===b):D.C.every(c=>c.some(l=>Boolean(x&(1<<(Math.abs(l)-1)))===(l>0)));ck(a===R.includes(x),"local exact");S.relationChecks++}}else ck(C.bad[t]!==undefined)}}S.closureCounts[k]=counts}
for(let kind of kinds){let candidates=[];for(let z=0;z<256;z++){let R=seq(8).filter(x=>z>>x&1);if(classify(3,R).classes.includes(kind))candidates.push({k:3,R})}
for(let j=0;j<48;j++){let n=1+rnd(8),L=seq(3).map(()=>candidates[rnd(candidates.length)]),F=seq(1+rnd(16)).map(()=>({r:rnd(L.length),ids:seq(3).map(()=>rnd(n))})),Q=solve(n,L,F,kind),exists=false;for(let x=0n;x<bit(n);x++){exists=valid(L,F,x)||exists;S.points++}ck(Q.status===(exists?"SAT":"UNSAT")&&verify(n,L,F,Q),"solver");S.systems++;if(exists)S.sat++;else{S.unsat++;let bad={...Q,proof:kind==="affine"?{mask:"0"}:kind==="bijunctive"?{i:n,p:[],q:[]}:{steps:[],conflict:-1}};ck(!verify(n,L,F,bad),"tamper");S.tamper++}}}
for(let kind of ["horn","dual","bijunctive","affine"]){let n=256,L=[{k:1,R:[1]},{k:1,R:[0]},{k:2,R:kind==="affine"?[0,3]:kind==="dual"?[0,1,3]:[0,2,3]}],F=[{r:kind==="dual"?1:0,ids:[0]},{r:kind==="dual"?0:1,ids:[n-1]},...seq(n-1).map(i=>({r:2,ids:[i,i+1]}))];let Q=solve(n,L,F,kind);ck(Q.status==="UNSAT"&&verify(n,L,F,Q),"large");S.large.push({kind,n,constraints:F.length,proofBytes:JSON.stringify(Q.proof).length})}
let L=[{k:3,R:[1,2,4]}],Q=solve(3,L,[{r:0,ids:[0,1,2]}]);ck(Q.status==="RESIDUAL"&&Q.classes.length===0);S.residual++;
return {status:"PASS",stats:S,scope:"fixed finite explicit Boolean relations; six tractable class reference algorithms, local truth-table compilation, source-relative witnesses/UNSAT receipts; non-Schaefer residual not a hardness proof"};
}
if(require.main===module)console.log(JSON.stringify(schaeferCampaign(),null,2));
module.exports=schaeferCampaign(true);

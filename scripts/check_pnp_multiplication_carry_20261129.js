// Section56 actual gate relation and full-adder discovery, root-order DPLL and RUP.
function carryCampaign(K){
"use strict";
const ck=(x,m="check")=>{if(!x)throw Error(m)},seq=n=>Array.from({length:n},(_,i)=>i),norm=c=>[...new Set(c)].sort((a,b)=>a-b),key=c=>norm(c).join(",");
class Refusal extends Error{}
class Work{constructor(cap){this.cap=cap;this.left=cap}pay(n){if(n>this.left||!Number.isSafeInteger(n)||n<0)throw new Refusal();this.left-=n}}
function decode(n,F,W){
let D=new Map(),unit=new Map();W.pay(n+F.reduce((s,c)=>s+c.length+1,0));
for(let c0 of F){let c=norm(c0);if(c.some(l=>c.includes(-l)))continue;let v=[...new Set(c.map(Math.abs))].sort((a,b)=>a-b);if(v.length===1){unit.set(v[0],Number(c[0]>0));continue}if(v.length<2||v.length>3)continue;let s=v.join(",");if(!D.has(s))D.set(s,{v,C:[]});D.get(s).C.push(c)}
let G=new Map();
for(let {v,C} of D.values()){let o=v.at(-1),u=v.slice(0,-1),tab=[];for(let a=0;a<1<<u.length;a++){let ok=[];for(let b of [0,1]){W.pay(1+C.reduce((s,c)=>s+c.length,0));if(C.every(c=>c.some(l=>{let z=Math.abs(l)===o?b:(a>>u.indexOf(Math.abs(l)))&1;return z===Number(l>0)})))ok.push(b)}if(ok.length!==1)break;tab.push(ok[0])}
if(tab.length===1<<u.length&&!G.has(o))G.set(o,{o,u,tab,C})}
let roots=seq(n).map(i=>i+1).filter(i=>!G.has(i)&&!unit.has(i));
let op=(r,t)=>r&&r.u.length===2&&r.tab.join("")===t,find=(a,b,t)=>[...G.values()].find(r=>op(r,t)&&r.u.includes(a)&&r.u.includes(b)),adders=[];
for(let r of G.values())if(op(r,"0111")){
let x=G.get(r.u[0]),y=G.get(r.u[1]);if(!op(x,"0001")||!op(y,"0001"))continue;
for(let [A,B] of [[x,y],[y,x]]){let t=find(...A.u,"0110");if(!t||!B.u.includes(t.o))continue;let c=B.u.find(i=>i!==t.o),s=find(t.o,c,"0110");if(!s||new Set([...A.u,c]).size!==3)continue;
for(let m=0;m<8;m++){let [a,b,d]=seq(3).map(i=>m>>i&1),q=new Map([[A.u[0],a],[A.u[1],b],[c,d]]);for(let z of [t,A,B,s,r].sort((a,b)=>a.o-b.o)){ck(z.u.every(i=>q.has(i)),"acyclic local");q.set(z.o,z.tab[z.u.reduce((m,i,j)=>m+(q.get(i)<<j),0)])}ck(q.get(s.o)+2*q.get(r.o)===a+b+d,"integer carry")}
adders.push({inputs:[...A.u,c],sum:s.o,carry:r.o,local:[t,A,B,s,r].flatMap(z=>z.C)});break}
}
return {roots,gates:G.size,adders,unit:unit.size}
}
function solve(n,F,cap,arith=false){
let W=new Work(cap),stats={nodes:0,unit:0,conflicts:0},R=[],stage="decode",geo=null;
try{
geo=decode(n,F,W);stage="arithmetic";let additions=[],hints=[],keys=new Set(F.map(key)),sourceIds=new Map(F.map((c,i)=>[key(c),i]));
function localRUP(C,c){let a=new Map(c.map(l=>[Math.abs(l),Number(l<0)]));while(true){let changed=false;for(let d of C){W.pay(1+d.length);if(d.some(l=>a.get(Math.abs(l))===Number(l>0)))continue;let U=d.filter(l=>!a.has(Math.abs(l)));if(!U.length)return true;if(U.length===1){let l=U[0];a.set(Math.abs(l),Number(l>0));changed=true}}if(!changed)return false}}
if(arith)for(let q of geo.adders){let v=[...q.inputs,q.sum,q.carry];ck(new Set(v).size===5,"distinct adder coordinates");let allowed=seq(8).map(m=>{let a=seq(3).map(j=>m>>j&1),t=a.reduce((s,x)=>s+x,0);return [...a,t&1,t>>1]});
for(let m=0;m<243;m++){let t=m,c=[];for(let j=0;j<5;j++){let z=t%3;t=Math.floor(t/3);if(z)c.push(z===1?v[j]:-v[j])}W.pay(1+8*c.length);
let violates=a=>c.every(l=>a[v.indexOf(Math.abs(l))]===Number(l<0));
if(allowed.some(violates)||c.some((_,i)=>!allowed.some(a=>c.filter((_,j)=>j!==i).every(l=>a[v.indexOf(Math.abs(l))]===Number(l<0))))||keys.has(key(c)))continue;
if(localRUP(q.local,c)){
let ids=q.local.map(d=>sourceIds.get(key(d)));ck(ids.every(i=>i!==undefined),"original local hints");
let T=[...ids.map(i=>F[i]),...c.map(l=>[-l])],P={rows:[],rup:[[]],tree:{tag:"clause",i:T.length,e:[]}},V=new K.Work(W.left);
try{ck(K.verify(n,T,P,V),"independent local RUP replay")}catch(e){if(e instanceof K.Refusal){W.pay(W.left-V.left);throw new Refusal()}throw e}W.pay(W.left-V.left);
additions.push(c);hints.push(ids);keys.add(key(c))}
}}
stats.arithmeticClauses=additions.length;
stage="search";let Fplus=[...F,...additions],D=Fplus.map(norm).filter(c=>!c.some(l=>c.includes(-l))),order=[...geo.roots,...seq(n).map(i=>i+1).filter(i=>!geo.roots.includes(i))];
function go(path){
W.pay(1+n+path.length);stats.nodes++;let a=new Int8Array(n+1);a.fill(-1);for(let l of path)a[Math.abs(l)]=Number(l>0);
function conflict(){stats.conflicts++;let C=path.map(l=>-l);W.pay(1+C.length);R.push(C);return null}
while(true){let changed=false;for(let c of D){W.pay(1+c.length);if(c.some(l=>a[Math.abs(l)]===Number(l>0)))continue;let U=c.filter(l=>a[Math.abs(l)]===-1);if(!U.length)return conflict();if(U.length===1){let l=U[0];a[Math.abs(l)]=Number(l>0);stats.unit++;changed=true}}if(!changed)break}
let v=order.find(i=>a[i]<0);
if(v===undefined){let x=0n;for(let i=1;i<=n;i++)if(a[i])x|=1n<<BigInt(i-1);ck(K.valid(F,x));return x}
for(let l of [-v,v]){let x=go([...path,l]);if(x!==null)return x}
let C=path.map(l=>-l);W.pay(1+C.length);R.push(C);return null}
let x=go([]);if(x!==null)return {status:"WITNESS",witness:String(x),stats,geometry:geo,work:cap-W.left};
stage="replay";let receipt={rows:[],rup:R,tree:{tag:"clause",i:Fplus.length+R.length-1,e:[]}};let bytes=JSON.stringify(receipt).length;W.pay(bytes);let V=new K.Work(W.left);try{ck(K.verify(n,Fplus,receipt,V),"RUP augmented replay")}catch(e){if(e instanceof K.Refusal){W.pay(W.left-V.left);throw new Refusal();}throw e}let paid=W.left-V.left;W.pay(paid);
return {status:"EMPTY",stats,geometry:geo,work:cap-W.left,proofLines:R.length,bytes,replayWork:paid,receipt,additions,hints}
}catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:"UNKNOWN",stage,stats,geometry:geo,work:cap-W.left};throw e}}
let R=[];for(let [w,N] of [[3,15],[3,17],[3,21],[4,35],[4,37],[5,77],[5,83],[6,143],[6,149],[7,221],[7,223],[8,437],[8,439]]){
let {n,F}=K.factor(w,N);for(let arith of [false,true]){let q=solve(n,F,30000000,arith),truth=seq((1<<w)-2).some((_,i)=>N%(i+2)===0&&N/(i+2)>=2&&N/(i+2)<(1<<w));if(q.status!=="UNKNOWN")ck(q.status===(truth?"WITNESS":"EMPTY"),"decision");let factors=null;if(q.status==="WITNESS"){let x=BigInt(q.witness),m=(1n<<BigInt(w))-1n,a=Number(x&m),b=Number((x>>BigInt(w))&m);ck(a*b===N&&a>=2&&b>=2);factors=[a,b]}R.push({w,N,arith,n,m:F.length,expected:truth?"SAT":"UNSAT",status:q.status,stage:q.stage,roots:q.geometry?.roots.length,gates:q.geometry?.gates,adders:q.geometry?.adders.length,stats:q.stats,work:q.work,proofLines:q.proofLines,proofBytes:q.bytes,replayWork:q.replayWork,factors,witness:q.witness,receipt:q.receipt,additions:q.additions,hints:q.hints})}}
return {status:"PASS",cases:R,scope:"original clause table discovery; index-oriented gate ordering, ordinary DPLL/RUP, optional local RUP-checked prime carry consequences; no arithmetic target passed to solver"}
}
if(require.main===module)console.log(JSON.stringify(carryCampaign(require('./check_pnp_mixed_source_certificate_20261129.js')),null,2));
module.exports=carryCampaign;

#!/usr/bin/env node
"use strict";
function campaign(api,f,e,l,z){
const id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(i===j))),tr=A=>A[0].map((_,i)=>A.map(r=>r[i])),mm=(A,B)=>A.map(r=>tr(B).map(c=>r.reduce((s,x,i)=>s+x*c[i],0n))),eq=(a,b)=>JSON.stringify(a,(_,x)=>typeof x==="bigint"?String(x):x)===JSON.stringify(b,(_,x)=>typeof x==="bigint"?String(x):x),big=A=>A.map(r=>r.map(BigInt));
const block=As=>{let n=As.reduce((s,A)=>s+A.length,0),out=id(n).map(r=>r.map(()=>0n)),k=0;for(const A of As){for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++)out[k+i][k+j]=A[i][j];k+=A.length}return out};
const E=big(e.physicalGram),EZ=big(e.action),L=big(l.gram),LZ=big(z.Z),Q=[[1n,0n],[0n,1n]],QZ=[[0n,-1n],[1n,0n]],scale=(A,w)=>A.map(r=>r.map(x=>x*w));let checks=0;const ck=x=>{if(!x)throw Error("check "+checks);checks++};
const out=[];for(const [name,D,Z0,ranks,weights,hide] of [
["E8",E,EZ,[0,8],[1n],false],
["Leech",L,LZ,[0,24],[1n],false],
["equal-weight-E8-Leech",block([E,L]),block([EZ,LZ]),[0,32],[1n],false],
["mixed-structured-shear",block([scale(E,3n),scale(L,3n),scale(Q,2n),scale(Q,7n)]),block([EZ,LZ,QZ,QZ]),[0,2,34,36],[2n,3n,7n],true]]){
 const n=D.length,B=id(n),U=id(n);
 if(hide){for(const [i,j,q] of [[0,32,3n],[9,0,-2n],[34,16,5n],[32,35,-1n],[7,33,2n]]){for(let k=0;k<n;k++)B[k][j]+=q*B[k][i];for(let k=0;k<n;k++)U[i][k]-=q*U[j][k]}}
 const G=mm(mm(tr(B),D),B),Z=mm(mm(U,Z0),B),red={U,V:B,H:D};
 const w=f.build(G,Z,2,red);ck(w.status==="certified");ck(f.verify(G,Z,2,w));ck(eq(w.rows.map(x=>x.H.length),ranks));ck(eq(w.weights,weights));const groups=api.geometricEndpoints(G,red).filtration;
 let seen=[];for(let i=0;i<groups.length;i++){seen.push(...groups[i].indices);const rows=seen.map(j=>U.map(r=>r[j]));ck(eq(mm(w.rows[i+1].T,rows),w.rows[i+1].H));ck(eq(mm(w.rows[i+1].V,w.rows[i+1].H),rows));}
 const bad={...w,weights:w.weights.map((x,i)=>i===0?x+1n:x)};ck(!f.verify(G,Z,2,bad));
 const bad2={...w,rows:w.rows.map((x,i)=>i===1?{...x,H:x.H.map((r,j)=>j===0?r.map((v,k)=>k===0?v+1n:v):r)}:x)};ck(!f.verify(G,Z,2,bad2));
 out.push({name,n,ringDegree:2,gram:G,action:Z,groups:groups.map(g=>({weight:g.weight,indices:g.indices})),receipt:w,ranks});
}
return {checks,fixtures:out};
}
const api=require("./check_hyperfabric_exact_gram_reduction.js")(),f=require("./check_hyperfabric_module_filtration.js")(api);
const r=campaign(api,f,require("../Docs/support/reference/CryptoE8ModuleMatrix20261202.json"),require("../Docs/support/reference/LeechGolayFullChart20261202.json"),require("../Docs/support/reference/LeechCyclotomicAction20261202.json"));console.log(JSON.stringify(r,(_,x)=>typeof x==="bigint"?String(x):x,2));

#!/usr/bin/env node
"use strict";
function action(d){
const B=d.basis,N=d.inverseNumerator,G=d.gram,A=d.codeRows,p=[23,22,11,15,17,9,19,13,20,5,16,2,21,7,18,3,10,4,14,6,8,12,1,0],mask=[0,0,1,1,1,1,0,0,0,0,0,0,0,1,1,0,1,0,0,1,1,1,1,1];
const tr=a=>a[0].map((_,i)=>a.map(r=>r[i])),mm=(a,b)=>a.map(r=>tr(b).map(c=>r.reduce((s,x,i)=>s+x*c[i],0))),J=p.map((j,i)=>p.map((_,k)=>k===j?1-2*mask[i]:0)),Z=mm(mm(N,J),B).map(r=>r.map(x=>x/8)),I=p.map((_,i)=>p.map((_,j)=>+(i===j))),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);let checks=0;const ck=b=>{if(!b)throw Error("assert "+checks);checks++};
ck(Z.flat().every(Number.isInteger));ck(eq(mm(Z,Z),I.map(r=>r.map(x=>-x))));ck(eq(mm(mm(tr(Z),G),Z),G));ck(eq(mm(B,Z),mm(J,B)));ck(eq(mm(tr(J),J),I));ck(eq(mm(J,J),I.map(r=>r.map(x=>-x))));
const words=Array.from({length:4096},(_,m)=>A.reduce((w,row,j)=>((m>>j)&1)?w^row.reduce((s,x,i)=>s|(x<<i),0):w,0));const set=new Set(words),perm=w=>p.reduce((s,j,i)=>s|(((w>>j)&1)<<i),0),sign=mask.reduce((s,x,i)=>s|(x<<i),0);
ck(set.has(sign));ck((sign^perm(sign))===(1<<24)-1);for(const w of words)ck(set.has(perm(w)));
return {checks,p,mask,J,Z};
}
const r=action(require("../Docs/support/reference/LeechGolayFullChart20261202.json")); console.log(JSON.stringify({checks:r.checks,p:r.p,mask:r.mask}));

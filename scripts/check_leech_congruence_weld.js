#!/usr/bin/env node
"use strict";
// Independent verification of the linear congruence witnesses. No lattice search.
const d=require("../Docs/support/reference/LeechGolayFullChart20261202.json");

const A=d.codeRows,B=d.basis,N=d.inverseNumerator;
const sum=a=>a.reduce((x,y)=>x+y,0),dot=(a,b)=>sum(a.map((x,i)=>x*b[i])),tr=a=>a[0].map((_,i)=>a.map(r=>r[i])),mv=(a,b)=>a.map(r=>dot(r,b)),mm=(a,b)=>a.map(r=>tr(b).map(c=>dot(r,c))),t=B.map(r=>r[1]),mod=(a,b)=>(a%b+b)%b;
let checks=0;const ck=b=>{if(!b)throw Error("check "+checks);checks++};
const Nt=mv(N,t),NC=mm(N,tr(A)).map(r=>r.map(x=>2*x)),p=N.map(r=>mod(r[0],2));
for(let i=0;i<24;i++){ck(Nt[i]%8===0);ck(NC[i].every(a=>a%8===0));ck(N[i].every(a=>mod(a,2)===p[i]));}
ck(A.every(row=>sum(row)%4===0));ck(tr(A).every(col=>sum(col)%2===1));ck(sum(t)===20);ck(tr(B).map(sum).every((x,i)=>mod(x-(i===1?4:0),8)===0));
let state=369;const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n};
for(let k=0;k<2000;k++){let m=rnd(2),c=Array.from({length:12},()=>rnd(201)-100),z=Array.from({length:24},()=>rnd(201)-100);z[23]+=mod(sum(z),2);let x=t.map((a,i)=>m*a+2*dot(tr(A)[i],c)+4*z[i]);ck(mod(sum(x),8)===4*m);let y=mv(N,x);for(let i=0;i<24;i++){const rhs=m*Nt[i]/8+dot(NC[i].map(x=>x/8),c)+dot(N[i].map(x=>(x-p[i])/2),z)+p[i]*sum(z)/2;ck(y[i]===8*rhs);}const v=Array.from({length:24},()=>rnd(201)-100),w=mv(B,v),m2=mod(v[1],2),k2=(v[1]-m2)/2,c2=Array.from({length:12},(_,j)=>(j===1?0:v[j])+k2);ck(w.every((a,i)=>mod(a-m2-2*dot(tr(A)[i],c2),4)===0));ck(mod(sum(w),8)===4*m2);}
console.log("PASS",checks);

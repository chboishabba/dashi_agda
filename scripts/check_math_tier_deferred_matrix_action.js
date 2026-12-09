#!/usr/bin/env node
"use strict";
// Exact matrix-action regression and multiplication accounting, not device timing.
function main(log){
 const A=(x,m)=>{if(!x)throw Error(m)}, Z=0n;let seed=0x1234abcd;
 const rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
 const mat=(n,m)=>Array.from({length:n},()=>Array.from({length:m},()=>BigInt(rand(31)-15)));
 function mul(a,b,s){return a.map(r=>b[0].map((_,j)=>r.reduce((v,x,k)=>{s.mult++;return v+x*b[k][j]},Z)))}
 function action(a,v,s){return a.map(r=>r.reduce((z,x,k)=>{s.mult++;return z+x*v[k]},Z))}
 let tests=0,rows=[];
 for(let n of [1,2,4,8,16,32,64])for(let k of [1,2,4,8]){let direct=0,materialized=0;for(let t=0;t<5;t++){let a=mat(n,n),b=mat(n,n),left={mult:0},right={mult:0},p=mul(a,b,right);for(let j=0;j<k;j++){let v=mat(1,n)[0],x=action(a,action(b,v,left),left),y=action(p,v,right);A(x.every((u,i)=>u===y[i]),"matrix action");tests++}direct=left.mult;materialized=right.mult;}if(k===1||n===16)rows.push({n,k,direct,materialized})}
 // Do not commute operators or silently discard source matrix for a different endpoint.
 let a=[[0n,1n],[0n,0n]],b=[[0n,0n],[1n,0n]],v=[1n,0n],s={mult:0};A(action(a,action(b,v,s),s).join()!==action(b,action(a,v,s),s).join(),"ordered action");
 log(JSON.stringify({tests,negativeControls:1,rows}));
}
main(console.log);

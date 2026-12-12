#!/usr/bin/env node
"use strict";
// Public mathematical certificate checks; no key recovery or search.
function regression(){
 let checks=0;const ck=x=>{if(!x)throw Error("assert "+checks);checks++};
 const norm=x=>x.reduce((s,a)=>s+a*a,0);
 const gram=(x,y)=>x[0]*x[0]+2*x[0]*x[1]+2*x[1]*x[1]; // U=[[1,1],[0,1]]
 const mod=(x,q)=>(x%q+q)%q;
 for(let a=-12;a<=12;a++)for(let b=-12;b<=12;b++){
   const x=[a,b],y=[a-b,b]; ck(y[0]+y[1]===a&&y[1]===b); ck(norm(x)===gram(y));
   for(const q of [5,7,11])ck(mod(2*x[0]-3*x[1],q)===mod(2*y[0]-y[1],q));
   for(const beta of [0,1,4,16,64,256])ck((norm(x)<=beta)===(gram(y)<=beta));
 }
 ck(norm([0,1])!==norm([-1,1]));ck(gram([-1,1])===1);
 for(const q of [3,5,7,11,13,17,19,23,29,31,101])for(let x=0;x<q;x++)ck((mod(x*x*x-x,q)===0)===(x===0||x===1||x===q-1));
 ck(mod(27-3,8)===0&&![0,1,7].includes(3));
 const sc=c=>[c[0],c[1],c[2],c[3],c[0]+c[1]+c[2]+c[3]-c[4]+3*c[6],c[4],2*(c[0]+c[1])+c[2]+c[3]-c[5]+3*c[7],c[5]];
 const f=c=>[2*c[0]-c[1]+c[5],c[1]-c[5]+c[7],c[1]+c[3]-c[5]+c[7],c[1]+c[2]-c[5]+c[7],-c[0]+c[6]-c[7],-c[0],-c[0]+c[1],c[0]-c[1]-c[4]+c[5]+c[6]-c[7]];
 const tc=z=>[4*z[0]+2*z.slice(1,7).reduce((s,a)=>s+a,0)+z[7],...z.slice(1,7).map(a=>2*a+z[7]),z[7]];
 for(let i=0;i<6561;i++){let n=i,c=[];for(let j=0;j<8;j++){c.push(n%3-1);n=Math.floor(n/3)}const x=sc(c),y=tc(f(c));let s=0;for(let j=0;j<8;j+=2)s+=x[j]**2-x[j]*x[j+1]+x[j+1]**2;ck(3*norm(y)===8*s);for(const beta of [0,1,3,9,27,81])ck((s<=beta)===(3*norm(y)<=8*beta));}
 return checks;
}
console.log("PASS",regression());

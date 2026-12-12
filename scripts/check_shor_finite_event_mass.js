#!/usr/bin/env node
"use strict";
function regression(){
 let checks=0;const ck=b=>{if(!b)throw Error("check "+checks);checks++};
 // Public finite weighted events only; no sampling algorithm or order search.
 // Synthetic integer amplitude tables model exact nonnegative weights.
 for(let seed=0;seed<100;seed++){
   let s=seed+1;const rnd=n=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return s%n};
   for(let q=1;q<=8;q++){
     const rows=Array.from({length:q},()=>Array.from({length:3},()=>BigInt(rnd(9)-4)));
     const w=rows.map(row=>row.reduce((z,x)=>z+x*x,0n)),total=w.reduce((a,b)=>a+b,0n);
     for(let mask=0;mask<(1<<q);mask++){
       let yes=0n,no=0n;for(let i=0;i<q;i++)if((mask>>i)&1)yes+=w[i];else no+=w[i];
       ck(yes+no===total);ck(yes>=0n&&yes<=total);
       const direct=rows.reduce((z,row,i)=>z+(((mask>>i)&1)?row.reduce((a,x)=>a+x*x,0n):0n),0n);
       ck(direct===yes);
       if(total>0n)ck(yes*total+no*total===total*total);
     }
   }
 }
 // Same success label, different positive normalized weights: no fixed
 // lower bound follows just from nonempty event or normalization.
 for(let k=1n;k<=128n;k++){
   const total=1n+k*k;ck(total>0n);ck(1n<total);
   ck(1n*(1n+(k+1n)*(k+1n))>total);
 }
 // No division if all weights vanish.
 ck([0n,0n].reduce((a,b)=>a+b,0n)===0n);
 return checks;
}
console.log("PASS",regression());

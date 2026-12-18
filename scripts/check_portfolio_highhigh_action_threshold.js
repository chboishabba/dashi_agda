"use strict";
function check(){
 const assert=(x,m)=>{if(!x)throw Error(m)};let jensen=0,reverse=0,min=0,subtract=0;
 for(let a=1n;a<=8n;a++)for(let b=1n;b<=8n;b++)for(let k=0n;k<=8n;k++)for(let l=0n;l<=8n;l++){
 const r=a+b,m=k>l?k:l,N=a*2n**(m-k)+b*2n**(m-l),C=a*k+b*l;
 assert(N**r*2n**C>=(r*2n**m)**r,"weighted dyadic Jensen");jensen++;
 for(let u=1n;u<=8n;u++){
  if(N*2n**u>16n*2n**m)continue; // V<=2^-u, residual r/16
  for(let A=1n;A<=r;A++)if(A*2n**u>16n){
   assert(2n**C*16n**A>=(A*2n**u)**A,"reverse logarithmic budget");reverse++;
  }
 }
 }
 for(let a=0n;a<=12n;a++)for(let b=0n;b<=12n;b++)for(let c=0n;c<=12n;c++)for(let d=0n;d<=12n;d++){
  const m=a*d<b*c?a*d:b*c;
  assert(4n*m<=(a+b)*(c+d),"mixed helicity min");min++;
 }
 // finite orthogonal dissipation ledger: total=low+high, fixed low cancels.
 for(let low=0n;low<=16n;low++)for(let high=0n;high<=16n;high++)for(let excess=0n;excess<=16n;excess++){
  assert((low+high+excess)-low===high+excess,"same low subtraction");subtract++;
 }
 return {jensen,reverse,min,subtract};
}
console.log(JSON.stringify(check()));

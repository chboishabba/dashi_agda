'use strict';
// Exact original P.231 mirror filter cancellation controls; no Wilson sampling.
const ck=(b,m)=>{if(!b)throw Error(m)};
function bin(n,k){if(k>n)return 0n;let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);return a}
function pow(a,n){return a**BigInt(n)}
function campaign(){
 let C={filters:0,vanishing:0,pointwise:0,mirror:0,universal:0,nonzero:0};
 for(let k=0;k<=4;k++)for(let step=1;step<=3;step++)for(let h of [[1],[-2,1],[1,0,-3,2]]){
  // Reversed polynomial R(q)= (1-q^step)^k H(q).
  let c=Array(k*step+h.length).fill(0n);for(let i=0;i<=k;i++)for(let j=0;j<h.length;j++)c[i*step+j]+=(-1n)**BigInt(i)*bin(k,i)*BigInt(h[j]);
  let W=c.length-1,A=c.reduce((s,a,i)=>s+(a<0n?-a:a)*bin(i,k),0n),s=2*k+1;C.filters++;
  for(let j=0;j<k;j++){ck(c.reduce((a,b,i)=>a+b*bin(i,j),0n)===0n,'vanishing jet');C.vanishing++}
  for(let den=2;den<=12;den++)for(let num=1;num<den;num++){
   const a=BigInt(num),b=BigInt(den),x=b-a,R=c.reduce((v,t,i)=>v+t*pow(a,i)*pow(b,W-i),0n);
   ck((R<0n?-R:R)*pow(b,k)<=A*pow(x,k)*pow(b,W),'Taylor bound');C.pointwise++;
   for(let d of [1,3,9])for(let H of [1,5,19]){
    // q^H (1-q^d) R(q)^2 <= d A^2 q^H (1-q)^s.
    const left=pow(a,H)*(pow(b,d)-pow(a,d))*R*R,right=BigInt(d)*A*A*pow(a,H)*pow(x,s);
    ck(left*pow(b,H+s)<=right*pow(b,H+d+2*W),'mirror');C.mirror++;
    // Crude but useful exact upper: q^H(1-q)^s <= (s/(H+s))^s.
    ck(pow(a,H)*pow(x,s)*pow(BigInt(H+s),s)<=pow(BigInt(s),s)*pow(b,H+s),'uniform');C.universal++;
    if(left>0n)C.nonzero++;
   }
  }
 }
 ck(C.nonzero>0,'nontrivial');return C
}
module.exports={campaign};if(require.main===module)console.log(JSON.stringify(campaign()));

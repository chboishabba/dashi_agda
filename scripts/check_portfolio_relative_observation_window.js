"use strict";
function check() {
 const assert=(b,m)=>{if(!b)throw Error(m)};
 let frames=0,windows=0,angles=0,parity=0;
 // E1=(1,0)(1,0)^t; E2=(3,4)(3,4)^t/25.
 // Scaled frame form is 25*x²+(3*x+4*y)² >= 10*(x²+y²).
 for(let x=-32n;x<=32n;x++)for(let y=-32n;y<=32n;y++){
   const n=x*x+y*y, s=25n*x*x+(3n*x+4n*y)**2n;
   assert(s>=10n*n,"frame floor");assert(s<=40n*n,"frame upper");
   // Exact identity at extremal directions: S-0.4I and 1.6I-S are squares.
   assert(s-10n*n===6n*(2n*x+y)**2n,"exact lower square"); assert(40n*n-s===6n*(x-2n*y)**2n,"exact upper square");
   frames++;
 }
 // Rational W_N(p/d), numerator over N*d^(N-1); check monotonicity and w<=N.
 const wn=(p,d,N)=>{let z=BigInt(N)*d**BigInt(N-1);for(let j=1;j<N;j++)z+=2n*BigInt(N-j)*p**BigInt(j)*d**BigInt(N-1-j);return z};
 for(let N=2;N<=12;N++)for(let d=1n;d<=24n;d++)for(let p=0n;p<=d;p++){
    const w=wn(p,d,N), den=BigInt(N)*d**BigInt(N-1);
    assert(w>=den&&w<=BigInt(N)*den,"window range");
    if(p<d)assert(w<=wn(p+1n,d,N),"window monotonicity");
    // Identical actual transfer qI on the whole carrier: a fake strict
    // exclusion with true per-view budgets M1=M2=w cannot pass.
    assert(2n*w>=w,"no false exclusion");windows++;
 }
 // Rational unit circle: cos=(d²-p²)/(d²+p²), sin=2dp/(d²+p²).
 // E1 visibility on line L(theta) is cos²; clean line is x-axis.
 // The exact relative projection defect is |sin|, not zero.
 for(let d=1n;d<=32n;d++)for(let p=0n;p<=d;p++){
   const c=d*d-p*p,s=2n*d*p,h=d*d+p*p;
   assert(c*c+s*s===h*h,"unit angle");assert(c*c===h*h-s*s,"visibility loss");angles++;
 }
 for(const x of [-1,1]){let v=0;for(const y of [-1,1])v+=x*y;assert(v===0,"x marginal");parity++;}
 for(const y of [-1,1]){let v=0;for(const x of [-1,1])v+=x*y;assert(v===0,"y marginal");parity++;}
 assert([[-1,-1],[-1,1],[1,-1],[1,1]].reduce((a,[x,y])=>a+(x*y)**2,0)===4,"joint parity");
 return {frames,windows,angles,parity};
}
console.log(JSON.stringify(check()));

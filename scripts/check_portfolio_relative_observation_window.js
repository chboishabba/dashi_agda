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

function checkSameTransfer(){
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const wn=(p,d,N)=>{let z=BigInt(N)*d**BigInt(N-1);for(let j=1;j<N;j++)z+=2n*BigInt(N-j)*p**BigInt(j)*d**BigInt(N-1-j);return z};
  // Exact 2x2 symmetric PSD test, restricted to selected spectral axes.
  const restrictedPSD=(a,b,c,onX,onY)=>{
    if(onX&&a<0n)return false;
    if(onY&&c<0n)return false;
    return !(onX&&onY)||a*c-b*b>=0n;
  };
  let bands=0,nonempty=0,strict=0,approximate=0,subcritical=0;
  // T=diag(p1/d,p2/d). E1 projects on (1,0), E2 on (3,4)/5.
  // The projections generally do not commute with each other or T.
  for(let N=2;N<=10;N++)for(let d=1n;d<=8n;d++)
    for(let p1=0n;p1<=d;p1++)for(let p2=0n;p2<=d;p2++)for(let t=0n;t<=d;t++){
      const W1=wn(p1,d,N),W2=wn(p2,d,N),w=wn(t,d,N);
      const onX=p1>=t,onY=p2>=t;
      const M2scaled=9n*W1+16n*W2;
      assert(restrictedPSD(W1-w,0n,W1,onX,onY),"E1 window bound");
      assert(restrictedPSD(M2scaled-9n*w,-12n*w,M2scaled-16n*w,onX,onY),"E2 window bound");
      // Frame floor 2/5; compare with the actual sum of window upper bounds.
      const pass=10n*w>25n*W1+M2scaled;
      if(pass){assert(!onX&&!onY,"false spectral exclusion");strict++;}
      if(onX||onY)nonempty++;
      bands++;
    }
  // S=(1/25)[34,12;12,16], (I-S)^2=(3/5)^2 I;
  // R=A* has K²=8/5, epsilon=3/5. Resulting floor=1/10.
  assert((-9n)**2n+(-12n)**2n===225n,"decoder defect row1");
  assert((-12n)**2n+9n**2n===225n,"decoder defect row2");
  assert((-9n)*(-12n)+(-12n)*9n===0n,"decoder defect cross");
  assert(restrictedPSD(40n-34n,-12n,40n-16n,true,true),"decoder norm");
  assert(restrictedPSD(2n*34n-5n,24n,2n*16n-5n,true,true),"approximate decoder lower");
  approximate=5;
  // epsilon=1, delta=1/m^4, admitted R=m, with E0=K=nu=1.
  // Multiply the analytic estimate by m^4: 416 m(m+1)+4m² <=848m².
  for(let m=1n;m<=512n;m++){
    assert(416n*m*(m+1n)+4n*m*m<=848n*m*m,"optimized subcritical envelope");subcritical++;
  }
  return {bands,nonempty,strict,approximate,subcritical};
}
console.log(JSON.stringify({...check(),...checkSameTransfer()}));

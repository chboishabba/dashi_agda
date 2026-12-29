'use strict';
// JMD/DASHI; exact finite controls, synthetic measures and spectra, not original PDE, zero census or Wilson integration.
function campaign(){
 const counts={NS:0,RH:0,BSD:0,YM:0},ck=(lane,c,m)=>{if(!c)throw Error(lane+" "+m);counts[lane]++};
 // Dyadic low-energy payment after squaring the original block coefficient.
 // Compare the square-root sum using powers of sqrt(2), bounded by 2.
 for(let t=0;t<=96;t++)for(let k=0;k<=6;k++)for(let [p,q] of [[5,4],[7,6]]){
  let s=0n,cap=(1n<<BigInt(q*t)),eligible=[];
  for(let j=0;j<=t;j++)if(p*(j+k)<=q*t){let n=1n<<BigInt(p*j);s+=n;eligible.push(n)}
  if(eligible.length){let max=eligible.at(-1);ck("NS",(1n<<BigInt(p*k))*max<=cap,"scaled cutoff");ck("NS",s<=2n*max,"geometric squared coefficient");ck("NS",eligible.every((n,i)=>i===0||n===eligible[i-1]*(1n<<BigInt(p))),"geometric dyadic weights")}
 }
 // Complex pair, exact scaled Gaussian-integer rotation, rational real-tail
 // comparator after interpolation at selected pair. No actual zeta zero inputs.
 const cm=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
 let x=[1n,0n],den=1n;
 for(let j=1;j<=120;j++){
  x=cm(x,[3n,4n]);den*=5n;let [a,b]=x;
  ck("RH",a*a+b*b===den*den,"rotation norm");
  // pair matrix [[2a,-2b],[-2b,-2a]]; tail contribution PSD or signed bounded by 1/8 of scale.
  for(let e of [-1n,0n,1n])for(let f of [-1n,0n,1n])for(let g of [-1n,0n,1n]){
   let A=16n*a+e*den,B=-16n*b+g*den,D=-16n*a+f*den;
   ck("RH",A*D-B*B<0n,"phase-independent indefinite compression with bounded entry errors");
  }
 }
 // Finite signed atomic two-crossing measures, crossings x1=1,x2=3;
 // positive at x=0,4, negative at x=2. M0=0. All moment recurrence exact.
 for(let l=1n;l<=32n;l++)for(let r=1n;r<=32n;r++){
  let M=Array.from({length:33},(_,n)=>l*(n===0?1n:0n)-(l+r)*2n**BigInt(n)+r*4n**BigInt(n));
  let D=M.slice(1).map((v,n)=>v-3n*M[n]),seenPositive=false;
  for(let n=0;n<31;n++){let H=M[n+2]-4n*M[n+1]+3n*M[n];
   ck("BSD",H>0n&&D[n+1]===D[n]+H,"positive crossing recurrence")}
  for(let n=1;n<=32;n++){if(seenPositive)ck("BSD",M[n]>0n,"one coefficient sign transition");if(M[n]>0n)seenPositive=true}
  ck("BSD",seenPositive,"eventual right lobe");if(M[1]>=0n)ck("BSD",M.slice(2).every(v=>v>0n),"nonnegative first moment");
 }
 // For averaged positive contractions, the spectral inequalities are
 // pointwise scalar. Exact rational eigenvalues lambda=k/d.
 for(let d=2n;d<=24n;d++)for(let k=0n;k<=d;k++)for(let m=1n;m<=32n;m++){
  let p=(d-k)**m,q=d**m;
  ck("YM",(q-p)**2n*d<=m*k*q*q,"uniform low-band drift");
  ck("YM",(2n*m+1n)*k*p*p<=d*q*q,"uniform residual smoothing");
 }
 return {counts};
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign()));

"use strict";
function check(){
 let channels=0,variance=0,chain=0,active=0,connected=0;const ck=(x,m)=>{if(!x)throw Error(m)};
 // Uniform spectator and Haar on two points. p=1±a/d,1±b/d.
 for(let d=2n;d<=24n;d++)for(let a=-d+1n;a<d;a++)for(let b=-d+1n;b<d;b++){
  let m=(a<0n?-a:a)>(b<0n?-b:b)?(a<0n?-a:a):(b<0n?-b:b);
  // normalized explained variance = (a-b)^2/(4d^2-(a+b)^2)
  let n=(a-b)**2n,den=4n*d*d-(a+b)**2n;
  ck(n*d<=m*den,"minorization");ck(n*d*(d-m)<=m*m*den,"centered kernel");channels++;variance+=2;
 }
 for(let a=0n;a<=16n;a++)for(let b=0n;b<=16n;b++)for(let c=0n;c<=16n;c++){let lost=16n**3n-(16n-a)*(16n-b)*(16n-c);ck(lost<=16n**2n*(a+b+c),"sequential budget");chain++}
 // d_B=b/16, g_B=g/16, eps=1, zsum integer; active inequality.
 for(let L=1n;L<=12n;L++)for(let b=1n;b<=16n;b++)for(let g=1n;g<=16n;g++)for(let z=1n;z<=32n;z++)if(b*g*z>256n){ck(L*L*z*b*256n<=L*L*b*b*g*z*z,"active dissipation payment");active++}
 // Connected subsets of paths/cycles, multiplicity assignments count.
 function choose(n,k){if(k<0||k>n)return 0n;let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v}
 for(let n=1;n<=10;n++)for(let cycle of [false,true])for(let k=1;k<=10;k++){
  let count=0n;
  for(let mask=1;mask<1<<n;mask+=2){let seen=1;for(let t=0;t<n;t++)for(let i=0;i<n;i++)if(seen>>i&1){for(let j of [i-1,i+1]){if(cycle)j=(j+n)%n;if(j>=0&&j<n&&(mask>>j&1))seen|=1<<j}}if(seen===mask){let h=mask.toString(2).replace(/0/g,"").length;count+=choose(k-1,h-1)}}
  ck(count<=5n**BigInt(k-1),"connected multiset bound");connected++;
 }
 return {channels,variance,chain,active,connected};
}
console.log(JSON.stringify(check()));

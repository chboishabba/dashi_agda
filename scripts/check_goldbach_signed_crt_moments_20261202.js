// Goldbach exact signed CRT moments; classical Brun/Bonferroni sieve.
// Reflect p -> N-p, handle primes equal to sieve axes separately.
// No modular admissibility is promoted to primality.
"use strict";
function prime(n){if(n<2)return false;for(let p=2;p*p<=n;p++)if(n%p===0)return false;return true;}
function mod(a,m){return ((a%m)+m)%m;}
function count(r,m,lo,hi){if(hi<lo)return 0;return Math.max(0,Math.floor((hi-r)/m)-Math.floor((lo-1-r)/m));}
function extend(r,m,s,p){
 // p distinct prime, coprime to m; deterministic exact small CRT.
 for(let k=0;k<p;k++)if((r+m*k)%p===s)return [r+m*k,m*p];
 throw Error("noncoprime CRT axes");
}
function C(v,k){let x=1;for(let i=1;i<=k;i++){if(i>v)return 0;x=x*(v-i+1)/i;}return x;}
function axesFor(N){let a=[];for(let p=3;p*p<=N-2;p+=2)if(prime(p))a.push(p);return a;}
function bad(N,p){const r=N%p;return r?[0,r]:[0];}
function crtMoments(N,wheelSize,depth){
 if(!Number.isSafeInteger(N)||N<4||N%2||N>100000||depth<0||depth>3||wheelSize<0||wheelSize>3)throw Error("domain");
 const axes=axesFor(N),lo=Math.max(3,Math.floor(Math.sqrt(N-2))+1),hi=N/2;
 let small=0;for(let p=2;p<lo&&p<=hi;p++)if(prime(p)&&prime(N-p))small++;
 let roots=[[1,2]],visits=0;
 for(const p of axes.slice(0,wheelSize)){
  const deny=bad(N,p),next=[];
  for(const [r,m] of roots)for(let s=0;s<p;s++)if(!deny.includes(s)){
   const [rr,mm]=extend(r,m,s,p);visits++;if(count(rr,mm,lo,hi))next.push([rr,mm]);
  }roots=next;
 }
 const rest=axes.slice(wheelSize),mom=Array(depth+1).fill(0);
 function visit(r,m,start,d){
  const n=count(r,m,lo,hi);if(!n)return;
  mom[d]+=n;if(d===depth)return;
  // Once a CRT cell contains one integer, count its remaining violated
  // axes directly and contract all descendant subset occurrences.
  if(n===1){const x=r+m*Math.ceil((lo-r)/m);let v=0;
   for(let i=start;i<rest.length;i++)if(bad(N,rest[i]).includes(x%rest[i]))v++;
   for(let k=1;k<=depth-d;k++)mom[d+k]+=C(v,k);return;}
  for(let i=start;i<rest.length;i++)for(const s of bad(N,rest[i])){
   const [rr,mm]=extend(r,m,s,rest[i]);visits++;visit(rr,mm,i+1,d+1);
  }
 }
 for(const [r,m] of roots)visit(r,m,0,0);
 return {N,lo,hi,axes,small,mom,visits,roots:roots.length};
}
function direct(N,wheelSize,depth){
 const axes=axesFor(N),lo=Math.max(3,Math.floor(Math.sqrt(N-2))+1),hi=N/2,rest=axes.slice(wheelSize),mom=Array(depth+1).fill(0);
 let small=0,good=0,debt1=0,debt3=0,all=0;
 for(let p=2;p<=hi;p++){
  const actual=prime(p)&&prime(N-p);if(actual)all++;
  if(p<lo){if(actual)small++;continue;}if(!(p&1))continue;
  if(axes.slice(0,wheelSize).some(q=>bad(N,q).includes(p%q)))continue;
  let v=rest.filter(q=>bad(N,q).includes(p%q)).length;
  if((v===0)!==actual)throw Error("full sieve not prime");
  if(!v)good++;else{debt1+=C(v-1,1);debt3+=C(v-1,3);}
  for(let k=0;k<=depth;k++)mom[k]+=C(v,k);
 }
 return {small,good,debt1,debt3,all,mom};
}
function verify(){
 const rows=[];
 for(let w=0;w<=3;w++){
  let stages=0,lower1=0,lower3=0,new1=0,new3=0,exact3=0,visits=0,unresolved=0,totalDebt=0,zeroLower=0;
  for(let N=4;N<=4096;N+=2){
   const a=crtMoments(N,w,3),b=direct(N,w,3);
   if(a.small!==b.small||a.mom.some((x,i)=>x!==b.mom[i]))throw Error("CRT parity "+N+" "+w);
   const [m0,m1,m2,m3]=a.mom,L1=a.small+m0-m1,L3=a.small+m0-m1+m2-m3;
   if(L1!==b.all-b.debt1||L3!==b.all-b.debt3||L1>b.all||L3>b.all)throw Error("signed debt");
   if(L1>0){lower1++;if(!a.small)new1++;}
   if(L3>0){lower3++;if(!a.small)new3++;}else{unresolved++;if(b.all>0)zeroLower++;}
   if(L3===b.all)exact3++;visits+=a.visits;totalDebt+=b.debt3;stages++;
  }
  rows.push({wheelAxes:w,stages,lower1,lower3,new1,new3,exact3,unresolved,zeroLower,visits,totalDebt});
 }
 // Synthetic local marginal obstruction: identical support sizes,
 // reflected intersection can vanish or be positive.
 const ref=[3,2,1,0],S=[0,1],T=[0,3];
 const inter=a=>a.filter(x=>a.includes(ref[x])).length;
 if(S.length!==T.length||inter(S)!==0||inter(T)!==2)throw Error("marginal control");
 // Full exact pointwise signed debt identity, all small multiplicities.
 let pointChecks=0;for(let v=0;v<=64;v++){
  if(1+C(v,2)+(v?C(v-1,3):0)!==v+C(v,3)+(v===0?1:0))throw Error("point identity");
  pointChecks++;
 }
 return {rows,pointChecks,marginalControl:{sameSize:2,disjoint:0,paired:2}};
}
if(typeof module!=="undefined")module.exports={crtMoments,direct,verify};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(verify(),null,2));

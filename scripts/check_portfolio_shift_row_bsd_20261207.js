'use strict';
function check(){
function ck(x){if(!x)throw Error("exact control failed")}
function ceilLog2(n,b){let k=n.toString(2).length-b.toString(2).length; if(k>=0){if(n>(b<<BigInt(k)))k++}else if((n<<BigInt(-k))>b)k++;ck(k>=0?n<=b<<BigInt(k):n<<BigInt(-k)<=b);let l=k-1;ck(l>=0?n>b<<BigInt(l):n<<BigInt(-l)>b);return k}
function cert(d){const T=3000000000000n,T2=T*T,lo=Array.from({length:d},(_,i)=>1000n+100n*BigInt(i)),hi=lo.map(t=>t+48n),a=lo.map(t=>t*t),b=hi.map(t=>t*t),rows=[];let comparisons=0;for(let i=0;i<d;i++){ck(hi[i]<T&&(i===0||hi[i-1]<lo[i]));let e=0;for(let j=0;j<d;j++)if(i!==j){let s=Math.min(i,j),l=Math.max(i,j),aa=b[s],bb=a[l];e+=ceilLog2((T2+a[j])*aa*bb,a[j]*T2*(bb-aa));comparisons++}rows.push({b:ceilLog2(5n*b[i],T)+2*e,r:ceilLog2(b[i],T2)})}let logd=ceilLog2(BigInt(d),1n),k=0;while(logd+Math.max(...rows.map(x=>x.b+k*x.r))> -7)k++;return {d,j:k+1,exponent:logd+Math.max(...rows.map(x=>x.b+k*x.r)),comparisons}}
let certs=[cert(1000),cert(1536)];
// Exact finite proxy for positive Volterra kernel ratio, with x1,x2 integer, t rational replaced by positive exponent base, discrete lag.
// For 0<=s<=t, |K(s)|/|K(t)| <= (s/t) exp(max(|x1|,|x2|)*2t) via real integral; test rational geometric sum analog.
let kernels=0;for(let a=1n;a<=5n;a++)for(let b=a+1n;b<=7n;b++)for(let t=1n;t<=12n;t++)for(let s=0n;s<=t;s++){
 let K=(n)=>(b**n-a**n); ck(t*K(s)<=s*K(t));kernels++}
return {certs,kernels}}
console.log(JSON.stringify(check()));

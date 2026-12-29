'use strict';
function check(){let count=0;const ck=x=>{if(!x)throw Error("exact control");count++};let cases=0;
// Discrete rational proxy: positive integrating-factor kernel, normalized by discrete K_n^2.
// a,b positive bases; K_n=(b^n-a^n)/(b-a); W_n=sum_{v=1}^n (ab)^(n-v) H_v K_v.
// Compare with n(n+1)/2 and n^2 using exact min/max exponential factors.
for(let a=1n;a<=4n;a++)for(let b=a+1n;b<=6n;b++)for(let n=1n;n<=12n;n++)for(let h=1n;h<=5n;h++){let W=0n,K=v=>(b**v-a**v)/(b-a);for(let v=1n;v<=n;v++){let hv=h+v%3n;W+=(a*b)**(n-v)*hv*K(v);ck(K(v)>=v);ck(K(v)<=v*b**(v-1n))}ck(2n*W>=h*n*(n+1n));ck(2n*W<= (h+2n)*n*(n+1n)*(a*b)**n*b**n);ck(2n*W*b**(2n*n)>=h*K(n)**2n);cases++}
return {cases,assertions:count}}
console.log(JSON.stringify(check()));

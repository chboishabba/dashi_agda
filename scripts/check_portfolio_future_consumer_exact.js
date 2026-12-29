"use strict";
function check(){
 const ck=(b,m)=>{if(!b)throw Error(m)};
 // Finite linear observation with actors over F2, exact kernels as sets.
 let stabilization=0,chains=0;for(let d=1;d<=3;d++){let N=1<<d;
 const apply=(A,x)=>A.reduce((y,r,i)=>{let p=r&x,v=0;while(p){v^=1;p&=p-1}return y|(v<<i)},0);
 for(let a=0;a<1<<(d*d);a++){let A=Array.from({length:d},(_,i)=>(a>>(d*i))&(N-1));for(let c=0;c<N;c++){
 let K=Array.from({length:N},(_,i)=>i).filter(x=>apply([c],x)===0),bound=d-Number(c!==0);
 for(let j=0;j<bound;j++){let S=new Set(K),next=K.filter(x=>S.has(apply(A,x)));if(next.length===K.length)stabilization++;K=next;chains++}
 let S=new Set(K);ck(K.every(x=>S.has(apply(A,x))),"finite future kernel depth");
 }}}
 // Exact dyadic analogue of balance: eta=r^-(p+1), t chosen so exp(Bt)=r.
 let balance=0;for(let p=1n;p<=8n;p++)for(let r=1n;r<=32n;r++)for(let step=1n;step<=4n;step++){
 // scaled error relative to r^-p: step^-p + step <=1+step
 ck(1n+step**(p+1n)<=(1n+step)*step**p,"balanced two-sample rate");balance++}
 // Joint support union moments with exact fixed-cardinality enumeration.
 let moments=0;function pop(x){let n=0;while(x){n++;x&=x-1}return n}function choose(n,k){if(k<0||k>n)return 0;let v=1;for(let i=1;i<=k;i++)v=v*(n-i+1)/i;return v}
 for(let m=0;m<=5;m++)for(let A=0;A<1<<m;A++)for(let B=0;B<1<<m;B++)for(let k=0;k<=m;k++){
 let n=0;for(let S=0;S<1<<m;S++)if(pop(S)===k&&!(S&A)&&!(S&B))n++;ck(n===choose(m-pop(A|B),k),"joint miss moment");moments++}
 return {chains,stabilization,balance,moments};
}
console.log(JSON.stringify(check()));

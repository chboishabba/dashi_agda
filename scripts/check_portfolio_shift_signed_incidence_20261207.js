'use strict';
// Exact integer arithmetic reference; not continuous measure or kernel acceptance.
function check(){
 const assert=(x)=>{if(!x)throw Error("failed exact comparison")};
 const T=3000000000000n, U=65000n, d=1000n;
 let intervals=0;
 for(let i=0n;i<d;i++){let a=1000n+64n*i,b=a+48n;assert(b<U&&b<T);if(i)assert(a-(1000n+64n*(i-1n)+48n)===16n);intervals++}
 assert(5n*10n**11n<T); // e<10^-11
 assert(U*U<10n**10n);
 assert(U*U*10n**15n<T*T);
 assert(10n**7n*(T*T+10n**6n)<11n*10n**6n*T*T); // B+r<11/10^7
 assert(11n*U**3n<32n*10n**14n); // 11/10^7 * U^3/32 < 10^7
 assert(14n*(d-1n)+2n-15n*933n===-7n);
 let signed=0, nulls=0;
 const patterns=[[[1,1,0,0],[0,1,1,0],[0,0,1,1]],[[1,1,1,1],[1,0,1,0],[0,1,0,1]],[[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]];
 const abs=x=>x<0n?-x:x;
 for(const B of patterns)for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++)for(let c=-3;c<=3;c++)for(let e=-3;e<=3;e++){
 let w=[a,b,c,e].map(BigInt), A=B.map(row=>row.reduce((s,x,i)=>s+BigInt(x)*abs(w[i]),0n)), W=B.map(row=>row.reduce((s,x,i)=>s+BigInt(x)*w[i],0n)), D=W.map((x,i)=>{let q=4n*abs(x)-A[i];return q>0n?q:0n});
 let den=A.reduce((p,x)=>p*(x?x*x:1n),1n), a2=A.reduce((s,x)=>s+x*x,0n), d2=D.reduce((s,x)=>s+x*x,0n), w2=w.reduce((s,x)=>s+x*x,0n), sum=D.reduce((s,x,i)=>s+(A[i]?x**4n*(den/(A[i]*A[i])):0n),0n);
 assert(sum*a2>=d2*d2*den);assert(a2<=16n*w2);if(w2&&W.every(x=>x===0n)){assert(D.every(x=>x===0n));nulls++}signed++;
 }
 let routing=0;
 function permutations(pre,left){let order=pre;let rank=new Map(order.map((v,i)=>[v,i]));let mask=order.reduce((s,v)=>s|(1n<<BigInt(v-1)),0n);let asc=order.every((v,i)=>!i||order[i-1]<v),desc=order.every((v,i)=>!i||order[i-1]>v);
 for(let s=0n;s<64n;s++){let bits=s&mask,i=order.length;for(let j=0;j<order.length;j++)if(bits&(1n<<BigInt(order[j]-1))){i=j;break}
 let x=order.length;if(bits&&(asc||desc)){let v=(asc?(bits&-bits):bits).toString(2).length;x=rank.get(v)}else{while(bits){let b=bits&-bits;bits^=b;x=Math.min(x,rank.get(b.toString(2).length))}}assert(i===x);routing++}
 for(const v of left)permutations([...pre,v],left.filter(x=>x!==v));
 }
 permutations([],[1,2,3,4,5,6]);
 return {intervals,shiftExponentUpper:-7,signed,nulls,routing};
}
console.log(JSON.stringify(check()));

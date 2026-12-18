'use strict';
function check(){
 const ck=x=>{if(!x)throw Error("exact control")};let diff=0,proj=0,detail=0,completion=0;
 // Actual 81-child normalized average; all comparisons are multiplied by the positive denominator.
 for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++)for(let c=-3;c<=3;c++)for(let d=-3;d<=3;d++){
  let x=Array.from({length:81},(_,i)=>a+b*(i%3-1)),y=Array.from({length:81},(_,i)=>c+d*(Math.floor(i/3)%3-1));
  const sum=X=>X.reduce((s,v)=>s+v,0),sq=X=>sum(X.map(v=>v*v)),sub=(X,Y)=>X.map((v,i)=>v-Y[i]);
  let X=x.map(v=>81*v-sum(x)),Y=y.map(v=>81*v-sum(y)),Z=sub(X,Y),z=sub(x,y);
  ck(sq(Z)<=2*sq(X)+2*sq(Y));diff++;
  ck(sum(X)===0&&sum(Y)===0&&sum(Z)===0);detail++;
  ck(sq(z)*81>=sum(z)**2);proj++;
  ck(81*81*sq(z)===sq(Z)+81*sum(z)**2);completion++;
 }
 // Exact finite approximants to compatible series with independent zero-mean detail at each depth.
 // Detail amplitudes 2^-j, scaled by 2^12; variance per digit 2/3.
 for(let n=0;n<=12;n++)for(let m=n;m<=12;m++)for(let j=0;j<=12;j++){
  const tail=(l,h)=>{let z=0n;for(let k=l+1;k<=h;k++)z+=2n*(1n<<BigInt(2*(12-k)));return z};
  const xn=tail(n,m),yn=tail(n,Math.min(m,Math.max(n,j))),res=tail(Math.max(n,Math.min(j,m)),m);
  ck(xn===yn+res);ck(res<=tail(j,12));completion+=2;
 }
 return {diff,proj,detail,completion,total:diff+proj+detail+completion}
}
console.log(JSON.stringify(check()));

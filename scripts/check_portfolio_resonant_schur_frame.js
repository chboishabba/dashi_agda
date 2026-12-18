"use strict";
function check(){
 const ck=(x,m)=>{if(!x)throw Error(m)};let resonance=0,weighted=0,schur=0,frame=0;
 // Squared geometric inequality with exact integer dot products.
 for(let a=-5;a<=5;a++)for(let b=-5;b<=5;b++)for(let c=-5;c<=5;c++)for(let d=-5;d<=5;d++){let p=a*a+b*b,q=c*c+d*d,k=(a+c)**2+(b+d)**2,M=Math.max(p,q);if(M>0&&4*k<=M){ck(8*Math.abs(a*c+b*d)>=3*M,"low output gap");ck(4*Math.min(p,q)>=M,"input comparable");resonance++}}
 // Squared weight comparison |p||q|^3<=M^4 in squared radii.
 for(let p=1n;p<=32n;p++)for(let q=1n;q<=32n;q++){let M=p>q?p:q;ck(p*q**3n<=M**4n,"weighted CS");weighted++}
 // scalar A=lambda+eps, T=(Lambda-lambda)/(Lambda+eps);
 // PSD block example b²<=L_RR lambda. Exact energy tail and bias.
 for(let L=1n;L<=12n;L++)for(let l=1n;l<=L;l++)for(let e=1n;e<=8n;e++)for(let m=1n;m<=6n;m++){
  let num=(L-l)**(2n*m),den=(L+e)**(2n*m);
  ck(l*num<= (l+e)*L**(2n*m),"regularized energy envelope");
  ck(num<=den,"contraction");ck(e*l<=(l+e)*l,"bias factor");schur++}
 for(let s=1;s<=4;s++){let a=[9-2*s,s,s];ck(a.every(x=>x>=1&&x<=7)&&a.reduce((p,q)=>p+q,0)===9,"nine-mark frame");frame++}
 return {resonance,weighted,schur,frame}
}
console.log(JSON.stringify(check()));

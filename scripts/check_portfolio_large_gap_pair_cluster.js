"use strict";
function check(){
 const ck=(x,m)=>{if(!x)throw Error(m)};let large=0,power=0,ward=0;
 for(let a=-6;a<=6;a++)for(let b=-6;b<=6;b++)for(let c=-6;c<=6;c++)for(let d=-6;d<=6;d++){let p=a*a+b*b,q=c*c+d*d,k=(a+c)**2+(b+d)**2,g=a*c+b*d;if(k>0&&p<=4*k&&q<=4*k&&4*Math.abs(g)>=k){ck(64*p>=k&&64*q>=k,"comparable input from gap");large++}}
 for(let a=0n;a<=10n;a++)for(let b=0n;b<=10n;b++)for(let c=0n;c<=10n;c++)for(let d=0n;d<=10n;d++){ck(a*c+b*d<=(a+b)*(c+d),"dyadic squared product sum");power++}
 // Exact conditional Gaussian score model: independent signs for each pair
 // conditional on a shared positive scale; H_i is the conditional second
 // moment. Mixed fourth cumulant equals covariance of these scales.
 for(let a=1n;a<=8n;a++)for(let b=1n;b<=8n;b++)for(let c=1n;c<=8n;c++)for(let d=1n;d<=8n;d++){
  let s=0n,x=0n,y=0n,cross=0n,meanx=0n,meany=0n;
  for(let [u,v] of [[a,b],[c,d]])for(let i of [-1n,1n])for(let j of [-1n,1n]){let f=i*u,g=j*v;s+=f*f*g*g;x+=f*f;y+=g*g;cross+=f*g;meanx+=f;meany+=g}
  ck(meanx===0n&&meany===0n&&cross===0n,"singleton score control");
  ck(8n*s-x*y===16n*((a*a-c*c)*(b*b-d*d)),"pair cluster moment");ward++
 }
 return {large,power,ward};
}
console.log(JSON.stringify(check()));

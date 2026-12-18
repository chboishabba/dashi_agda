'use strict';
function check(){
const ck=(x)=>{if(!x)throw Error("exact control")};
let spectral=0,approx=0,low=0,fisher=0;
const vectors=[];for(let a=-1;a<=1;a++)for(let b=-1;b<=1;b++)for(let c=-1;c<=1;c++)vectors.push([a,b,c]);
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
for(let a=0;a<=4;a++)for(let b=0;b<=4;b++)for(let c=0;c<=4;c++){let k=[a,b,c];for(const f of vectors)for(const g of vectors){if(g.some((x,i)=>x&&k[i]===0))continue;let B=g.reduce((s,x,i)=>s+(k[i]?12*x*x/k[i]:0),0),E=dot(f,f.map((x,i)=>k[i]*x)),N=dot(f,f),e=dot(f.map((x,i)=>x-g[i]),f.map((x,i)=>x-g[i]));ck(12*dot(f,g)**2<=B*E);spectral++;
if(N&&4*e<=N){ck(3*N*N<=B*E);approx++}
for(let q=1;q<=4;q++){let F=f.reduce((s,x,i)=>s+(k[i]>0&&k[i]<=q?x*x:0),0),G=g.reduce((s,x,i)=>s+(k[i]>0&&k[i]<=q?x*x:0),0);ck(12*G<=q*B);ck(12*F<=2*q*B+24*e);low++}
}}
for(let p=1;p<4;p++)for(let q=1;q<4;q++)for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++)for(let c=-2;c<=2;c++){let weights=[],score=[],X=[],Y=[];for(let x=0;x<2;x++)for(let y=0;y<2;y++){weights.push((x?p:4-p)*(y?q:4-q));score.push(a*x+b*y+c);X.push(x);Y.push(y)}let sum=(z)=>dot(weights,z),mean=sum(score),var16=16*sum(score.map(x=>x*x))-mean*mean;let v1=16*a*a*p*(4-p),v2=16*b*b*q*(4-q);ck(var16===v1+v2);ck(var16<=16*sum(score.map(x=>x*x)));for(const z of [X,Y]){let covariance=16*sum(z.map((x,i)=>x*score[i]))-sum(z)*mean,variance=16*sum(z.map(x=>x*x))-sum(z)**2;ck(covariance**2<=variance*var16)}fisher++}
return {spectral,approx,low,fisher}}
console.log(JSON.stringify(check()));

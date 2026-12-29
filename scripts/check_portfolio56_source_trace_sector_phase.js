"use strict";
const ck=(b,m)=>{if(!b)throw Error(m)};
function campaign(){
let central=0,tensor=0,gns=0,trace=0,conductor=0,cp=0;
let Wt=[[1,-1,0],[-1,0,1],[0,1,-1]],G=[],dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0),mod=x=>((x%3)+3)%3;
for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)G.push([a,b,c]);
for(let i=0;i<3;i++)for(let j=0;j<3;j++){let z=[0,0,0];for(let g of G)z[mod(dot(Wt[i],g)-dot(Wt[j],g))]++;ck(z.join()===(i===j?"27,0,0":"9,9,9"),"central");central++;for(let k=0;k<3;k++){ck(G.every(g=>mod(dot(Wt[i],g)+dot(Wt[j],g)+dot(Wt[k],g))===0)===(i===j&&j===k||i!==j&&i!==k&&j!==k),"tensor");tensor++;}}
for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++)for(let d=-2;d<=2;d++){let p=(a+b)**2+(c+d)**2,m=(a-b)**2+(c-d)**2,t=a*a+b*b+c*c+d*d;ck(p<=2*t&&m<=2*t,"domination");ck(p+m===2*t,"sum");gns+=2;}
for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++)for(let c=-3;c<=3;c++){ck(6*a+3*b+2*c-(3*b+2*c)===6*a,"trace");trace++;}
let mul=(A,B)=>A.map(row=>B[0].map((_,j)=>row.reduce((s,v,k)=>s+v*B[k][j],0n))),D=[[1n,1n],[-1n,2n]],W=[[0n,-1n],[1n,-1n]],K=mul(W,D),P=[[1n,0n],[0n,1n]];
function inside(A,v){let d=A[0][0]*A[1][1]-A[0][1]*A[1][0];return (A[1][1]*v[0]-A[0][1]*v[1])%d===0n&&(-A[1][0]*v[0]+A[0][0]*v[1])%d===0n;}
for(let n=0;n<=6;n++){let Q=mul(P,D);for(let a=-8;a<=8;a++)for(let b=-8;b<=8;b++){let v=[BigInt(a),BigInt(b)],k=K.map(row=>row[0]*v[0]+row[1]*v[1]);ck(inside(P,v)===inside(Q,k),"K injectivity");conductor++;}P=Q;}
let alpha=.041240,pi=Math.PI,pr=5+4*Math.sqrt(7),pj=10*Math.sqrt(7)-2,norm=Math.hypot(pr,pj),b=alpha*pi*Math.sqrt(3),cr=alpha**3*24*pi/Math.sqrt(6)*pr/norm,ci=alpha**3*24*pi/Math.sqrt(6)*pj/norm,d=alpha**2*4*pi/3,e=alpha**2*(14/Math.sqrt(24))*8*pi/3,f=alpha**3*8*pi/3;
let h12r=b*d+cr*e,h12i=ci*e,h23=e*f,h31r=f*cr,h31i=-f*ci,productIm=h23*(h12r*h31i+h12i*h31r),target=-b*d*e*f*f*ci;
ck(Math.abs(productIm-target)<1e-20,"CP triple");cp++;let h12norm=h12r*h12r+h12i*h12i;ck(Math.abs(h12norm-((b*d)**2+e*e*(cr*cr+ci*ci)+2*b*d*cr*e))<1e-15,"source Gram");cp++;let commDetIm=2*(1-4)*(4-9)*(9-1)*productIm;ck(ci>0&&productIm<0&&commDetIm<0,"signed");cp++;
return {central,tensor,gns,trace,conductor,cp,productIm,commDetIm,h12norm};}
if(typeof module!=="undefined")module.exports={campaign};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(campaign()));

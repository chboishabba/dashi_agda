"use strict";
function check(){
const assert=(x,m)=>{if(!x)throw Error(m)};
let fact=0,prod=0,jensen=0,wrong=0;
const T=[[3n,4n,5n],[5n,12n,13n],[8n,15n,17n],[7n,24n,25n],[20n,21n,29n]];
for(const p of T)for(const q of T)for(const a of T)for(const b of T)for(const c of T)for(const d of T){
 const m0=p[0]*q[0],m1=p[1]*q[1],den=p[2]*q[2],H=m0+m1;
 const u=a[0]*b[0]+a[1]*b[1],ud=a[2]*b[2],v=c[0]*d[0]+c[1]*d[1],vd=c[2]*d[2];
 // joint amplitudes use actual normalized rational square-root rows
 const joint=(p[0]*a[0]*q[0]*b[0]+p[0]*a[1]*q[0]*b[1])*vd+
 (p[1]*c[0]*q[1]*d[0]+p[1]*c[1]*q[1]*d[1])*ud;
 assert(joint===m0*u*vd+m1*v*ud,"midpoint factorization");
 assert(joint<=H*ud*vd&&H<=den,"affinity data processing");
 if(a===c&&b===d){assert(joint===H*u*vd,"product affinity");prod++;}
 // replacing midpoint weights by p marginal changes actual factor in general
 if(joint*p[2]**2n!==H*(p[0]**2n*u*vd+p[1]**2n*v*ud))wrong++;
 fact++;
}
for(let a=1n;a<=8n;a++)for(let b=1n;b<=8n;b++)for(let k=0n;k<=8n;k++)for(let l=0n;l<=8n;l++){
 const m=k>l?k:l,s=a+b,N=a*2n**(m-k)+b*2n**(m-l);
 assert(N**s*2n**(a*k+b*l)>=(s*2n**m)**s,"conditional midpoint Jensen");jensen++;
}
return {factorizations:fact,productCases:prod,wrongMarginalNegativeControls:wrong,dyadicJensen:jensen};
}
console.log(JSON.stringify(check()));

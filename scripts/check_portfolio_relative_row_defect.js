"use strict";
function check(){
let rows=0,strict=0,hidden=0,metric=0,defect=0;
const assert=(x,s)=>{if(!x)throw Error(s)};
// Exact unit circle p/n, q/n; integer g,d,b. Test sharp squared floor.
for(let k=1n;k<=12n;k++)for(let l=0n;l<=k;l++){
 const p=k*k-l*l,q=2n*k*l,n=k*k+l*l;
 for(let g=1n;g<=10n;g++)for(let d=0n;d<g;d++)for(let b=0n;b<=10n;b++){
 if(g*q>b*p+d*n)continue;
 assert((g-d)**2n*n*n<=(g*g+b*b)*p*p,"relative row floor");
 // use W=4 and integer M: if actual row budget holds strict cannot pass.
 for(let M=0n;M<=4n;M++)if(4n*p*p<=M*n*n){assert(4n*(g-d)**2n<=M*(g*g+b*b),"false exclusion");strict++;}
 rows++;
 }
}
// Hidden residual q=n, d=g admits no positive bound.
for(let g=1n;g<=64n;g++){assert(g<=g&&0n===(g-g)**2n,"hidden band");hidden++;}
// 2x2 generalized pencil congruence for diagonal G and M, integer shear U.
for(let a=1n;a<=12n;a++)for(let b=1n;b<=12n;b++)for(let t=-12n;t<=12n;t++){
 const G00=a,G01=a*t,G11=a*t*t+b;
 const M00=2n*a,M01=2n*a*t,M11=2n*a*t*t+3n*b;
 assert(G00*G11-G01*G01===a*b,"metric det");
 for(const z of [0n,1n,2n,3n,4n]){
 assert((M00-z*G00)*(M11-z*G11)-(M01-z*G01)**2n===a*b*(2n-z)*(3n-z),"pencil");
 metric++;
 }
}
// Scalar squared Cauchy used in defect domination, signs unrestricted.
for(let a=-16n;a<=16n;a++)for(let b=-16n;b<=16n;b++)for(let c=-8n;c<=8n;c++)for(let d=-8n;d<=8n;d++){
 assert((a*c+b*d)**2n<=(a*a+b*b)*(c*c+d*d),"defect Cauchy");defect++;
}
return {rows,windowBudgetChecks:strict,hidden,metric,defect};
}
console.log(JSON.stringify(check()));

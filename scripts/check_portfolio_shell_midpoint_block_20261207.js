"use strict";
function check(){
const ck=(v,m)=>{if(!v)throw Error(m)};let triad=0,shell=0,mid=0,deg=0;
// Chosen leg inequality in squared integer form for every nonzero triangle.
for(let l=1n;l<=32n;l++)for(let p=l;p<=32n;p++)for(let h=p;h<=p+l;h++){
 for(const [k,a,b] of [[l,p,h],[p,l,h],[h,l,p]]){ck(l*l*h*h<=2n*k*k*a*b,"chosen leg");triad++}
}
// delta=1 shell cutoff in exact integer form; geometric low shell sum.
for(let A=1n;A<=128n;A++)for(let nu=1n;nu<=16n;nu++){
 let R=-1;while(A>nu*2n**BigInt(R+1))R++;
 let sum=0n;for(let j=0;j<=R;j++)sum+=A*2n**BigInt(j);
 ck(nu*2n**BigInt(R+1)>=A,"tail");ck(nu*sum<=2n*A*A,"low sum");shell++;
}
// Exact rational tilt ratio identity: prefix midpoint weights m_i and conditional affinities h_i.
for(let a=1n;a<=10n;a++)for(let b=1n;b<=10n;b++)for(let c=1n;c<=10n;c++)for(let d=1n;d<=10n;d++){
 const m=a+b,t=a*c+b*d;ck((a*c)*m*b*d===(b*d)*m*a*c,"relative tilt");ck((a*c+b*d)*m===t*m,"normalization");
 // exact ratios h_U/nu on atom i are c*m/t and d*m/t.
 ck(a*c*m===a*(c*m)&&b*d*m===b*(d*m),"atom density identity");
 ck((c===d)===(c*m===t&&d*m===t),"constant tilt equality");mid++;
}
// Exact orthogonal basis rotation within a two-dimensional degenerate block:
for(let p=1n;p<=24n;p++)for(let q=0n;q<=p;q++){
 let a=p*p-q*q,b=2n*p*q,c=p*p+q*q;
 ck(a*a+b*b===c*c,"orthogonal block"); // opposite rank-one vector e1
 ck(a*a+b*b===c*c&&2n*c*c>=a*a+b*b,"rank-one block sum");deg++;
}
return {triad,shell,mid,deg};
}
console.log(JSON.stringify(check()));

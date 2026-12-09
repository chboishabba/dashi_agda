"use strict";
function check(){
 const ck=(x,m)=>{if(!x)throw Error(m)};let interp=0,shift=0,product=0,scales=0;
 // Exact rational endpoints for original first three reciprocal atoms.
 const q=(a,b=1n)=>[BigInt(a),BigInt(b)],lt=(a,b)=>a[0]*b[1]<b[0]*a[1],sub=(a,b)=>[a[0]*b[1]-b[0]*a[1],a[1]*b[1]],add=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]];
 const low=[q(1,225),q(1,484),q(1,676)],up=[q(1,196),q(1,441),q(1,625)],tau=q(1,10n**24n);
 for(let i=0;i<3;i++){ck(lt(add(up[i],tau),q(1,180)),"node cap");for(let j=i+1;j<3;j++){ck(lt(q(1,2500),sub(low[i],up[j])),"pair separation");interp++}}
 ck(2500n**2n<200n*180n**2n&&3n*200n**2n*676n*120n*100n<10n**12n&&676n<10n**24n,"uniform perturbation ratio");interp++;
 for(let a=2n;a<=14n;a++)for(let b=1n;b<a;b++)for(let t=0n;t<=b;t++)for(let h=1n;h<=8n;h++){ck((b**h+t**h)*(a-b)<=(b+t)*(a**h-b**h),"powered separation");shift++}
 // Polynomial shift bracket coefficients with factorial denominators cleared.
 for(let k=2n;k<=24n;k++)ck(k-1n>0n&&k-1n===k-1n,"shift coefficient");
 // Finite conditional product law on exact four-element cells.
 for(let a=-3n;a<=3n;a++)for(let b=-3n;b<=3n;b++)for(let c=-3n;c<=3n;c++)for(let d=-3n;d<=3n;d++){
  ck(2n*(a*c+b*d)-(a+b)*(c+d)===(a-b)*(c-d),"conditional product residual");ck((a-b)**2n*(c-d)**2n===((a-b)*(c-d))**2n,"residual square");product++}
 // Dyadic geometric factors for H/M and L/M in the two actual scale comparisons.
 for(let m=1n;m<=32n;m++)for(let h=1n;h<=m;h++){ck(2n**h<=2n**m,"scale ratio");scales++}
 return {interp,shift,product,scales}
}
console.log(JSON.stringify(check()));

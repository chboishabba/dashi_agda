// Johl Brown / DASHI: original Machin atan coefficients and imaginary
// signed-factorial composition. Classical formal power series identity.
// Independent exact rational composition, not a Bishop kernel receipt.
function audit(){
 const gcd=(a,b)=>{a=a<0n?-a:a;while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
 const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]};
 const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>q(-a[0],a[1]),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),sub=(a,b)=>add(a,neg(b));
 const equal=(a,b)=>a[0]===b[0]&&a[1]===b[1],le=(a,b)=>a[0]*b[1]<=b[0]*a[1],abs=a=>a[0]<0n?neg(a):a;
 const zero=[q(0),q(0)],one=[q(1),q(0)],i=[q(0),q(1)],plus=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],times=(a,b)=>[sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))],scale=(a,r)=>a.map(x=>mul(x,r)),eq=(a,b)=>a.every((x,j)=>equal(x,b[j]));
 const ok=(b,m)=>{if(!b)throw Error(m)},N=64;
 const atan=Array.from({length:N+1},(_,j)=>j%2?scale(i,q((j%4===1?2:-2),j)):zero);
 const convolution=(a,b)=>a.map((_,n)=>{let t=zero;for(let j=0;j<=n;j++)t=plus(t,times(a[j],b[n-j]));return t});
 let power=Array.from({length:N+1},(_,j)=>j?zero:one),composed=power.slice(),factorial=1n;
 for(let k=1;k<=N;k++){power=convolution(power,atan);factorial*=BigInt(k);composed=composed.map((x,j)=>plus(x,scale(power[j],q(1,factorial))))}
 let c=one;const expected=[c];for(let n=1;n<=N;n++){c=times(i,c);expected.push(scale(c,q(2)))}
 for(let n=0;n<=N;n++)ok(eq(composed[n],expected[n]),"literal composition degree "+n);
 let recurrence=0;for(let n=0;n<N-1;n++){ok(eq(plus(scale(composed[n+2],q(n+2)),scale(composed[n],q(n))),scale(times(i,composed[n+1]),q(2))),"cleared recurrence");recurrence++}
 const pow=(x,n)=>{let a=q(1);while(n--)a=mul(a,x);return a};
 const evalPoly=(c,x)=>c.reduceRight((a,b)=>plus(scale(a,x),b),zero);
 const bounds=[];for(const d of [5,239]){
  const t=q(1,d),t2=mul(t,t),den=add(q(1),t2),target=[div(sub(q(1),t2),den),div(mul(q(2),t),den)];
  const value=evalPoly(composed,t),tail=div(mul(q(2),pow(t,N+1)),sub(q(1),t));
  ok(value.every((x,j)=>le(abs(sub(x,target[j])),tail)),"exact geometric tail");
  // Uniform absolute majorant at radius R=1/2:
  // 2 sum R^(2j+1)/(2j+1) <= 4/3 < 2, exp(2) < 9.
  // Hence absolute-composition tail at t <= 9*(2t)^(N+1).
  const majorant=mul(q(9),pow(mul(q(2),t),N+1));
  bounds.push({denominator:d,degree:N,geometricTail:tail.map(String),compositionTail:majorant.map(String)});
 }
 
 // Actual finite atan partial and outer factorial polynomial. Limit
 // this independent rational evaluation to 16 cutoffs: evaluating
 // enormous exact outer denominators is not needed for the theorem.
 const minus=(a,b)=>a.map((v,j)=>sub(v,b[j]));
 const l1=a=>add(abs(a[0]),abs(a[1]));
 let prefixResidualChecks=0,finiteCompositionChecks=0,majorantChecks=0;
 for(const d of [5,239]){
  const t=q(1,d),it=scale(i,t),num=plus(one,it),den=minus(one,it),t2=mul(t,t);
  const target=[div(sub(q(1),t2),add(q(1),t2)),div(mul(q(2),t),add(q(1),t2))];
  let inner=zero,prefix=one,next=scale(it,q(2)),err=minus(prefix,target);
  for(let n=0;n<=N;n++){
   ok(eq(times(den,prefix),minus(num,next)),"all-cutoff denominator telescope");
   ok(eq(times(den,err),scale(next,q(-1))),"exact residual");
   const e2=minus(plus(plus(prefix,next),times(it,next)),target);
   ok(eq(e2,scale(err,neg(t2))),"two-step scalar contraction");
   prefixResidualChecks+=3;
   if(n<=16){
    let outer=one,term=one;
    for(let m=1;m<=n;m++){term=scale(times(term,inner),q(1,m));outer=plus(outer,term)}
    const budget=mul(q(9),pow(mul(q(2),t),n+1));
    ok(le(l1(minus(outer,prefix)),budget),"finite triangle-vs-rectangle bound");
    finiteCompositionChecks++;
   }
   ok(le(l1(inner),mul(q(4,3),mul(q(2),t))),"inner finite absolute mass");majorantChecks++;
   inner=plus(inner,scale(i,mul(q(n%2?-2:2,2*n+1),pow(t,2*n+1))));
   const prev=err;prefix=plus(prefix,next);next=times(it,next);err=minus(prefix,target);
   ok(eq(err,times(it,prev)),"error rotation");prefixResidualChecks++;
  }
 }

 
 // Independent phase-stripped finite polynomial multiplication and
 // complete support checks; arbitrary outer cutoffs, not diagonal only.
 const addPoly=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,j)=>add(a[j]||q(0),b[j]||q(0)));
 const mulPoly=(a,b)=>{const p=Array.from({length:a.length+b.length-1},()=>q(0));for(let i=0;i<a.length;i++)if(a[i][0])for(let j=0;j<b.length;j++)if(b[j][0])p[i+j]=add(p[i+j],mul(a[i],b[j]));return p};
 const evalRealPoly=(a,z)=>a.reduceRight((s,x)=>plus(times(z,s),[x,q(0)]),zero);
 let allCutoffCoefficientChecks=0,stableCoefficientChecks=0,hornerOuterChecks=0,uniformTailChecks=0;
 for(let n=0;n<=6;n++){
  const a=Array.from({length:2*n+1},(_,j)=>j%2?q(2,j):q(0));let p=[q(1)],b=p,f=1n;
  for(let m=0;m<=n+3;m++){
   if(m){p=mulPoly(p,a);f*=BigInt(m);b=addPoly(b,p.map(x=>div(x,q(f))))}
   for(let j=0;j<b.length;j++){ok(le(q(0),b[j])&&le(b[j],q(j?2:1)),"all finite positive domination");allCutoffCoefficientChecks++}
   for(let j=0;j<=Math.min(2*n,m);j++){ok(equal(b[j]||q(0),q(j?2:1)),"actual cutoff locality");stableCoefficientChecks++}
   if(m>=n)for(const d of [2,5,239]){
    const t=q(1,d),z=scale(i,t),v=evalRealPoly(a,z);let direct=one,term=one;
    for(let k=1;k<=m;k++){term=scale(times(term,v),q(1,k));direct=plus(direct,term)}
    const horner=evalRealPoly(b,z);
    ok(eq(horner,direct),"exact finite evaluation homomorphism");hornerOuterChecks++;
    const canonical=evalRealPoly([q(1),...Array(n).fill(q(2))],z),err=minus(horner,canonical),budget=mul(q(8),pow(t,n+1));
    ok(err.every(x=>le(abs(x),budget)),"uniform outer cutoff Horner tail");uniformTailChecks+=2;
   }
  }
 }
 return {coefficients:N+1,recurrence,bounds,prefixResidualChecks,finiteCompositionChecks,majorantChecks,allCutoffCoefficientChecks,stableCoefficientChecks,hornerOuterChecks,uniformTailChecks};
}
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
module.exports={audit};

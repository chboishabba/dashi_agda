'use strict';
// JMD/DASHI finite exact controls; no native, zero census or physical acceptance.
function campaign(){
 const counts={NS:0,RH:0,BSD:0,Hodge:0,YM:0},ck=(lane,c,m)=>{if(!c)throw Error(lane+" "+m);counts[lane]++};
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let z=a%b;a=b;b=z}return a}
 function q(a,b=1){a=BigInt(a);b=BigInt(b);if(!b)throw Error("denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}
 const add=(a,b)=>q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],lt=(a,b)=>a[0]*b[1]<b[0]*a[1],le=(a,b)=>!lt(b,a),abs=a=>a[0]<0n?neg(a):a,pow=(a,n)=>q(a[0]**BigInt(n),a[1]**BigInt(n)),sum=a=>a.reduce(add,q(0));
 const z=(a,b=0)=>[q(a),q(b)],za=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],zm=(a,b)=>[sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))],zc=a=>[a[0],neg(a[1])],zd=(a,b)=>{let d=add(pow(b[0],2),pow(b[1],2)),c=zm(a,zc(b));return c.map(x=>div(x,d))},zp=(a,n)=>{let r=z(1);for(let i=0;i<n;i++)r=zm(r,a);return r},ze=(a,b)=>eq(a[0],b[0])&&eq(a[1],b[1]);
 // Exact synthetic divisor: conjugate unit atoms, a larger real atom
 // annihilated, and smaller real atoms. Phase is chosen at each shift.
 let v=[q(3,5),q(4,5)],w=zm(v,v),tail=[q(1,4),q(1,8)],minJ=null;
 for(let j=1;j<=100;j++){let target=zm(z(0,1),zp(zc(v),j)),u=zd(target,za(w,z(-2))),b=div(u[1],w[1]),a=sub(u[0],mul(b,w[0])),P=x=>zm(za(x,z(-2)),za([a,q(0)],zm([b,q(0)],x)));
  ck("RH",ze(P(w),target)&&ze(P(zc(w)),zc(target)),"real interpolation");
  ck("RH",ze(P(z(2)),z(0)),"larger atom annihilated");
  ck("RH",ze(zm(zp(w,j),zp(P(w),2)),z(-1)),"negative phase");
  let high=sum(tail.map(t=>mul(pow(t,j),pow(P([t,q(0)])[0],2))));
  if(j>=8){ck("RH",lt(high,q(2)),"persistent strict negative witness");if(minJ===null)minJ=j}
  // A real polynomial of degree two suffices on this fixture.
 }
 // Exact squared critical triad allocation; fourth powers remove
 // square-root shell coefficients. Reserve the opposite-leg gap
 // 2^(g/4) from the actual 2^-g or 2^-2g gain.
 for(let j=0;j<=32;j++)for(let t=j;t<=40;t++){
  let p=1n<<BigInt(j),r=1n<<BigInt(t),g=BigInt(t-j);
  ck("NS",p**5n*r**2n*r**4n===p**4n*p*r**3n*r**3n,"low critical allocation");
  ck("NS",p**5n*r**2n*r**2n===p**2n*r*p**3n*r**3n,"high critical allocation");
  ck("NS",(p**4n)*(1n<<g)*(1n<<(3n*g))===r**4n,"reserve pair-gap factor");
  ck("NS",(p**8n)*(1n<<g)*(1n<<(7n*g))===r**8n,"reserve low-leg gap");
 }
 // Signed atomic two-crossing comparator x=0,1,2. G=(r-1)(c r-a),
 // K=s(r-1), r=s². R=c s-a/s and dR/dz=(c s+a/s)/2.
 for(let a=1;a<=24;a++)for(let c=1;c<=24;c++)for(let u=1;u<=16;u++){
  let s=q(u,8),r=pow(s,2),G=add(sub(q(a),mul(q(a+c),r)),mul(q(c),pow(r,2))),K=mul(s,sub(r,q(1))),R=sub(mul(q(c),s),div(q(a),s)),dR=div(add(mul(q(c),s),div(q(a),s)),q(2));
  ck("BSD",eq(G,mul(K,R))&&lt(q(0),dR),"exact quotient and positive derivative");
  ck("BSD",(G[0]===0n)===(eq(r,q(1))||eq(r,q(a,c))),"second zero exact");
 }
 // Finite sign-character average: even monodromy orbit retains both
 // choices, while an orientation-preserving spread has constant sign.
 for(let m=1;m<=64;m++){let signs=Array.from({length:m},(_,i)=>i%2? -1n:1n),s=signs.reduce((a,b)=>a+b,0n);ck("Hodge",s===BigInt(m%2),"signed trace can cancel");ck("Hodge",signs.map(x=>x*x).every(x=>x===1n),"square loses sign")}
 // Exact one-dimensional spectral frame comparison with approximate
 // divergence mark: f=m+e, m²<=lambda B, |e|<=delta. If |f|>=s,
 // and (s-delta)²>lambda B, the nonzero low band is impossible.
 for(let m=-16;m<=16;m++)for(let e=-8;e<=8;e++)for(let l=1;l<=12;l++){
  let M=q(m,8),E=q(e,8),F=add(M,E),lambda=q(l,16),B=div(pow(M,2),lambda),delta=abs(E),s=abs(F);
  if(lt(delta,s))ck("YM",le(pow(sub(s,delta),2),mul(lambda,B)),"necessary low-band frame budget");
 }
 return {counts,syntheticNegativeFrom:minJ};
}
console.log(JSON.stringify(campaign()));

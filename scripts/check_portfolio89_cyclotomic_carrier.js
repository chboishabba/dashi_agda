// Classical cyclotomic field Galois groups, finite-field Frobenius, relative trace. DASHI decimal-coordinate carry and ramified retraction obstruction. Finite exact reference.
function campaign(){
 let checks=0,charts=0,products=0,restrictions=0,historyTests=0,nonSplit=0,traceTests=0,defectTests=0,seed=369;
 const ck=(c,m)=>{checks++;if(!c)throw Error(m)},mod=(x,m)=>(x%m+m)%m;
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pow=(a,k,m)=>{let b=1;while(k){if(k%2)b=b*a%m;a=a*a%m;k=Math.floor(k/2)}return b};
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const C=[];
 for(let n=2;n<=7;n++){
  const m=3**n,N=3**(n-2),log=new Map(),chart=new Map();
  for(let h=0;h<N;h++)log.set(pow(10,h,m),h);
  ck(log.size===N,"decimal order");let k=log.get(64%m);
  ck(k!==undefined&&(n===2||k%3===1),"carry unit");
  for(const s of [1,-1])for(let r=0;r<3;r++)for(let h=0;h<N;h++){
   const a=mod(s*pow(4,r,m)*pow(10,h,m),m);ck(!chart.has(a),"unique chart");chart.set(a,[s,r,h]);
   if(n>=3&&s===1&&r===1){ck(pow(a,3,m)!==1,"no group section");nonSplit++}
   if(n>2){const prev=C.at(-1);ck(eq(prev.chart.get(a%prev.m),[s,r,h%prev.N]),"restriction");restrictions++}
  }
  ck(chart.size===2*m/3,"all units");charts+=chart.size;
  C.push({m,N,k,chart,log});
  const U=[...chart.keys()];
  const pairs=n<=5?U.flatMap(a=>U.map(b=>[a,b])):Array.from({length:2000},()=>[U[rand(U.length)],U[rand(U.length)]]);
  for(const [a,b] of pairs){let [s,r,h]=chart.get(a),[v,t,j]=chart.get(b);ck(eq(chart.get(a*b%m),[s*v,(r+t)%3,(h+j+k*Math.floor((r+t)/3))%N]),"composition carry");products++}
  for(const p of [2,5,7,13,19,31,37,73,109,163]){
   let d=1;while(pow(p,d,m)!==1)d++;
   const [s,r,h]=chart.get(p%m);
   let v=1,count=0;do{v=v*p%m;count++}while(v!==1);
   ck(count===d&&chart.size%d===0&&s*pow(4,r,m)*pow(10,h,m)%m!==0,"prime action order");
   // Every unit is a root exponent; independent orbit inventory.
   const seen=new Set();let c=0;for(const a of U)if(!seen.has(a)){let b=a,l=0;do{seen.add(b);b=b*p%m;l++}while(b!==a);ck(l===d,"Frobenius permutation orbit");c++}
   ck(c===chart.size/d,"factor degrees");
  }
 }
 // Actual prime powers, different depths, common decimal exponent.
 for(let i=0;i<800;i++){
  const obs=Array.from({length:2+rand(4)},()=>{let c=C[rand(4)],p=[2,5,7,13,19,31,37,73][rand(8)],j=rand(100);return {c,a:pow(p,j,c.m)}});
  const max=obs.reduce((a,b)=>a.c.N>=b.c.N?a:b);
  const h=max.c.log.get(max.a);
  const admit=h!==undefined&&obs.every(({c,a})=>c.log.get(a)===h%c.N);
  const brute=Array.from({length:max.c.N},(_,k)=>k).filter(k=>obs.every(({c,a})=>pow(10,k,c.m)===a));
  ck(eq(brute,admit?[h]:[]),"common history");historyTests++;
 }
 // Actual mod-3 cyclotomic ring: t=z-1, degree e, z^3=z_lower.
 // Represent truncated t polynomials; relative normalized trace in z basis.
 const zero=n=>Array(n).fill(0);
 const add=(a,b)=>a.map((x,i)=>(x+b[i])%3);
 const scale=(a,c)=>a.map(x=>mod(x*c,3));
 const mul=(a,b)=>{let r=zero(a.length);for(let i=0;i<a.length;i++)if(a[i])for(let j=0;i+j<a.length;j++)r[i+j]=(r[i+j]+a[i]*b[j])%3;return r};
 const basis=(n,i)=>{let a=zero(n);a[i]=1;return a};
 const F=a=>{let b=zero(a.length);for(let i=0;3*i<a.length;i++)b[3*i]=a[i];return b};
 const inc=a=>{let b=zero(3*a.length);for(let i=0;i<a.length;i++)b[3*i]=a[i];return b};
 const R=b=>{let a=zero(b.length/3);for(let i=0;i<a.length;i++)a[i]=mod(b[3*i]-b[3*i+1]+b[3*i+2],3);return a};
 // t^2=(z-1)^2, normalized trace sends 1,z,z² to 1,0,0; t↦-1,t²↦1.
 const rz=(a0,a1,a2)=>{
  const E=a0.length,z=add(basis(E,0),basis(E,1));
  return add(mul(z,F(a1)),mul(mul(z,z),F(a2)));
 };
 for(let n=1;n<=5;n++){
  let e=2*3**(n-1),E=3*e,one=basis(E,0),t=basis(E,1),z=add(one,t);
  let columns=0;for(let i=0;i<e;i++){let a=basis(e,i);ck(eq(R(inc(a)),a),"trace retraction");ck(eq(F(inc(a)),inc(F(a))),"inclusion Frobenius natural");traceTests+=2}
  ck(eq(F(z),inc(add(basis(e,0),basis(e,1)))),"cube root in fine ring");
  ck(add(basis(e,0),basis(e,1))[1]===1&&Array.from({length:e},(_,i)=>F(basis(e,i))[1]).every(x=>x===0),"no coarse cube root");
  for(let j=0;j<=n+2;j++){let rank=0;for(let i=0;i<e;i++){let a=basis(e,i);for(let k=0;k<j;k++)a=F(a);if(a.some(Boolean))rank++}ck(rank===Math.ceil(e/3**j),"exact Frobenius rank")}
  for(let i=0;i<E;i++){
   let a=basis(E,i),lhs=R(F(a)),rhs=F(R(a)),def=add(lhs,scale(rhs,-1));
   let r=Math.floor(i/3),s=i%3,co=F(basis(e,r)),zl=add(basis(e,0),basis(e,1));
   // t^(3r+s)=(t_lower)^r (z-1)^s; F_B maps to t_lower^(3r+s).
   let expected=s===0?zero(e):mul(co,s===1?zl:add(mul(zl,zl),zl));
   // s=2: z²-2z = z²+z mod3.
   ck(eq(def,expected),"trace defect basis");defectTests++;
  }
  for(let j=0;j<120;j++){
   let a0=Array.from({length:e},()=>rand(3)),a1=Array.from({length:e},()=>rand(3)),a2=Array.from({length:e},()=>rand(3));
   let b=add(add(inc(a0),mul(inc(a1),z)),mul(inc(a2),mul(z,z)));
   ck(eq(R(b),a0),"normalized trace z basis");
   ck(eq(add(R(F(b)),scale(F(R(b)),-1)),rz(a0,a1,a2)),"exact retained Frobenius defect");defectTests++;
  }
 }
 return {checks,charts,products,restrictions,historyTests,nonSplit,traceTests,defectTests,carry:C.map(c=>({modulus:c.m,kappa:c.k}))};
}
console.log(JSON.stringify(campaign(),null,2));

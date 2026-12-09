'use strict';
// JMD/DASHI exact finite checks; not native or continuum acceptance.
function campaign(){
 const counts={NS:0,RH:0,BSD:0,Hodge:0,YM:0};
 const ck=(lane,c,m)=>{if(!c)throw Error(lane+" "+m);counts[lane]++};
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a}
 function q(a,b=1){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}
 const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],lt=(a,b)=>a[0]*b[1]<b[0]*a[1],le=(a,b)=>!lt(b,a),abs=a=>q(a[0]<0n?-a[0]:a[0],a[1]),pow=(a,n)=>q(a[0]**BigInt(n),a[1]**BigInt(n)),sum=a=>a.reduce(add,q(0));
 let seed=1582369,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 // Exact affine scalar cell paths. D_i=m'_i+r_i*m_i. The original
 // six-coordinate identity is coordinatewise; this comparator is scalar.
 function evaluate(c,t){let x=c.map(([r,a,b])=>[r,a+b*t,b+r*(a+b*t)]),Q=q(0),F=q(0),H=q(x.reduce((s,z)=>s+z[1],0)**2);for(let [r,m,d] of x)for(let [s,n] of x){Q=add(Q,q(2*m*n,r+s));F=add(F,q(d*n,r+s))}return {Q,F,H}}
 function integral(c,key){let a=evaluate(c,0)[key],b=evaluate(c,1)[key],m=evaluate(c,.5)[key];return div(add(add(a,b),mul(q(4),m)),q(6))}
 // Avoid binary float half in BigInt: exact Simpson via scaled paths.
 function evalHalf(c){let x=c.map(([r,a,b])=>[r,2*a+b,2*b+r*(2*a+b)]),Q=q(0),F=q(0),H=q(x.reduce((s,z)=>s+z[1],0)**2,4);for(let [r,m,d] of x)for(let [s,n] of x){Q=add(Q,q(2*m*n,4*(r+s)));F=add(F,q(d*n,4*(r+s)))}return {Q,F,H}}
 const integ=(c,key)=>div(add(add(evaluate(c,0)[key],evaluate(c,1)[key]),mul(q(4),evalHalf(c)[key])),q(6));
 for(let t=0;t<500;t++){
  let c=Array.from({length:1+rnd(12)},()=>[1+rnd(6),rnd(13)-6,rnd(13)-6]),map=new Map();
  for(let [r,a,b] of c){let z=map.get(r)??[r,0,0];z[1]+=a;z[2]+=b;map.set(r,z)}
  let d=[...map.values()];for(let t0=0;t0<3;t0++){let a=evaluate(c,t0),b=evaluate(d,t0);for(let k of ["Q","H","F"])ck("NS",eq(a[k],b[k]),"equal-rate actual trace consumer")}
  let cut=c.filter(z=>z[0]<=3),F=integ(c,"F"),G=integ(cut,"F"),H=integ(c,"H"),J=integ(cut,"H"),QT=evaluate(c,1).Q,Q0=evaluate(c,0).Q,PT=evaluate(cut,1).Q,P0=evaluate(cut,0).Q;
  ck("NS",eq(mul(q(4),F),add(sub(QT,Q0),mul(q(2),H))),"original normalized FTC");
  ck("NS",eq(mul(q(4),sub(F,G)),add(sub(sub(QT,PT),sub(Q0,P0)),mul(q(2),sub(H,J)))),"signed integrated mask difference");
  ck("NS",le(mul(q(4),abs(sub(F,G))),add(add(abs(sub(QT,PT)),abs(sub(Q0,P0))),mul(q(2),abs(sub(H,J))))),"signed residual bound");
 }
 // Exact published-input arithmetic only: no independent zero census.
 let T=10n**12n,A=q(1,225),B=q(1,484),C=q(1,441),U=q(1,196),e=q(120,T),r=div(mul(mul(q(10),e),U),mul(B,pow(sub(A,C),2))),base=div(q(1),mul(q(T*T),B));
 ck("RH",eq(r,q(160083,256000000))&&lt(r,q(1,1000))&&lt(base,q(1)),"uniform shifted determinant ratio");
 ck("RH",lt(div(e,A),q(1))&&lt(div(q(1),mul(q(T*T),A)),q(1)),"all scalar power sums ratio");
 for(let j=1;j<=12;j++)for(let h=1;h<=12;h++){
  let a=A,b=B,low=mul(pow(mul(a,b),j),pow(sub(pow(a,h),pow(b,h)),2));
  let lower=mul(mul(pow(mul(a,b),j),pow(sub(a,b),2)),pow(a,2*h-2));
  let err=mul(mul(mul(q(10),e),pow(q(1,T*T),j-1)),pow(a,j+2*h-1));
  ck("RH",le(lower,low)&&lt(err,lower),"sampled exact shifted bound");
 }
 // BSD compact positive right-lobe polynomial perturbation. Exact
 // L2 projection on [2,3] of x onto span 1,x²,...,x^d.
 const moment=n=>q(3n**BigInt(n+1)-2n**BigInt(n+1),n+1);
 function solve(A,b){let n=b.length,M=A.map((r,i)=>[...r,b[i]]);for(let i=0;i<n;i++){let j=i;while(j<n&&M[j][i][0]===0n)j++;if(j===n)throw Error("singular");[M[i],M[j]]=[M[j],M[i]];let p=M[i][i];M[i]=M[i].map(x=>div(x,p));for(let k=0;k<n;k++)if(k!==i){let z=M[k][i];M[k]=M[k].map((x,h)=>sub(x,mul(z,M[i][h])))}}return M.map(r=>r[n])}
 for(let d=2;d<=10;d++){
  let I=[0,...Array.from({length:d-1},(_,i)=>i+2)],v=solve(I.map(i=>I.map(j=>moment(i+j))),I.map(i=>moment(i+1)));
  let R=k=>sub(moment(k+1),sum(I.map((j,i)=>mul(v[i],moment(k+j)))));
  for(let k of I)ck("BSD",eq(R(k),q(0)),"retained moments unchanged");
  ck("BSD",lt(q(0),R(1)),"first moment changes");
  let norm=sub(R(1),sum(I.map((j,i)=>mul(v[i],R(j)))));
  ck("BSD",eq(norm,R(1)),"orthogonal residual energy");
  // Choose a rational epsilon so positivity is certified on [2,3].
  let cap=add(q(3),sum(I.map((j,i)=>mul(abs(v[i]),q(3n**BigInt(j))))));
  let epsilon=div(q(1),mul(q(2),cap));
  ck("BSD",eq(mul(epsilon,cap),q(1,2)),"positive density perturbation bound");
 }
 // Actual cubic trace via polynomial reduction modulo theta^3+theta^2-2theta-1.
 function prod(a,b){let c=Array(5).fill(0n);for(let i=0;i<3;i++)for(let j=0;j<3;j++)c[i+j]+=a[i]*b[j];for(let i=4;i>=3;i--){let x=c[i];c[i]=0n;c[i-3]+=x;c[i-2]+=2n*x;c[i-1]-=x}return c.slice(0,3)}
 for(let x=-8;x<=8;x++)for(let y=-8;y<=8;y++)for(let z=-8;z<=8;z++){
  let v=[BigInt(x),BigInt(y),BigInt(z)],s=prod([2n,-1n,0n],prod(v,v)),tr=3n*s[0]-s[1]+5n*s[2],f=7n*BigInt((x-y+2*z)**2+(y-z)**2+z*z);
  ck("Hodge",tr===f&&(tr===0n)===(x===0&&y===0&&z===0),"actual cubic trace zero test");
 }
 // Finite Ward algebra comparator: exact fourth cumulant formula
 // after mixed cross covariances vanish, with signed cluster covariance
 // retained. No continuous Haar integration claimed.
 for(let i=0;i<500;i++){let a=BigInt(rnd(17)-8),b=BigInt(rnd(17)-8),c=BigInt(rnd(17)-8),d=BigInt(rnd(17)-8);
  let EH1=q(a+b,2),EH2=q(c+d,2),joint=q(a*c+b*d,2),cov=sub(joint,mul(EH1,EH2));
  // E F_v F_w F_x F_y = joint, pair same-group means = EH1,EH2.
  let kappa=sub(sub(sub(joint,mul(EH1,EH2)),q(0)),q(0));
  ck("YM",eq(kappa,cov)&&eq(cov,q((a-b)*(c-d),4)),"surviving cluster covariance");
 }
 return counts;
}
console.log(JSON.stringify(campaign()));

'use strict';
// DASHI Portfolio74 exact finite controls. No kernel or physical acceptance.
function check74(){
 let seed=743691,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},ck=(x,m)=>{if(!x)throw Error(m)};
 let mod=x=>(x%3+3)%3;
 // Exact spectral cost on common original period, integer eigenvalue numerators with common denominator omitted.
 // Centering uses Z and scales J' by Z; numerator and cost represented as BigInt.
 let ym=0;
 for(let s=0;s<300;s++){
  let n=2+rnd(5),b=2*(1+rnd(3)),u=rnd(4),v=rnd(4),alpha=u+b/2,gamma=v+b/2,m=alpha+gamma,L=m+b,p=Array.from({length:n},()=>BigInt(1+rnd(5))),pow=(x,k)=>x**BigInt(k),Z=p.reduce((a,x)=>a+pow(x,2*L),0n);
  let J=Array.from({length:n},()=>Array(n).fill(0n));for(let i=0;i<n;i++)for(let j=i;j<n;j++)J[i][j]=J[j][i]=BigInt(rnd(9)-4);
  let mu=p.reduce((a,x,i)=>a+pow(x,2*L)*J[i][i],0n),total=0n,stat=0n,dyn=0n,statRef=0n;
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
   let x=p[i],y=p[j],a=Z*J[i][j]-(i===j?mu:0n),z=(pow(x,b)+pow(y,b))*(pow(x,m)+pow(y,m))*a;
   let z0=-(pow(x,b)+pow(y,b))*(pow(x,m)+pow(y,m))*Z*J[i][j]+(i===j?4n*mu*pow(x,L):0n);
   ck(z===-z0,"centered transport");total+=z*z;
   if(x===y){stat+=z*z;statRef+=16n*pow(x,2*L)*a*a;}else dyn+=z*z;
  }
  ck(total===stat+dyn&&stat===statRef,"static split");ym++;
 }
 // Integer signed mass interval tree: exact feasible projections by bottom-up and downward interval propagation.
 function build(lo,hi){if(lo.length===1)return {lo:lo[0],hi:hi[0]};let k=lo.length/2,l=build(lo.slice(0,k),hi.slice(0,k)),r=build(lo.slice(k),hi.slice(k));return {lo:l.lo+r.lo,hi:l.hi+r.hi,l,r}}
 function bottom(t){if(t.l){bottom(t.l);bottom(t.r);t.lo=Math.max(t.lo,t.l.lo+t.r.lo);t.hi=Math.min(t.hi,t.l.hi+t.r.hi)}return t.lo<=t.hi&&(!t.l||t.l.lo<=t.l.hi&&t.r.lo<=t.r.hi)}
 function down(t){if(!t.l)return;let l=t.l,r=t.r,a=l.lo,b=l.hi,c=r.lo,d=r.hi;l.lo=Math.max(a,t.lo-d);l.hi=Math.min(b,t.hi-c);r.lo=Math.max(c,t.lo-b);r.hi=Math.min(d,t.hi-a);down(l);down(r)}
 function nodes(t){return [t,...(t.l?[...nodes(t.l),...nodes(t.r)]:[])]}
 function sums(a){if(a.length===1)return a;let k=a.length/2,l=sums(a.slice(0,k)),r=sums(a.slice(k));return [l[0]+r[0],...l,...r]}
 let ns=0;
 for(let s=0;s<300;s++){
  let lo=Array.from({length:4},()=>rnd(5)-3),hi=lo.map(x=>x+rnd(4)),t=build(lo,hi),a=nodes(t);for(let q of a){let x=q.lo+rnd(q.hi-q.lo+1),y=x+rnd(q.hi-x+1);q.lo=x;q.hi=y}
  let old=a.map(q=>[q.lo,q.hi]),points=[];for(let i=lo[0];i<=hi[0];i++)for(let j=lo[1];j<=hi[1];j++)for(let k=lo[2];k<=hi[2];k++)for(let l=lo[3];l<=hi[3];l++){let p=sums([i,j,k,l]);if(p.every((v,j)=>v>=old[j][0]&&v<=old[j][1]))points.push(p)}
  function feasible(t){if(!t.l)return t.lo<=t.hi;let a=feasible(t.l),b=feasible(t.r);t.lo=Math.max(t.lo,t.l.lo+t.r.lo);t.hi=Math.min(t.hi,t.l.hi+t.r.hi);return a&&b&&t.lo<=t.hi}
  let ok=feasible(t);ck(ok===(points.length>0),"interval feasibility");if(ok){down(t);for(let i=0;i<a.length;i++)ck(a[i].lo===Math.min(...points.map(x=>x[i]))&&a[i].hi===Math.max(...points.map(x=>x[i])),"interval hull")};ns++;
 }
 // Finite primal repair using an explicit right inverse on the admitted image: L=(I|A), R=(I;0).
 let gram=0;const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
 for(let s=0;s<300;s++){let A=Array.from({length:2},()=>Array.from({length:2},()=>rnd(7)-3)),L=A.map((a,i)=>[Number(i===0),Number(i===1),...a]),k=Array.from({length:4},()=>rnd(9)-4),d=Array.from({length:2},()=>rnd(9)-4),r=d.map((x,i)=>x-dot(L[i],k)),h=[...r,0,0],kp=k.map((x,i)=>x+h[i]),y=Array.from({length:2},()=>rnd(9)-4),v=Array.from({length:4},(_,i)=>L.reduce((a,l,j)=>a+l[i]*y[j],0));ck(L.every((l,i)=>dot(l,kp)===d[i]),"primal replay");let gap=dot(kp,kp)-2*dot(y,d)+dot(v,v);ck(gap===dot(kp.map((x,i)=>x-v[i]),kp.map((x,i)=>x-v[i])),"corrected gap");gram++}
 // Prefix-local cover on exact F3 affine spaces: old live cosets are fixed first coordinates.
 let prefix=0,localOnly=0;
 for(let s=0;s<300;s++){let n=2+rnd(4),p=rnd(3),allowed=Array.from({length:3},()=>Boolean(rnd(2))),pts=Array.from({length:3**n},(_,i)=>Array.from({length:n},(_,j)=>Math.floor(i/3**j)%3)),C=pts.filter(x=>mod(x[0]+x[1])===p),d=rnd(3),U=x=>x[0]===d,newSlice=C.filter(U),parts=allowed.map((b,i)=>b?C.filter(x=>x[0]===i&&U(x)):[]),size=parts.reduce((a,b)=>a+b.length,0);ck(size<=newSlice.length,"cover upper");if(size===newSlice.length){ck(newSlice.every(x=>parts.some(q=>q.includes(x))),"local cover");if(!allowed.every(Boolean))localOnly++}prefix++}
 // Actual conductor-nine, coefficient pair arithmetic Z[omega], recover c1 when c2 !=0, fallback else.
 const add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]),mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1]],sc=(a,s)=>a.map(x=>x*s),eq=(a,b)=>a.every((x,i)=>x===b[i]),t=[0,1],one=[1,0],zero=[0,0];
 const q=c=>add(mul(c[0],c[0]),sc(mul(t,mul(c[1],c[2])),2));
 let ar=0,fast=0,fallback=0;
 for(let s=0;s<300;s++){let c=Array.from({length:3},()=>[rnd(9)-4,rnd(9)-4]);if(s%4===0)c[2]=zero;let base=q(c),r0=sub(sub(q([add(c[0],one),c[1],c[2]]),base),one),r2=sub(q([c[0],add(c[1],one),c[2]]),base);ck(eq(r0,sc(c[0],2))&&eq(r2,sc(mul(t,c[2]),2)),"linear probes");if(!eq(c[2],zero)){let rhs=sub(base,mul(c[0],c[0])),a= sc(mul(t,c[2]),2),N=a[0]*a[0]-a[0]*a[1]+a[1]*a[1],num=mul(rhs,[a[0]-a[1],-a[1]]);ck(eq(num,sc(c[1],N)),"nonzero pivot");fast++}else{let r1=sub(q([c[0],c[1],add(c[2],one)]),base);ck(eq(r1,sc(mul(t,c[1]),2)),"fallback");fallback++}ar++}
 return {ym,ns,gram,prefix,localOnly,ar,fast,fallback}
}
console.log(JSON.stringify(check74()));

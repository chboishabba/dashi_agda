'use strict';
// Johl Brown / DASHI agent-assisted. Exact finite rational/integer controls only; not continuum, kernel, actual modular symbols, or GPU proof.
function run369() {
  const out={NS:0,RH:0,BSD:0,Hodge:0,PNP:0,YM:0};
  function ck(l,x,m){if(!x)throw Error(l+": "+m);out[l]++}
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a}
  function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
  const add=(x,y)=>q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>q(x[0]*y[0],x[1]*y[1]),div=(x,y)=>q(x[0]*y[1],x[1]*y[0]),pow=(x,n)=>q(x[0]**BigInt(n),x[1]**BigInt(n)),abs=x=>q(x[0]<0n?-x[0]:x[0],x[1]),eq=(x,y)=>x[0]===y[0]&&x[1]===y[1],le=(x,y)=>x[0]*y[1]<=y[0]*x[1],sum=xs=>xs.reduce(add,q(0));
  const z=(a,r)=>q(r-a,r+a),b=(a,r)=>q(1,r+a),ker=(r,s)=>q(1,r+s);
  const geom=(x,n)=>sum(Array.from({length:n},(_,j)=>pow(x,j)));
  for(let a of [3,9,27])for(let r=1;r<=Math.min(3*a,31);r++)for(let s=1;s<=Math.min(3*a,31);s++)for(let n=0;n<=5;n++){
    let x=mul(z(a,r),z(a,s)),part=mul(mul(q(2*a),mul(b(a,r),b(a,s))),geom(x,n)),rem=mul(pow(x,n),ker(r,s));
    ck("NS",eq(add(part,rem),ker(r,s)),"Cayley exact");
    if(3*r>=a&&3*s>=a)ck("NS",le(abs(rem),mul(q(1,4**n),ker(r,s))),"ternary band");
  }
  const gram=(r,x,y)=>sum(r.flatMap((ri,i)=>r.map((rj,j)=>mul(ker(ri,rj),mul(x[i],y[j])))));
  const feature=(a,r,x,h)=>sum(r.map((ri,i)=>mul(mul(b(a,ri),pow(z(a,ri),h)),x[i])));
  for(let a of [2,3,5])for(let u=-2;u<=2;u++)for(let v=-2;v<=2;v++)for(let w=-2;w<=2;w++)for(let n=0;n<=4;n++){
    let r=[1,3,8],x=[q(u),q(v),q(w)],y=[q(w),q(2-u),q(-v)];
    let xz=x.map((xi,i)=>mul(xi,pow(z(a,r[i]),n))),yz=y.map((yi,i)=>mul(yi,pow(z(a,r[i]),n)));
    const cut=(x,y)=>mul(q(2*a),sum(Array.from({length:n},(_,h)=>mul(feature(a,r,x,h),feature(a,r,y,h)))));
    let tail=gram(r,xz,xz),mix=gram(r,xz,yz);
    ck("NS",eq(gram(r,x,x),add(cut(x,x),tail))&&le(q(0),tail),"positive coherent remainder");
    ck("NS",eq(gram(r,x,y),add(cut(x,y),mix))&&le(pow(mix,2),mul(tail,gram(r,yz,yz))),"signed tangent remainder");
  }
  const split=(p,m)=>{let t=((p+(m-1)/2)%m+m)%m-(m-1)/2;return [(p-t)/m,t]};
  for(let m of [3,9,27])for(let p=-36;p<=36;p++)for(let s=-36;s<=36;s++){
    let [P,r]=split(p,m),[Q,t]=split(s,m),[c,k]=split(r+t,m);
    ck("NS",m*(P+Q+c)+k===p+s&&Math.abs(c)<=1,"balanced carry");
  }
  // RH rational coordinate analog of exact paired far-zero expansion.
  for(let a=2;a<=20;a++)for(let d=-1;d<=1;d++)for(let n=0;n<=8;n++){
    let x=q(d,a),D=sub(q(1,a+d),q(1,a));
    let part=sum(Array.from({length:n},(_,j)=>mul(q(1,a),pow(neg(x),j+1))));
    ck("RH",eq(D,add(part,mul(pow(neg(x),n),D))),"paired tail exact");
    ck("RH",le(abs(mul(pow(neg(x),n),D)),mul(pow(abs(x),n),abs(D))),"tail bound");
  }
  // BSD integer-lift firewall; no claim these numerators are modular symbols.
  for(let p of [3,5,11])for(let m=1;m<=4;m++)for(let z=-80;z<=80;z++){
    let M=p**m;if(z%M===0&&Math.abs(z)<M)ck("BSD",z===0,"strict lift");
    if(z%M===0&&z!==0)ck("BSD",Math.abs(z)>=M,"nonzero minimum");
  }
  const T=[[3,-1,5],[-1,5,-4],[5,-4,13]];
  let det=T[0][0]*(T[1][1]*T[2][2]-T[1][2]*T[2][1])-T[0][1]*(T[1][0]*T[2][2]-T[1][2]*T[2][0])+T[0][2]*(T[1][0]*T[2][1]-T[1][1]*T[2][0]);
  ck("Hodge",det===49,"cubic trace determinant");
  for(let a=-4;a<=4;a++)for(let b=-4;b<=4;b++)for(let c=-4;c<=4;c++){
    let x=[a,b,c],y=T.map(row=>row.reduce((s,v,i)=>s+v*x[i],0));
    ck("Hodge",y.every(v=>v===0)===x.every(v=>v===0),"joint orientation trace");
  }
  let rates=[1,2,3],x=[q(1),q(-2),q(1)];ck("PNP",eq(sum(x),q(0))&&eq(sum(x.map((v,i)=>mul(v,q(rates[i])))),q(0))&&eq(gram(rates,x,x),q(1,30)),"declared linear feature collision");
  // YM p=2 finite two-point product-tail Cauchy-Schwarz control.
  for(let f0=-4;f0<=4;f0++)for(let f1=-4;f1<=4;f1++)for(let g0=-4;g0<=4;g0++)for(let g1=-4;g1<=4;g1++)for(let K=1;K<=4;K++){
    let f=[f0,f1],g=[g0,g1],p=f.map((v,i)=>v*g[i]),mask=f.map(v=>Math.abs(v)>K?1:0);
    let tail=p.reduce((s,v,i)=>s+Math.abs(v)*mask[i],0),P2=p.reduce((s,v)=>s+v*v,0),F2=f.reduce((s,v)=>s+v*v,0);
    ck("YM",tail*tail*K*K<=P2*F2,"separated product-tail p2");
  }
  return out;
}
console.log(JSON.stringify(run369()));

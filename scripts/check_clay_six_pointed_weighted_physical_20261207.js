'use strict';
// Johl Brown (JMD) / DASHI integration. Exact local arithmetic controls,
// actual sampled Fourier cells but no trajectory, no native kernel.
function campaign(){
 const counts={NS:0,RH:0,BSD:0,Hodge:0,YM:0};
 const ck=(lane,x,m)=>{if(!x)throw Error(lane+" "+m);counts[lane]++};
 const add=(a,b)=>a.map((x,i)=>x+b[i]),neg=a=>a.map(x=>-x),mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],cj=a=>[a[0],-a[1]],scale=(a,b)=>a.map(x=>x*b),sum=xs=>xs.reduce(add,[0,0]),dot=(k,v)=>sum(v.map((x,i)=>scale(x,k[i]))),cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
 const cvec=(k,a,b)=>{let r=cross(k,a),i=cross(k,b);return r.map((x,j)=>[x,i[j]])};
 const phase=(k,a)=>[[1,0],[0,1],[-1,0],[0,-1]][((k.reduce((s,x,i)=>s+x*a[i],0)%4)+4)%4];
 const energyCell=(p,q,k,u,v,w)=>{
  let a=dot(q,u),b=dot(p,v),F=u.map((x,i)=>mul([0,1],add(mul(a,v[i]),mul(b,x))));
  let K=k.reduce((s,x)=>s+x*x,0),df=dot(k,F);
  let P=F.map((x,i)=>add(scale(x,K),scale(df,-k[i])));
  return -sum(P.map((x,i)=>mul(cj(w[i]),x)))[0]; // K times real original transfer
 };
 let seed=3691581,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n,vec=()=>Array.from({length:3},()=>rnd(9)-4);
 let nonzero=0,incidences=0;
 for(let trial=0;trial<1500;trial++){
  let p=vec(),q=vec(),k=add(p,q);
  if([p,q,k].some(a=>a.every(x=>!x))||p.every((x,i)=>x===q[i])||[p,q].some(a=>a.every((x,i)=>x===-k[i])))continue;
  let u=cvec(p,vec(),vec()),v=cvec(q,vec(),vec()),w=cvec(k,vec(),vec()),T=energyCell(p,q,k,u,v,w);
  incidences++;nonzero+=Number(T!==0);
  ck("NS",energyCell(neg(p),neg(q),neg(k),u.map(cj),v.map(cj),w.map(cj))===T,"actual oriented transfer even");
  for(let a of [[1,0,0],[0,1,0],[0,0,1],[1,2,3]]){
   ck("NS",energyCell(p,q,k,u.map(z=>mul(phase(p,a),z)),v.map(z=>mul(phase(q,a),z)),w.map(z=>mul(phase(k,a),z)))===T,"actual moving origin");
  }
 }
 // Exact scaled dyadic parent Cauchy/Fubini. Use common denominator
 // 4^n for all geometric weights; no floating square-root estimate.
 for(let n=1;n<=9;n++)for(let i=0;i<60;i++){
  let z=Array.from({length:n},()=>BigInt(rnd(7))),den=4n**BigInt(n),lhs=0n,rhs=0n;
  for(let t=0;t<n;t++){let a=0n,b=0n,w=0n;for(let j=0;j<=t;j++){let g=den/(4n**BigInt(t-j));a+=g*z[j];b+=g*z[j]*z[j];w+=g}
    ck("NS",a*a<=w*b,"weighted parent CS");lhs+=(1n<<BigInt(t))*a*a}
  for(let j=0;j<n;j++)rhs+=(1n<<BigInt(j))*z[j]*z[j];
  ck("NS",3n*lhs<=8n*den*den*rhs,"parent weighted square sum");
 }
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a}
 function Q(a,b=1){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}
 const qa=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),qm=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),qs=(a,b)=>qa(a,[-b[0],b[1]]),qd=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),qp=(a,n)=>Q(a[0]**BigInt(n),a[1]**BigInt(n)),qe=(a,b)=>a[0]===b[0]&&a[1]===b[1],ql=(a,b)=>a[0]*b[1]<=b[0]*a[1],qsum=xs=>xs.reduce(qa,Q(0));
 for(let d=2;d<=24;d++)for(let a=-d;a<=d;a++)for(let n=0;n<=6;n++)for(let k=0;k<=6;k++){
  let x=Q(a,d),w=x,term=(n,k)=>qm(w,qm(qp(x,n),qp(qs(Q(1),x),k)));
  ck("RH",qe(term(n,k),qa(term(n+1,k),term(n,k+1))),"pointed moment split");
  if(a>=0)ck("RH",ql(Q(0),term(n,k)),"positive half carrier");
 }
 // signed mass zero: translated first and second moments.
 for(let a=0;a<=6;a++)for(let b=a+1;b<=8;b++)for(let c=b+1;c<=10;c++)for(let p=0;p<=10;p++)for(let h=-2;h<=4;h++){
  let x=[a,b,c],w=[p,-10,10-p],moment=(k,h)=>x.reduce((s,v,i)=>s+w[i]*(v-h)**k,0);
  ck("BSD",moment(1,h)===moment(1,0)&&moment(2,h)===moment(2,0)-2*h*moment(1,0),"mobile moment");
 }
 const mm=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,x,i)=>s+x*b[i][j],0))),ms=(a,b)=>a.map((r,i)=>r.map((x,j)=>x-b[i][j])),me=(a,b)=>a.every((r,i)=>r.every((x,j)=>x===b[i][j])),P=[[1,0,0],[0,1,0],[0,0,0]],I=[[1,0,0],[0,1,0],[0,0,1]],C=ms(I,P),br=(a,b)=>ms(mm(a,b),mm(b,a)),corner=a=>mm(mm(P,a),P);
 for(let i=0;i<400;i++){
  let a=Array.from({length:3},()=>vec().slice(0,3)),b=Array.from({length:3},()=>vec().slice(0,3));
  ck("Hodge",me(ms(corner(br(a,b)),br(corner(a),corner(b))),ms(mm(mm(mm(mm(P,a),C),b),P),mm(mm(mm(mm(P,b),C),a),P))),"actual algebra excursion");
 }
 let a=[[0,0,1],[0,0,0],[1,0,0]],b=[[0,0,0],[0,0,1],[0,1,0]];
 ck("Hodge",me(corner(br(a,b)),[[0,1,0],[-1,0,0],[0,0,0]]),"nonzero skew complement control");
 // Rational midpoint likelihood roots v=e^{S/2}; exact even pair average.
 for(let w=1;w<8;w++)for(let a=1;a<7;a++)for(let b=1;b<7;b++)for(let c=1;c<5;c++){
  let p=[Q(w,8),Q(8-w,8)],v=[Q(a,c),Q(b,c)];
  let left=qm(qsum(p.map((x,i)=>qm(x,v[i]))),qsum(p.map((x,i)=>qd(x,v[i]))));
  let right=qsum(p.flatMap((x,i)=>p.map((y,j)=>qm(qm(x,y),qm(Q(1,2),qa(qd(v[i],v[j]),qd(v[j],v[i])))))));
  ck("YM",qe(left,right)&&ql(Q(1),left),"exact even midpoint score");
 }
 return {counts,incidences,nonzero};
}
console.log(JSON.stringify(campaign()));

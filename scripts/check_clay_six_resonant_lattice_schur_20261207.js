'use strict';
// JMD / DASHI exact finite controls, not continuum or kernel acceptance.
function campaign(){
 const counts={NS:0,RH:0,BSD:0,Hodge:0,YM:0},ck=(lane,c,m)=>{if(!c)throw Error(lane+" "+m);counts[lane]++};
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),sq=a=>dot(a,a);
 let fibres=0,nearCells=0;
 // Actual shifted-sphere parity and counting on complete finite boxes.
 for(let a=-4;a<=4;a++)for(let b=-4;b<=4;b++)for(let c=-4;c<=4;c++){
  let k=[a,b,c];if(!sq(k))continue;
  let H=2**Math.floor(Math.log2(Math.sqrt(sq(k)))),D=Math.floor(Math.sqrt(H)),countsD=new Map();
  for(let x=-12;x<=12;x++)for(let y=-12;y<=12;y++)for(let z=-12;z<=12;z++){
   let p=[x,y,z],q=k.map((v,i)=>v-p[i]),d=dot(p,q);
   if(Math.abs(d)>D||!sq(p)||!sq(q))continue;
   let j=p.map((v,i)=>2*v-k[i]);
   ck("NS",sq(j)===sq(k)-4*d&&j.every((v,i)=>(v+k[i])%2===0),"shifted sphere and parity");
   ck("NS",Math.max(sq(p),sq(q))<=9*H*H&&4*Math.max(sq(p),sq(q))>=H*H,"actual bounded and comparable input");
   countsD.set(d,(countsD.get(d)??0)+1);nearCells++;
  }
  for(let [d,N] of countsD){let n=sq(k)-4*d,R=Math.floor(Math.sqrt(n)),all=0;for(let i=-R;i<=R;i++)for(let j=-R;j<=R;j++){let r=n-i*i-j*j;if(r>=0&&Math.floor(Math.sqrt(r))**2===r)all+=r===0?1:2}
   ck("NS",N<=all,"sphere counting injection");fibres++;
  }
 }
 // Actual convolution restriction on one fixed output: exact scalar
 // Cauchy for product amplitudes and high-band assignment, independent
 // of sign; the global count and vector norm estimates are analytic.
 let seed=369171,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 for(let t=0;t<3000;t++){
  let n=rnd(40),a=Array.from({length:n},()=>BigInt(rnd(31)-15)),s=a.reduce((x,y)=>x+y,0n),ss=a.reduce((x,y)=>x+y*y,0n);
  ck("NS",s*s<=BigInt(n)*ss,"finite fibre Cauchy");
 }
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let r=a%b;a=b;b=r}return a}
 function q(a,b=1){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero divisor");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}
 const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],le=(a,b)=>a[0]*b[1]<=b[0]*a[1],abs=a=>q(a[0]<0n?-a[0]:a[0],a[1]),pow=(a,n)=>q(a[0]**BigInt(n),a[1]**BigInt(n)),sum=a=>a.reduce(add,q(0));
 // Actual reciprocal tail sum with exact rational addresses.
 for(let n=2;n<=80;n++)ck("NS",le(q(1,n*n),sub(q(1,n-1),q(1,n))),"reciprocal telescoping");
 // Taylor-to-Hankel obstruction with strictly positive first moments.
 for(let a=1;a<=12;a++)for(let b=0;b<=12;b++)for(let c=0;c<=12;c++){
  let e1=q(a,4),e2=q(b,5),e3=q(c,7),p2=sub(pow(e1,2),mul(q(2),e2)),p3=add(sub(pow(e1,3),mul(q(3),mul(e1,e2))),mul(q(3),e3));
  ck("RH",eq(sub(mul(e1,p3),pow(p2,2)),sub(add(mul(pow(e1,2),e2),mul(q(3),mul(e1,e3))),mul(q(4),pow(e2,2)))),"first Hankel formula");
 }
 let p2=q(1,5),p3=q(1,100);ck("RH",le(q(0),p2)&&le(q(0),p3)&&eq(sub(p3,pow(p2,2)),q(-3,100)),"positive moments negative minor");
 ck("RH",le(q(4,5),q(1))&&le(q(42,100),q(64,100)),"Turan countermodel");
 // Relative central-root residual with actual signed scalar equation,
 // including exact zero and both root orientations.
 for(let a=1;a<=8;a++)for(let w=-12;w<=12;w++)for(let k=0;k<=8;k++)for(let t=-k;t<=k;t++){
  let A=q(a),W=q(w,7),kap=q(k,10),aw=mul(A,W),tail=mul(q(t,10),aw),m=neg(add(aw,tail));
  ck("BSD",le(mul(sub(q(1),kap),abs(aw)),abs(m))&&le(abs(add(aw,m)),mul(kap,abs(aw))),"relative squared-root error");
  ck("BSD",w===0?eq(m,q(0)):m[0]*BigInt(w)<0n,"opposite signed root");
 }
 // Actual corner transfer on block matrices, embedding source sector
 // into complement; simple controls, not a construction of algebraic cycles.
 const mm=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,x,i)=>s+x*b[i][j],0))),me=(a,b)=>a.every((r,i)=>r.every((x,j)=>x===b[i][j]));
 const P=[[1,0,0,0],[0,1,0,0],[0,0,0,0],[0,0,0,0]],S=[[0,0,0,0],[0,0,0,0],[1,0,0,0],[0,1,0,0]],T=S[0].map((_,i)=>S.map(r=>r[i]));
 for(let i=0;i<500;i++){let a=rnd(17)-8,b=rnd(17)-8,c=rnd(17)-8,d=rnd(17)-8,J=[[a,b,0,0],[c,d,0,0],[0,0,0,0],[0,0,0,0]],A=[[0,0,0,0],[0,0,0,0],[0,0,a,b],[0,0,c,d]];
  ck("Hodge",me(mm(T,S),P)&&me(mm(A,S),mm(S,J))&&me(mm(mm(T,A),S),J),"complementary intertwiner transfer");
 }
 // Exact regularized Schur lift on a finite local weighted graph
 // Laplacian; actual P31 conditional Wilson matrix not evaluated here.
 const mv=(A,v)=>A.map(r=>sum(r.map((x,i)=>mul(x,v[i])))),vdot=(a,b)=>sum(a.map((x,i)=>mul(x,b[i]))),vadd=(a,b)=>a.map((x,i)=>add(x,b[i])),vsub=(a,b)=>a.map((x,i)=>sub(x,b[i])),scale=(a,c)=>a.map(x=>mul(x,c));
 function solve(A,b){
  let n=b.length,M=A.map((r,i)=>[...r,b[i]]);
  for(let i=0;i<n;i++){let j=i;while(j<n&&M[j][i][0]===0n)j++;if(j===n)throw Error("singular");[M[i],M[j]]=[M[j],M[i]];let p=M[i][i];M[i]=M[i].map(x=>div(x,p));for(let k=0;k<n;k++)if(k!==i){let z=M[k][i];M[k]=M[k].map((x,h)=>sub(x,mul(z,M[i][h])))}}
  return M.map(r=>r[n])
 }
 for(let n=2;n<=9;n++)for(let trial=0;trial<8;trial++){
  let edges=Array.from({length:n},()=>1+rnd(3)),K=q(12),eps=q(1+rnd(4),3),A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?add(q(edges[i]+(i+1<n?edges[i+1]:0)),eps):Math.abs(i-j)===1?q(-edges[Math.max(i,j)]):q(0)));
  let b=Array.from({length:n},(_,i)=>q(i===0?-edges[0]:0)),vstar=solve(A,scale(b,q(-1))),step=div(q(1),add(K,eps)),R=A.map((r,i)=>r.map((x,j)=>sub(q(i===j?1:0),mul(step,x)))),ratio=div(K,add(K,eps)),v=Array(n).fill(q(0)),r=b;
  const Q=v=>add(vdot(v,mv(A,v)),mul(q(2),vdot(b,v)));
  for(let m=0;m<=n+3;m++){
   let error=vsub(v,vstar),excess=sub(Q(v),Q(vstar)),exact=vdot(error,mv(A,error)),bound=mul(div(pow(K,2),eps),pow(ratio,2*m));
   ck("YM",eq(excess,exact)&&le(q(0),excess)&&le(excess,bound),"Schur exact excess and geometric bound");
   ck("YM",v.slice(m).every(x=>eq(x,q(0))),"finite graph support");
   v=vsub(v,scale(r,step));r=mv(R,r);
  }
 }
 return {counts,fibres,nearCells};
}
console.log(JSON.stringify(campaign()));

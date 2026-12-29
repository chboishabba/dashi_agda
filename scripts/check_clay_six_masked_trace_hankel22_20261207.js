'use strict';
// JMD / DASHI exact rational controls; published zero inputs, no zero census,
// no PDE trajectories, continuous Wilson integration or proof-kernel acceptance.
function campaign(){
 const counts={NS:0,RH:0,BSD:0,Hodge:0,YM:0},ck=(lane,c,m)=>{if(!c)throw Error(lane+" "+m);counts[lane]++};
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let z=a%b;a=b;b=z}return a}
 function q(a,b=1){a=BigInt(a);b=BigInt(b);if(!b)throw Error("denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}
 const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],lt=(a,b)=>a[0]*b[1]<b[0]*a[1],le=(a,b)=>!lt(b,a),abs=a=>q(a[0]<0n?-a[0]:a[0],a[1]),pow=(a,n)=>q(a[0]**BigInt(n),a[1]**BigInt(n)),sum=a=>a.reduce(add,q(0)),prod=a=>a.reduce(mul,q(1));
 const T=10n**12n,r=q(1,T*T),e=q(120,T);
 // Published Odlyzko zeros1 table: printed 9 decimals, stated accuracy
 // 3e-9; use larger conservative 1e-8 radius. Selected indices below.
 const rows=[[1,"14134725142"],[2,"21022039639"],[3,"25010857580"],[4,"30424876126"],[5,"32935061588"],[6,"37586178159"],[7,"40918719012"],[8,"43327073281"],[14,"60831778525"],[23,"84735492981"],[39,"121370125002"],[64,"169911976479"],[101,"237769820481"],[162,"336841850428"],[253,"474658165465"],[363,"630473887438"]];
 // Table indices are provenance; actual selected ordinate values
 // are the numerical inputs. The source below uses 1-based numbering.
 const lo=rows.map(([,s])=>q(BigInt(s)-10n,10n**9n)),hi=rows.map(([,s])=>q(BigInt(s)+10n,10n**9n));
 for(let j=0;j<6;j++){let t=mul(q(1000),pow(q(3,2),j));lo.push(t);hi.push(mul(q(11,10),t));
  ck("RH",le(q(1000),t)&&lt(mul(q(11,10),t),q(T)),"coarse zero interval range");
  // HSW main derivative >4/7; error sum <=.008 t +20.
  ck("RH",lt(add(mul(q(8,1000),t),q(20)),mul(q(2,35),t)),"coarse count strict slack");
 }
 const A=hi.map(t=>div(q(1),pow(t,2))),B=lo.map(t=>div(q(1),pow(t,2)));
 for(let i=0;i<A.length;i++){ck("RH",lt(r,A[i])&&lt(A[i],B[i]),"positive low atom interval");for(let j=i+1;j<A.length;j++)ck("RH",lt(B[j],A[i]),"distinct low intervals")}
 function ratio(n){
  let terms=[];
  for(let i=0;i<n;i++){
   let factors=[];
   for(let j=0;j<n;j++)if(j!==i){
    let gap=i<j?sub(A[i],B[j]):sub(A[j],B[i]);
    ck("RH",lt(q(0),gap),"Lagrange gap");
    factors.push(div(add(B[j],r),gap));
   }
   terms.push(div(pow(prod(factors),2),A[i]));
  }
  return mul(e,sum(terms));
 }
 const r21=ratio(21),r22=ratio(22);
 ck("RH",lt(r21,q(29,100)),"21D ratio <.29");
 ck("RH",lt(r22,q(24,25)),"22D ratio <.96");
 const decimalUpper=(a,d=9)=>{let z=10n**BigInt(d),n=(a[0]*z+a[1]-1n)/a[1];return String(n/z)+"."+String(n%z).padStart(d,"0")};
 // Exact weighted interpolation control, including negative real
 // tail nodes. Complex bound follows from ordinary triangle/Cauchy.
 let seed=221369,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 for(let t=0;t<200;t++){
  let nodes=[q(1,2),q(1,3),q(1,5),q(1,7)],z=q(rnd(21)-10,1000),v=nodes.map(()=>q(rnd(15)-7)),j=1+rnd(5);
  let ls=nodes.map((a,i)=>prod(nodes.filter((_,h)=>h!==i).map(b=>div(sub(z,b),sub(a,b)))));
  let f=sum(ls.map((x,i)=>mul(x,v[i]))),C=sum(ls.map((x,i)=>div(pow(x,2),pow(nodes[i],j)))),N=sum(v.map((x,i)=>mul(pow(nodes[i],j),pow(x,2))));
  ck("RH",le(pow(f,2),mul(C,N)),"weighted interpolation Cauchy");
 }
 // Actual integer output geometry in both physical masks; exact
 // signed cell norm algebra separately, not actual time trajectories.
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),sq=a=>dot(a,a),vec=()=>Array.from({length:3},()=>rnd(65)-32);
 let near=0,separated=0;
 for(let t=0;t<16000;t++){
  let k=vec(),p=vec(),b=k.map((x,i)=>x-p[i]);if(!sq(k)||!sq(p)||!sq(b))continue;
  let H=2**Math.floor(Math.log2(Math.sqrt(sq(k)))),d=dot(p,b);
  if(d*d<=H){near++;ck("NS",sq(p.map((x,i)=>2*x-k[i]))===sq(k)-4*d&&Math.max(sq(p),sq(b))<=9*H*H,"narrow physical support")}
  if(Math.min(sq(p),sq(b))<=H){separated++;ck("NS",Math.max(sq(p),sq(b))<=9*H*H,"separated physical support")}
  if(d*d<=H||Math.min(sq(p),sq(b))<=H)ck("NS",4*Math.max(sq(p),sq(b))>=H*H,"comparable annulus");
 }
 for(let t=0;t<2000;t++){let a=q(rnd(31)-15),b=q(rnd(31)-15),eps=q(1+rnd(15),7);
  ck("NS",le(pow(add(a,b),2),add(mul(add(q(1),eps),pow(a,2)),mul(add(q(1),div(q(1),eps)),pow(b,2)))),"coherent cross bound");
 }
 // Imaginary-axis scalar receiver: p includes retained Taylor terms.
 for(let t=1;t<=12;t++)for(let m=-8;m<=8;m++)for(let p=-4;p<=4;p++)for(let err=-2;err<=2;err++){
  let tt=q(t*t),M=q(m,7),P=q(p,5),E=q(err,9),F=add(sub(P,div(mul(M,tt),q(2))),E);
  ck("BSD",le(abs(sub(M,div(mul(q(2),P),tt))),div(mul(q(2),add(abs(F),abs(E))),tt)),"imaginary-axis moment error");
 }
 // Original middle exterior dimension: all 20 alternating basis
 // coefficients, arbitrary symmetric bilinear form on F^6 specialized
 // to integer coefficients. Contract every pair and retain the third.
 for(let t=0;t<300;t++){
  let G=Array.from({length:6},()=>Array(6).fill(0n));for(let i=0;i<6;i++)for(let j=i;j<6;j++)G[i][j]=G[j][i]=BigInt(rnd(21)-10);
  let C=new Map();for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<6;k++)C.set(`${i},${j},${k}`,BigInt(rnd(21)-10));
  function alt(i,j,k){if(i===j||j===k||i===k)return 0n;let a=[i,j,k],sign=(Number(i>j)+Number(i>k)+Number(j>k))%2?-1n:1n;return sign*C.get(a.sort((x,y)=>x-y).join(","))}
  for(let k=0;k<6;k++){let s=0n,u=0n,v=0n;for(let i=0;i<6;i++)for(let j=0;j<6;j++){s+=G[i][j]*alt(i,j,k);u+=G[i][j]*alt(i,k,j);v+=G[i][j]*alt(k,i,j)}ck("Hodge",s===0n&&u===0n&&v===0n,"symmetric contractions kill middle alternating tensor")}
 }
 // Exact SU2/S3 pointwise Bochner comparator for coordinate trace
 // x, S=beta(1-x) on the unscaled round metric. Not Gibbs integration.
 for(let i=-20;i<=20;i++)for(let beta=1;beta<=40;beta++){
  let x=q(i,20),B=q(beta),g=sub(q(1),pow(x,2)),bg=mul(B,mul(x,g));
  let lhs=sub(sub(mul(q(4),pow(x,2)),q(1)),bg);
  let rhs=add(add(mul(q(3),pow(x,2)),mul(q(2),g)),add(bg,mul(sub(q(-3),mul(q(2),mul(B,x))),g)));
  ck("YM",eq(lhs,rhs),"weighted Bochner coordinate comparator")
 }
 return {counts,near,separated,ratio21Upper:decimalUpper(r21),ratio22Upper:decimalUpper(r22)};
}
console.log(JSON.stringify(campaign()));

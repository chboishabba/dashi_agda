'use strict';
// JMD / DASHI exact rational controls; published zero inputs, no zero census,
// no PDE trajectories, continuous Wilson integration or proof-kernel acceptance.
function campaign(){
 const counts={NS:0,RH:0,BSD:0,Hodge:0,YM:0},ck=(lane,c,m)=>{if(!c)throw Error(lane+" "+m);counts[lane]++};
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let z=a%b;a=b;b=z}return a}
 function q(a,b=1){a=BigInt(a);b=BigInt(b);if(!b)throw Error("denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}
 const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],lt=(a,b)=>a[0]*b[1]<b[0]*a[1],le=(a,b)=>!lt(b,a),abs=a=>q(a[0]<0n?-a[0]:a[0],a[1]),pow=(a,n)=>q(a[0]**BigInt(n),a[1]**BigInt(n)),sum=a=>a.reduce(add,q(0)),prod=a=>a.reduce(mul,q(1));
 const T=3n*10n**12n,r=q(1,T*T),e=q(5,T);
 // Published Odlyzko zeros1 table: printed 9 decimals, stated accuracy
 // 3e-9; use larger conservative 1e-8 radius. Selected indices below.
 const rows=[[1,"14134725142"],[2,"21022039639"],[3,"25010857580"],[4,"30424876126"],[5,"32935061588"],[6,"37586178159"],[7,"40918719012"],[8,"43327073281"],[14,"60831778525"],[23,"84735492981"],[39,"121370125002"],[64,"169911976479"],[101,"237769820481"],[162,"336841850428"],[253,"474658165465"],[363,"630473887438"]];
 // Table indices are provenance; actual selected ordinate values
 // are the numerical inputs. The source below uses 1-based numbering.
 const lo=rows.map(([,s])=>q(BigInt(s)-10n,10n**9n)),hi=rows.map(([,s])=>q(BigInt(s)+10n,10n**9n));
 const starts=[650,845,1098,1428,1856,2413,3137,4079,5302,6893,8961,11649,15144,19687,25593,33271,43252];
 ck("RH",lt(q(T),pow(q(27,10),29)),"log T <29");
 ck("RH",lt(q(100000),pow(q(27,10),12)),"log upper 12");
 ck("RH",lt(q(12),pow(q(27,10),3)),"loglog upper 3");
 ck("RH",lt(pow(q(3),4),q(650,7)),"log lower 4");
 ck("RH",lt(mul(q(2),add(add(mul(q(1038,10000),q(12)),mul(q(2573,10000),q(3))),q(93675,10000))),q(160,7)),"HSW two-end count slack");
 ck("RH",lt(q(79),q(T,6)),"tail rounding");
 for(const t of starts){lo.push(q(t));hi.push(q(t+40));ck("RH",t>=650&&t+40<=100000,"interval range")}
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
 const r33=ratio(33);ck('RH',lt(r33,q(19,20)),'33D ratio <.95');
 const decimalUpper=(a,d=9)=>{let z=10n**BigInt(d),n=(a[0]*z+a[1]-1n)/a[1];return String(n/z)+"."+String(n%z).padStart(d,"0")};
 
 let staple=0,positive=0,fold=0;
 for(let s=-8n;s<=8n;s++)for(let a=-8n;a<=8n;a++)for(let b=-8n;b<=8n;b++){
  if(2n*((s+a)**2n+b*b)<s*s-2n*(a*a+b*b))throw Error("staple vector comparison");staple++}
 for(let a=0n;a<=8n;a++)for(let b=0n;b<=8n;b++)for(let c=0n;c<=8n;c++)for(let d=0n;d<=8n;d++){
  if((a+b+c+d)**2n<a*a+b*b+c*c+d*d)throw Error("same-sign incidence");positive++}
 for(let a=0n;a<=16n;a++)for(let b=0n;b<=16n;b++){if((a+b)**2n!==a*a+2n*a*b+b*b)throw Error("fold envelope");fold++}
 return {counts,ratio33Upper:decimalUpper(r33),staple,positive,fold};}
 console.log(JSON.stringify(campaign()));

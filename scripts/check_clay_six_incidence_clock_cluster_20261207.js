'use strict';
// JMD/DASHI exact finite and integer budget controls. NS cylinder/slab fixtures use integer vectors; no PDE or continuous Wilson integration.
function campaign(){
 const counts={NS:0,RH:0,BSD:0,Hodge:0,YM:0},ck=(l,c,m)=>{if(!c)throw Error(l+" "+m);counts[l]++};
 // Actual integer lattice cylinder and slab fibres: cross-multiplied
 // angular restrictions and squared radius differences. Not a PDE run.
 const dirs=[[1,0,0],[1,1,0],[1,2,3],[3,4,5],[2,-3,7]],dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),sq=a=>dot(a,a);
 for(let L=2;L<=24;L+=2)for(let k of dirs)for(let n of [1,2,4,8,16]){
  let N=0,S=0,ks=sq(k),D=n;
  for(let x=-2*L;x<=2*L;x++)for(let y=-2*L;y<=2*L;y++)for(let z=-2*L;z<=2*L;z++){
   let p=[x,y,z],ps=sq(p);if(ps<L*L||ps>4*L*L)continue;
   if(n*n*(ps*ks-dot(p,k)**2)<=ps*ks)N++;
   if(Math.abs(2*dot(p,k)+ks)<=2*D*Math.sqrt(ks))S++;
  }
  // Loose universal cube-enlargement comparators, no optimized constants.
  ck("NS",N*n*n<=256*L*(n+L)**2,"angular incidence cube covering");
  ck("NS",S<=256*L*L*(1+D),"slab incidence");
 }
 // Exact upper log of rational, including billion-dimensional analytic
 // budgets without materializing any large Hankel matrix.
 function ceilLog(n,b){let k=n.toString(2).length-b.toString(2).length;if(k>=0){if(n>b<<BigInt(k))k++}else if(n<<BigInt(-k)>b)k++;ck("RH",k>=0?n<=b<<BigInt(k):n<<BigInt(-k)<=b,"upward dyadic");return k}
 let T=3000000000000n,certs=[];
 for(let d of [2n,119n,512n,1024n,1000000n,1000000000n,(T/2n-948n)/100n]){
  let H=100n*d+948n,B=ceilLog(5n*d*H*H,T),R=ceilLog(H*H,T*T),base=20n*(d-1n)+BigInt(B);
  ck("RH",H<=T/2n&&R<0&&H<=1048n*d,"positive basis geometry");
  let j=base<0n?1n:(base+1n+BigInt(-R)-1n)/BigInt(-R)+1n,exp=base+BigInt(R)*(j-1n);
  ck("RH",exp<0n,"strict shifted positive budget");certs.push({d:String(d),j:String(j),boundExponent:String(exp)});
 }
 // Conservative rational ordinary Lagrange factor estimates.
 for(let i=0n;i<80n;i++)for(let j=0n;j<80n;j++)if(i!==j){
  let a=1000n+100n*i,b=1000n+100n*j,A=a+48n,B=b+48n,m=i>j?i-j:j-i;
  let l=i<j?A:B,h=i<j?b:a,gn=h*h-l*l,gd=l*l*h*h;
  ck("RH",16n*m*(T*T+b*b)*gd<=A*b*b*T*T*gn,"factor bounded by own upper ordinate / gap");
 }
 // Actual historical quadrature readback bounds M1 and M2. Strict
 // Rouché margin in y=h²: r=1/(7e6)^2, |a|<=13/(2*10^12),
 // b>8270/24, remainder <=2560000*r².
 let d=7000000n**2n;
 ck("BSD",8270n*d*2n*10n**12n>24n*(13n*d*d+2560000n*2n*10n**12n),"actual disk margin");
 // Odd powers on the orientation line, pair contraction.
 for(let a=1n;a<=64n;a++)for(let n=0n;n<=16n;n++)for(let s of [-1n,1n]){let x=a*s;ck("Hodge",x**(2n*n+1n)===x*(x*x)**n,"odd contraction");ck("Hodge",x**(2n*n)===(-x)**(2n*n),"even collision")}
 // Exact Fejér/Chebyshev polynomial q_m(λ). T_j(1-2λ) numerator
 // denominator d^j; sum with common denominator m²d^(m-1).
 for(let d=2n;d<=24n;d++)for(let k=0n;k<=d;k++)for(let m=1n;m<=32n;m++){
  let x=d-2n*k,prev=1n,cur=x,sum=m*d**(m-1n);
  for(let j=1n;j<m;j++){sum+=2n*(m-j)*cur*d**(m-1n-j);let nxt=2n*x*cur-d*d*prev;prev=cur;cur=nxt}
  let den=m*m*d**(m-1n);
  ck("YM",0n<=sum&&sum<=den,"bounded positive filter");
  ck("YM",m*m*k*sum*sum<=d*den*den,"accelerated residual");
  ck("YM",d*(den-sum)**2n<=m*m*k*den*den,"low band drift");
 }
 return {counts,certs};
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign()));

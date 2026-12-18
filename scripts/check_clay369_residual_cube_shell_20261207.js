'use strict';
// Johl Brown / DASHI. Finite integer controls only; not PDE, native kernel,
// actual arithmetic zero, Chow, Wilson continuum or universal complexity proof.
function campaign(){
 const counts={NS:0,RH:0,BSD:0,Hodge:0,PNP:0,YM:0};
 const ck=(lane,cond,msg)=>{if(!cond)throw Error(lane+" "+msg);counts[lane]++};
 const plus=(a,b)=>a.map((x,i)=>x+b[i]),minus=(a,b)=>a.map((x,i)=>x-b[i]);
 const prod=(a,b)=>[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]];
 const eq=(a,b)=>a.every((x,i)=>x===b[i]);
 const matrices=[[0,0,0,0],[1,0,0,1],[0,1,0,0],[0,0,1,0],[1,2,-3,4],[-2,1,3,0],[-1,1,1,-1]];
 const bracket=(a,b)=>minus(prod(a,b),prod(b,a));
 for(const a of matrices)for(const b of matrices)for(const c of matrices){
   let x=plus(plus(prod(c,bracket(b,a)),prod(bracket(c,a),b)),prod(a,bracket(c,b)));
   let y=plus(plus(prod(bracket(c,b),a),prod(b,bracket(c,a))),prod(bracket(b,a),c));
   ck("NS",eq(x,y)&&eq(x,minus(prod(prod(c,b),a),prod(prod(a,b),c))),"cube transported residual");
 }
 // Exact integer triangle radii and Heron squared area. No sampled PDE.
 for(let l=1;l<=16;l++)for(let p=l;p<=24;p++)for(let h=p;h<=32;h++){
  if(l+p<h)continue;
  const r=[BigInt(l),BigInt(p),BigInt(h)], [L,P,H]=r;
  const Q2=(L+P+H)*(-L+P+H)*(L-P+H)*(L+P-H), den=4n*L*P*H;
  for(let bits=0;bits<8;bits++){
    const s=r.map((_,i)=>bits&(1<<i)?1n:-1n), lam=r.map((x,i)=>x*s[i]);
    const [x,y,z]=lam, tr=[z-y,x-z,y-x];
    const crit=r.reduce((sum,v,i)=>sum+v*tr[i],0n);
    ck("NS",tr.reduce((a,b)=>a+b,0n)===0n&&lam.reduce((a,v,i)=>a+v*tr[i],0n)===0n,"signed transfer conservation");
    if(bits===0||bits===7)ck("NS",crit===0n,"homochiral");
    else {
      let m=s.findIndex((v,i)=>s.filter(w=>w===v).length===1), j=(m+1)%3,k=(m+2)%3;
      const abs=x=>x<0n?-x:x;
      ck("NS",abs(crit)===abs(2n*r[m]*(r[j]-r[k])),"minority transfer");
      const C2=crit*crit*Q2*(x+y+z)**2n;
      ck("NS",C2<=(2n*L*H*den)**2n,"full helical coefficient");
      if(m===0)ck("NS",C2<=(2n*L*L*den)**2n,"low minority gain");
    }
    const cut=[2n,-1n,3n], anchor=5n;
    ck("NS",lam.reduce((a,v,i)=>a+cut[i]*v*tr[i],0n)===lam.reduce((a,v,i)=>a+(cut[i]-anchor)*v*tr[i],0n),"localized helicity face");
  }
 }
 // Actual integer triad support in one axis implies the sup-norm triangle
 // bounds in any dimension; use 3D samples across all cube coordinates.
 const vs=[];for(let x=-5;x<=5;x++)for(let y=-5;y<=5;y++)for(let z=-5;z<=5;z++)if(x||y||z)vs.push([x,y,z]);
 const shell=a=>{let m=Math.max(...a.map(Math.abs));return m?Math.floor(Math.log2(m)):-1};
 for(let i=0;i<vs.length;i+=11)for(let j=0;j<vs.length;j+=13){
    const a=vs[i],b=vs[j],c=plus(a,b),u=shell(a),v=shell(b),w=shell(c);
    if(w<0)continue;
    const sorted=[u,v,w].sort((x,y)=>x-y);
    ck("NS",sorted[1]>=sorted[2]-1,"two high radii comparable");
    if(Math.abs(u-v)>=3)ck("NS",Math.abs(w-Math.max(u,v))<=1,"separated input support");
    for(let R=0;R<=3;R++){let wk=Number(w<=R),wp=Number(u<=R),wq=Number(v<=R);ck("NS",wk-wp*wq===wk*(1-wp*wq)-(1-wk)*wp*wq,"incoming minus escaped face")}
 }
 for(let e=0;e<=8;e++)for(let f=0;f<=8;f++)for(let d=0;d<=8;d++)for(let g=0;g<=8;g++)ck("NS",Math.min(e*g,f*d)<=Math.min(e,f)*(d+g),"minority shell budget");
 // Rational reflection of paired kernel, after clearing nonzero denominators.
 for(let s=-8;s<=8;s++)for(let w=-8;w<=8;w++)for(let r=-8;r<=8;r++){
   if(s===r||w===r)continue;
   let a=s-r,b=w-r,aa=(1-s)-(1-r),bb=(1-w)-(1-r);
   ck("RH",(bb-aa)*a*b===-(b-a)*aa*bb,"paired reflection");
 }
 for(let T=1;T<=12;T++)for(let y=-T-1;y<=T+1;y++){
   ck("RH",(Math.abs(y)<=T)===(Math.abs(-y)<=T),"symmetric cutoff");
   ck("RH",Number(-T<y&&y<=T)-Number(-T<-y&&-y<=T)===Number(y===T)-Number(y===-T),"half-open boundary debt");
 }
 // Point-lobe martingale variance with exact positive numerator.
 for(let l=0;l<=6;l++)for(let r=l+4;r<=16;r++)for(let x1=l+1;x1<r-1;x1++)for(let x2=x1+1;x2<r;x2++){
   for(let x=x1;x<=x2;x++){
     let d=r-l,wn=x-l,wl=r-x;
     let numerator=wl*l*l+wn*r*r-d*x*x;
     ck("BSD",numerator===d*(x-l)*(r-x)&&numerator>=d*(x1-l)*(r-x2),"barycentric variance lower");
   }
 }
 const T=[[3,-1,5],[-1,5,-4],[5,-4,13]],J=[[49,-7,-21],[-7,14,7],[-21,7,14]];
 for(let i=0;i<3;i++)for(let j=0;j<3;j++)ck("Hodge",T[i].reduce((a,x,k)=>a+x*J[k][j],0)===(i===j?49:0),"trace inverse");
 for(let x=-4;x<=4;x++)for(let y=-4;y<=4;y++)for(let z=-4;z<=4;z++){
   let a=[x,y,z],v=T.map(r=>r.reduce((s,k,i)=>s+k*a[i],0));
   ck("Hodge",J.every((r,i)=>r.reduce((s,k,j)=>s+k*v[j],0)===49*a[i]),"three probe reconstruction")
 }
 const receipt={t:1652060094,dispatch:1328220,scanCells:1651110941,scanSegments:379067};
 ck("PNP",receipt.t===receipt.dispatch+receipt.scanCells-receipt.scanSegments,"resident logical clock");
 // Physical identity-scan context: unchanged interval, off-interval edit.
 for(let word=0;word<256;word++)for(let a=0;a<8;a++)for(let b=a+1;b<=8;b++)for(let e=0;e<8;e++){
   if(e>=a&&e<b)continue;
   let mask=((1<<(b-a))-1)<<a;
   ck("PNP",(word&mask)===((word^(1<<e))&mask),"off-read interval edit");
 }
 // Correlated subset refresh, integer weights (normalization cancels).
 // Includes zero-probability axes and nontrivial dependence.
 for(let seed=0;seed<257;seed++){
   let w=Array.from({length:8},(_,i)=>((seed+3)*(i+1)*(i+7)+i*i)%13);
   let mass=w.reduce((a,b)=>a+b,0);if(!mass)continue;
   let hit=A=>w.reduce((s,v,B)=>s+((A&B)?v:0),0);
   let min=Math.min(hit(1),hit(2),hit(4));
   for(let A=1;A<8;A++)ck("YM",hit(A)>=min,"correlated schedule conditional gap");
   ck("YM",Math.min(...Array.from({length:7},(_,i)=>hit(i+1)))===min,"singleton equality");
 }
 return counts;
}
console.log(JSON.stringify(campaign()));

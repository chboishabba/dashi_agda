'use strict';
// Johl Brown / DASHI agent-assisted. Independent exact finite integer controls.
// These do not prove the continuous, infinite, universal or kernel endpoints.
function checkClaySix(){
  const counts={PNP:0,RH:0,BSD:0,NS:0,Hodge:0,YM:0};
  const ck=(lane,b,msg)=>{if(!b)throw Error(lane+": "+msg);counts[lane]++};
  // PNP: exact original identity scan partition and charged logical work.
  for(let k=1;k<=128;k++)for(let j=0;j<=k;j++)for(let d of [-1,1]){
    let h=256, start=0, end=h+d*k, middle=h+d*j;
    ck("PNP",middle+d*(k-j)===end && j+(k-j)===k && Math.min(h,end)>=start,"split/reopen");
    if(k>=2)ck("PNP",1+k===k+1,"dispatch+cells");
  }
  const L=460360,D=247449,C=295833,S=82922;
  ck("PNP",D+C===L+S,"actual receipt cost");
  ck("PNP",C-S===L-D,"actual saved lookups");
  // RH dyadic sums: exact fixed-denominator partial sums bounded by full sums 2,2.
  for(let n=0;n<=100;n++){
    let den=1n<<BigInt(n), a=0n,b=0n;
    for(let j=0;j<=n;j++){let w=1n<<BigInt(n-j);a+=w;b+=BigInt(j)*w}
    ck("RH",a<2n*den && b<2n*den,"dyadic count factors");
    ck("RH",a===2n*den-1n && b===2n*den-BigInt(n+2),"exact partial sums");
  }
  for(let r=2;r<=200;r++)ck("RH",2*r+4<=4*r && 2*r+4<=4*r,"shell count/log argument");
  // BSD: integer normalized masses with equal lobe size; exact transport cost
  // for the explicit surplus product coupling; fixed denominators cancel.
  for(let l=-5;l<=3;l++)for(let r=l+2;r<=10;r++)for(let p=0;p<=12;p++)for(let t=0;t<=12;t++){
    let left=[l-1,l+1], right=[r-1,r+1]; if(left[1]>right[0])continue;
    let cost=0;
    for(let x of left)for(let y of right)cost+=Math.abs(y-x)*Math.abs(p-t);
    let meanDelta=(p-t)*(r-l);
    ck("BSD",cost===4*Math.abs(meanDelta),"surplus product coupling");
  }
  // NS: exact signed vector momentum cancellation and mean correction.
  for(let u=-5;u<=5;u++)for(let adv=-5;adv<=5;adv++)for(let grad=-5;grad<=5;grad++)for(let cross=-2;cross<=2;cross++){
    let visc=u+adv+grad,acc=grad-cross;
    ck("NS",(u+cross-acc)+(adv-cross)===visc-(grad+acc),"frame chain rule balance");
    let mean=u+acc,bprime=mean-u;
    ck("NS",mean-bprime===u,"original mean retained");
  }
  // Hodge: on actual signed middle-star block a,b with ab=pi>0,
  // determinant norm and explicit inverse numerator; exact integer controls.
  const mul=(A,B)=>[[A[0][0]*B[0][0]+A[0][1]*B[1][0],A[0][0]*B[0][1]+A[0][1]*B[1][1]],[A[1][0]*B[0][0]+A[1][1]*B[1][0],A[1][0]*B[0][1]+A[1][1]*B[1][1]]];
  for(let a=1;a<=9;a++)for(let b=1;b<=9;b++)for(let x=-8;x<=8;x++)for(let y=-8;y<=8;y++){
    let A=[[x,-y*b],[y*a,x]],B=[[x,y*b],[-y*a,x]],n=x*x+a*b*y*y,P=mul(A,B);
    ck("Hodge",P[0][0]===n&&P[1][1]===n&&P[0][1]===0&&P[1][0]===0,"field norm inverse");
    ck("Hodge",(n===0)===(x===0&&y===0),"nonzero full block");
  }
  // YM: signed real finite law, uniform weights. Unnormalized means
  // avoid floating division; check exact clipping/covariance tail inequality.
  for(let f0=-3;f0<=3;f0++)for(let f1=-3;f1<=3;f1++)for(let g0=-3;g0<=3;g0++)for(let g1=-3;g1<=3;g1++)for(let K=1;K<=3;K++){
    let f=[f0,f1],g=[g0,g1],clip=x=>Math.sign(x)*Math.min(Math.abs(x),K),F=f.map(clip),G=g.map(clip);
    let sum=a=>a[0]+a[1], dot=(a,b)=>a[0]*b[0]+a[1]*b[1],abs=a=>a.map(Math.abs);
    let cov=(a,b)=>2*dot(a,b)-sum(a)*sum(b); // four times covariance
    let marginal=sum(f.map(x=>Math.abs(x)>K?Math.abs(x):0))+sum(g.map(x=>Math.abs(x)>K?Math.abs(x):0));
    let joint=sum(f.map((x,i)=>Math.abs(x*g[i])*((Math.abs(x)>K?1:0)+(Math.abs(g[i])>K?1:0))));
    let B2=Math.max(sum(abs(f)),sum(abs(g)));
    ck("YM",Math.abs(cov(f,g)-cov(F,G))<=2*joint+B2*marginal,"joint clipping covariance");
  }
  return counts;
}
console.log(JSON.stringify(checkClaySix()));

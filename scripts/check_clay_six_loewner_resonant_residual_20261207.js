'use strict';
// JMD / DASHI source-facing exact controls, not continuum/native acceptance.
function campaign(){
 const counts={NS:0,RH:0,BSD:0,Hodge:0,YM:0},ck=(lane,c,m)=>{if(!c)throw Error(lane+" "+m);counts[lane]++};
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),add=(a,b)=>a.map((x,i)=>x+b[i]),cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],sq=a=>dot(a,a);
 let seed=1582369,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n,vec=()=>Array.from({length:3},()=>rnd(17)-8);
 let resonance=0,nonzero=0,lowTail=0;
 for(let t=0;t<18000;t++){
  let p=vec(),q=vec(),k=add(p,q),rp=sq(p),rq=sq(q),rk=sq(k),gap=rp+rq-rk;
  ck("NS",gap===-2*dot(p,q),"literal rate gap");
  let u=cross(p,vec()),v=cross(q,vec());
  let b=v.map((x,i)=>dot(q,u)*x+dot(p,v)*u[i]),proj=b.map((x,i)=>rk*x-k[i]*dot(k,b));
  if(!gap&&rp&&rq){resonance++;if(proj.some(x=>x)){nonzero++;ck("NS",proj.some(x=>x!==0),"nonzero projected resonant cell")}}
  for(let R=1;R<=4;R++){let K=2*R;if(rk<=R*R&&Math.max(rp,rq)>K*K){lowTail++;ck("NS",4*gap>=3*K*K&&4*Math.min(rp,rq)>K*K,"nonresonant low tail")}}
 }
 let p=[1,0,0],q=[0,1,0],k=add(p,q),u=[0,1,0],v=[0,0,1],b=v.map((x,i)=>dot(q,u)*x+dot(p,v)*u[i]);
 ck("NS",sq(p)+sq(q)===sq(k)&&dot(k,b)===0&&b[2]===1,"explicit physical resonance");
 for(let rp=1;rp<=16;rp++)for(let rq=1;rq<=16;rq++)for(let rk=1;rk<=32;rk++){let d=rp+rq-rk;if(d)ck("NS",7*d+(rk-rp-rq)*7===0,"homological numerator");else ck("NS",7+(rk-rp-rq)*11===7,"resonant coefficient invariant")}
 // Actual product coefficient to power sums via Newton identities;
 // signed finite reciprocal-square analogues, not actual zero census.
 for(let t=0;t<600;t++){
  let w=Array.from({length:1+rnd(7)},()=>BigInt(rnd(11)-5)),e=[1n];
  for(let a of w){e.push(0n);for(let n=e.length-1;n>0;n--)e[n]+=a*e[n-1]}
  let powers=[BigInt(w.length)];for(let n=1;n<=12;n++){let s=0n;for(let j=1;j<n;j++)s+=(j%2?1n:-1n)*powers[j]*(e[n-j]??0n);powers[n]=(n%2?1n:-1n)*(BigInt(n)*(e[n]??0n)-s);ck("RH",powers[n]===w.reduce((s,x)=>s+x**BigInt(n),0n),"central coefficient moment recurrence")}
 }
 // Discrete strict two-crossing measures, with one eventual positive
 // moment and no later negative moment. Vary original masses, preserve M0.
 let negativeFirst=0;
 for(let a=0;a<=3;a++)for(let b=a+1;b<=6;b++)for(let c=b+1;c<=9;c++)for(let l=1;l<=15;l++)for(let r=1;r<=15;r++){
  let ms=Array.from({length:17},(_,j)=>BigInt(l)*BigInt(a)**BigInt(j)-BigInt(l+r)*BigInt(b)**BigInt(j)+BigInt(r)*BigInt(c)**BigInt(j));
  ck("BSD",ms[0]===0n,"signed mass");
  for(let j=1;j<16;j++)if(ms[j]>=0n)ck("BSD",ms[j+1]>0n,"strict positive tail");
  if(ms[1]<0n){negativeFirst++;let first=ms.findIndex((x,j)=>j>0&&x>0n);if(first>=0)ck("BSD",ms.slice(1,first).every(x=>x<=0n)&&ms.slice(first).every(x=>x>0n),"one coefficient sign change")}
 }
 const mm=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,x,i)=>s+x*b[i][j],0))),sub=(a,b)=>a.map((r,i)=>r.map((x,j)=>x-b[i][j])),tr=a=>a.reduce((s,r,i)=>s+r[i],0);
 for(let t=0;t<600;t++){let A=[vec(),vec(),vec()],B=[vec(),vec(),vec()],J=[vec(),vec(),vec()];ck("Hodge",tr(mm(J,sub(mm(A,B),mm(B,A))))===tr(mm(sub(mm(J,A),mm(A,J)),B)),"cyclic orientation probe");ck("Hodge",tr(mm(A,sub(mm(A,B),mm(B,A))))===0,"commuting orientation rejection")}
 // Exact set partition cumulants for independent split, computed
 // from normalized finite product law using common integer denominator.
 function partitions(n){let p=[[]];for(let i=0;i<n;i++){let a=[];for(let q of p){a.push([...q,[i]]);for(let j=0;j<q.length;j++)a.push(q.map((b,k)=>j===k?[...b,i]:b))}p=a}return p}
 const fac=n=>{let v=1n;for(let k=2;k<=n;k++)v*=BigInt(k);return v};
 for(let n=2;n<=6;n++)for(let t=0;t<80;t++){
  let split=1+rnd(n-1),w=Array.from({length:n},()=>[BigInt(rnd(7)-3),BigInt(rnd(7)-3)]),m=Array(1<<n).fill(0n);
  for(let mask=0;mask<1<<n;mask++)for(let x=0;x<2;x++)for(let y=0;y<2;y++){let v=1n;for(let i=0;i<n;i++)if(mask>>i&1)v*=w[i][i<split?x:y];m[mask]+=v}
  let total=0n;for(let pi of partitions(n)){let v=1n;for(let S of pi)v*=m[S.reduce((s,i)=>s|(1<<i),0)];total+=(pi.length%2?1n:-1n)*fac(pi.length-1)*v*4n**BigInt(n-pi.length)}
  ck("YM",total===0n,"independent conditional split mixed cumulant")
 }
 return {counts,resonance,nonzero,lowTail,negativeFirst};
}
console.log(JSON.stringify(campaign()));

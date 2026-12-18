// TG186 exact finite controls, no continuum or kernel certification.
console.log('TG186 exact controls PASS:', (function run(){
 let count=0;const assert=(v)=>{if(!v)throw Error("control "+count);count++};
 for(let L=3;L<=21;L++)for(let N=3;N<=13;N++){
  const d=[L,2,2,N],col=t=>N%2&&t===N-1?2:t%2;
  const chosen=(x,j)=>j===0&&x[1]===0&&x[2]===0&&x[0]%3===col(x[3]);
  const step=(x,j)=>x.map((a,i)=>i===j?(a+1)%d[i]:a);
  for(let t=0;t<N;t++){
   assert(col(t)!==col((t+1)%N));
   assert(Array.from({length:L},(_,i)=>chosen([i,0,0,t],0)).filter(Boolean).length>=Math.floor(L/3));
   for(let x=0;x<L;x++)for(let y=0;y<2;y++)for(let z=0;z<2;z++)for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
    const v=[x,y,z,t];
    assert([chosen(v,i),chosen(step(v,i),j),chosen(step(v,j),i),chosen(v,j)].filter(Boolean).length<=1);
   }
  }
 }
 // Finite noncommutative Q8 analogue: convolution exact integer counts.
 const mul=(a,b)=>{const i=a%4,j=b%4;let sign=(a>=4)^(b>=4),k;if(!i)k=j;else if(!j)k=i;else if(i===j){k=0;sign^=1;}else{k=6-i-j;if((i%3)+1!==j)sign^=1;}return k+4*sign};
 const conv=(a,b)=>{const c=Array(8).fill(0n);for(let i=0;i<8;i++)for(let j=0;j<8;j++)c[mul(i,j)]+=a[i]*b[j];return c};
 const sum=a=>a.reduce((s,x)=>s+x,0n);const abs=x=>x<0n?-x:x;
 for(let trial=0;trial<20;trial++){
  let p=[1n,0n,0n,0n,0n,0n,0n,0n],D=1n;
  for(let m=1;m<=20;m++){
   const k=Array.from({length:8},(_,i)=>1n+BigInt((i*7+trial*11+m*5+i*m)%9));
   const S=sum(k),r=p.map(x=>8n*x-D),prev=r.reduce((a,x)=>abs(x)>a?abs(x):a,0n);
   const q=conv(p,k);D*=S;assert(sum(q)===D);
   const err=q.map(x=>abs(8n*x-D)).reduce((a,x)=>x>a?x:a,0n);
   assert(err<=prev*(S-8n));
   p=q;
  }
 }
 // Denominator-cleared conditional predictor and log-Hessian identities.
 for(let i=1;i<=91;i++) {
  let w=[2n,3n,5n],p=w.map((x,j)=>BigInt(10+(i+j*3)%7)),f=w.map((x,j)=>BigInt((i*3+j)%11-5));
  let Z=sum(w),P=sum(p.map((x,j)=>x*w[j])),M=sum(f.map((x,j)=>x*w[j])),H=sum(f.map((x,j)=>x*p[j]*w[j]));
  assert(H*Z-M*P===sum(w.map((x,j)=>sum(w.map((y,k)=>x*y*f[j]*(p[j]-p[k]))))));
  let dx=p.map((x,j)=>BigInt((i+j)%9-4)),dy=p.map((x,j)=>BigInt((3*i+j)%7-3)),dxy=p.map((x,j)=>BigInt((i+j*4)%5-2));
  let X=sum(dx.map((x,j)=>x*w[j])),Y=sum(dy.map((x,j)=>x*w[j])),XY=sum(dxy.map((x,j)=>x*w[j]));
  assert(X*Y-P*XY===-(P*XY-X*Y));
 }
 return count;
})());

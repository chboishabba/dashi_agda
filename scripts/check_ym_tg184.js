// TG184 finite exact algebra controls; no physical gap certification.
// Run: node scripts/check_ym_tg184.js
console.log('TG184 exact assertions PASS:', (function checkTG184(){
 let n=0; const eq=(a,b)=>{if(a!==b)throw Error(`${a} != ${b}`);n++};
 const mul=([a,b,c,d],[e,f,g,h])=>[a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e];
 const bar=([a,b,c,d])=>[a,-b,-c,-d], dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
 const basis=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>i===j?1n:0n));
 const units=basis.flatMap(q=>[q,q.map(x=>-x)]);
 const qs=[...units,[1n,2n,2n,0n],[2n,-1n,0n,2n],[3n,4n,-2n,1n]];
 const matrix=(a,b)=>basis.map(e=>basis.map(f=>dot(mul(e,a),mul(bar(b),f))));
 const form=(g,m,h)=>g.reduce((s,x,i)=>s+x*dot(m[i],h),0n);
 for(const a of qs)for(const b of qs){let m=matrix(a,b);eq(m.reduce((s,r,i)=>s+r[i],0n),4n*a[0]*b[0]);
 for(const g of qs)for(const h of qs)eq(mul(mul(mul(g,a),bar(h)),b)[0],form(g,m,h));}
 // Literal periodic plaquettes on a 2x2x2x3 torus, direction-0 seam.
 const L=[2,2,2,3], vol=L.reduce((a,b)=>a*b,1);
 const coord=i=>L.map((l,k)=>Math.floor(i/L.slice(0,k).reduce((a,b)=>a*b,1))%l);
 const idx=x=>x.reduce((s,v,k)=>s+v*L.slice(0,k).reduce((a,b)=>a*b,1),0);
 const step=(i,k)=>{let x=coord(i);x[k]=(x[k]+1)%L[k];return idx(x)};
 const cut=(i,d)=>d===0&&coord(i)[0]===L[0]-1;
 const pla=(U,x,i,j)=>mul(mul(mul(U[x][i],U[step(x,i)][j]),bar(U[step(x,j)][i])),bar(U[x][j]))[0];
 let seed=19;const rnd=()=>{seed=(seed*1664525+1013904223)>>>0;return units[(seed>>>24)%8]};
 for(let trial=0;trial<40;trial++){
  const R=Array.from({length:vol},()=>Array.from({length:4},rnd)),g=Array.from({length:3},rnd),h=Array.from({length:3},rnd);
  // Anchor remainder identity; anchor at (1,0,0,t).
  for(let t=0;t<3;t++)R[idx([1,0,0,t])][0]=basis[0];
  const U=R.map((row,x)=>row.map((r,d)=>cut(x,d)?mul(g[coord(x)[3]],r):r));
  const V=U.map((row,x)=>row.map((r,d)=>mul(mul(h[coord(x)[3]],r),bar(h[coord(step(x,d))[3]]))));
  for(let x=0;x<vol;x++)for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
   const z=pla(U,x,i,j);eq(z,pla(V,x,i,j));
   if(i===0&&cut(x,0)){
    const a=mul(mul(R[x][0],R[step(x,0)][j]),bar(R[step(x,j)][0])),b=bar(R[x][j]);
    eq(z,form(g[coord(x)[3]],matrix(a,b),g[coord(step(x,j))[3]]));
    if(j!==3){const gm=g[coord(x)[3]].map(v=>-v);eq(z,form(gm,matrix(a,b),gm));}
   }else eq(z,pla(R,x,i,j));
  }
 }
 // Exact signed-ring expansion with arbitrary positive edge factors u +/- v.
 for(let N=2;N<=9;N++)for(let trial=0;trial<31;trial++){
  const u=Array.from({length:N},(_,i)=>BigInt(7+i+trial%5)),v=u.map((x,i)=>BigInt((i*3+trial*7)%11-5));
  let s=0n;for(let k=0;k<2**N;k++){let p=1n;for(let i=0;i<N;i++)p*=u[i]+v[i]*(((k>>i)&1)===((k>>((i+1)%N))&1)?1n:-1n);s+=p;}
  const prod=a=>a.reduce((s,x)=>s*x,1n);
  eq(s,(1n<<BigInt(N))*(prod(u)+prod(v)));
 }
 // Exact unnormalized derivative identities: Z_x=-sum w S_x,
 // Z_xy=sum w (S_x S_y-S_xy); multiply Hessian formula by Z^2.
 for(let t=0;t<101;t++){
  const w=[1n,2n,3n,5n],x=w.map((_,i)=>BigInt((t+3*i)%13-6)),y=w.map((_,i)=>BigInt((3*t+5*i)%17-8)),z=w.map((_,i)=>BigInt((t+7*i)%9-4));
  const sum=a=>a.reduce((s,v,i)=>s+w[i]*v,0n),Z=w.reduce((a,b)=>a+b,0n),Zx=-sum(x),Zy=-sum(y),Zxy=sum(x.map((v,i)=>v*y[i]-z[i]));
  eq(Zx*Zy-Z*Zxy,Z*sum(z)-Z*sum(x.map((v,i)=>v*y[i]))+sum(x)*sum(y));
 }
 return n;
})());

'use strict';
// JMD/DASHI exact outward integer certificate and finite algebra controls.
function campaign(){
 const counts={NS:0,RH:0,BSD:0,Hodge:0,YM:0},ck=(lane,c,m)=>{if(!c)throw Error(lane+" "+m);counts[lane]++};
 // First 100 Odlyzko zeros, then 101,162,253,363, truncated to
 // millioordinates and widened [-.001,+.002]. Published accuracy 3e-9.
 const milli=[14134,21022,25010,30424,32935,37586,40918,43327,48005,49773,52970,56446,59347,60831,65112,67079,69546,72067,75704,77144,79337,82910,84735,87425,88809,92491,94651,95870,98831,101317,103725,105446,107168,111029,111874,114320,116226,118790,121370,122946,124256,127516,129578,131087,133497,134756,138116,139736,141123,143111,146000,147422,150053,150925,153024,156112,157597,158849,161188,163030,165537,167184,169094,169911,173411,174754,176441,178377,179916,182207,184874,185598,187228,189416,192026,193079,195265,196876,198015,201264,202493,204189,205394,207906,209576,211690,213347,214547,216169,219067,220714,221430,224007,224983,227421,229337,231250,231987,233693,236524,237769,336841,474658,630473];
 ck("RH",milli.length===104,"table cardinality");
 const lo=milli.map(v=>BigInt(v-1)),hi=milli.map(v=>BigInt(v+2));
 let t=1000n;for(let j=0;j<15;j++){lo.push(1000n*t);hi.push(1000n*(t+48n));t=t*33n/25n}
 const T=3000000000000n,scale=10n**60n,U=1000000n,ceil=(a,b)=>{if(a<0n||b<=0n)throw Error("outward domain");return (a+b-1n)/b};
 ck("RH",lo.length===119,"119 actual distinct interval nodes");
 for(let i=0;i<lo.length;i++){ck("RH",0n<lo[i]&&lo[i]<hi[i]&&hi[i]<1000n*T,"interval admission");if(i)ck("RH",hi[i-1]<lo[i],"disjoint ordinate intervals")}
 // Bounds M_i on ordinary Lagrange coefficient: all factors rounded
 // upward on exact fixed-point lattice, multiplied upward at every step.
 let numerator=0n;
 for(let i=0;i<lo.length;i++){
  let factors=[];
  for(let j=0;j<lo.length;j++)if(i!==j){
   let s=i<j?i:j,l=i<j?j:i,aa=hi[s]**2n,bb=lo[l]**2n;
   let gapN=U*(bb-aa),gapD=aa*bb,BN=U*T*T+lo[j]**2n,BD=lo[j]**2n*T*T;
   ck("RH",gapN>0n,"actual reciprocal interval gap");
   factors.push(ceil(scale*BN*gapD,BD*gapN));
  }
  factors.sort((a,b)=>a>b?-1:a<b?1:0);
  let M=scale;for(let f of factors)M=ceil(M*f,scale);
  numerator+=5n*M*M*hi[i]**2n;
 }
 const denominator=T*scale*scale*U;
 ck("RH",8n*numerator<5n*denominator,"119D tail ratio <5/8");
 const ratio=ceil(numerator*10n**12n,denominator);
 const ratioUpper=String(ratio/10n**12n)+"."+String(ratio%10n**12n).padStart(12,"0");
 // Exact Gaussian integer polarization projections on rational unit sphere.
 const ca=(a,b)=>[a[0]+b[0],a[1]+b[1]],cm=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],cs=(a,b)=>[a[0]-b[0],a[1]-b[1]],cn=a=>a[0]*a[0]+a[1]*a[1],dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
 const cross=(a,b)=>[cs(cm(a[1],b[2]),cm(a[2],b[1])),cs(cm(a[2],b[0]),cm(a[0],b[2])),cs(cm(a[0],b[1]),cm(a[1],b[0]))],norm=a=>a.reduce((s,x)=>s+cn(x),0n);
 function sphere(a,b){a=BigInt(a);b=BigInt(b);return {n:[2n*a,2n*b,1n-a*a-b*b],d:1n+a*a+b*b}}
 function project({n,d},v,s){let r=n.map((x,i)=>[(d*d*v[i][0]-x*dot(n,v.map(z=>z[0]))),(d*d*v[i][1]-x*dot(n,v.map(z=>z[1])))]),c=cross(n.map(x=>[x,0n]),v);return r.map((x,i)=>ca(x,[-s*d*c[i][1],s*d*c[i][0]]))}
 let seed=119369,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 for(let k=0;k<4000;k++){let a=sphere(rnd(15)-7,rnd(15)-7),b=sphere(rnd(15)-7,rnd(15)-7),v=Array.from({length:3},()=>[BigInt(rnd(11)-5),BigInt(rnd(11)-5)]),w=Array.from({length:3},()=>[BigInt(rnd(11)-5),BigInt(rnd(11)-5)]),x=project(a,v,1n),y=project(b,w,1n),D=a.d*b.d,C=dot(a.n,b.n);
  ck("NS",dot(a.n,a.n)===a.d*a.d&&dot(b.n,b.n)===b.d*b.d,"rational unit directions");
  ck("NS",4n*D*D*norm(cross(x,y))===(4n*D*D-(D+C)**2n)*norm(x)*norm(y),"literal rank-one helical angular loss");
  let anti={n:a.n.map(x=>-x),d:a.d},z=project(anti,w,-1n);ck("NS",norm(cross(x,z))===0n,"exact antipodal mixed collision");
 }
 for(let L=4n;L<=24n;L++)for(let p=1n;p<=1024n;p++){
  let s=0n;for(let h=1n;L**4n*h**5n<=16n*p**4n;h*=2n)s+=h**5n;
  ck("NS",31n*L**4n*s<=512n*p**4n,"angular fifth-power shell sum");
 }
 // Original cusp tail completed-square comparison (rational grid).
 for(let s=0n;s<=200n;s++)for(let l=0n;l<=40n;l++)ck("BSD",600n*l*s<=s*s+90000n*l*l,"cusp square bound");
 // Finite determinant-square identity using exact Bareiss on integral
 // matrices; the actual F-relative metric determinant is a separate identity.
 const tr=A=>A[0].map((_,i)=>A.map(r=>r[i])),mm=(A,B)=>A.map(r=>B[0].map((_,i)=>r.reduce((s,x,j)=>s+x*B[j][i],0n)));
 function det(A){A=A.map(r=>r.slice());let n=A.length,d=1n,sgn=1n;for(let k=0;k<n-1;k++){let p=k;while(p<n&&!A[p][k])p++;if(p===n)return 0n;if(p!==k){[A[k],A[p]]=[A[p],A[k]];sgn=-sgn}let a=A[k][k];for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){let z=A[i][j]*a-A[i][k]*A[k][j];if(z%d)throw Error("Bareiss");A[i][j]=z/d}for(let i=k+1;i<n;i++)A[i][k]=0n;d=a}return sgn*A[n-1][n-1]}
 for(let t=0;t<200;t++){let A=Array.from({length:6},()=>Array.from({length:6},()=>BigInt(rnd(11)-5))),B=Array.from({length:6},()=>Array.from({length:6},()=>BigInt(rnd(11)-5))),q=[3n,-3n,-1n,1n,-1n,1n],Q=q.map((x,i)=>q.map((_,j)=>i===j?x:0n));ck("Hodge",det(mm(mm(tr(A),Q),B))===det(A)*det(Q)*det(B),"metric volume pair product")}
 // Actual even periodic independent colours and dense nonnegative
 // marked incidence. No continuous Wilson integration.
 const N=4,coord=Array.from({length:N**4},(_,i)=>Array.from({length:4},(_,j)=>Math.floor(i/N**j)%N)),idx=x=>x.reduce((s,v,i)=>s+v*N**i,0),shift=(x,i)=>x.map((v,j)=>i===j?(v+1)%N:v),edge=(x,i)=>4*idx(x)+i,col=e=>2*(e%4)+coord[Math.floor(e/4)].reduce((s,v,j)=>s+(j===e%4?0:v),0)%2;
 const P=[];for(let x of coord)for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){let p=[edge(x,i),edge(shift(x,i),j),edge(shift(x,j),i),edge(x,j)];ck("YM",new Set(p.map(col)).size===4,"original colours");P.push(p)}
 for(let t=0;t<100;t++){let w=P.map(()=>rnd(5)),open=Array.from({length:4*N**4},()=>rnd(3)!==0),s=Array(4*N**4).fill(0),rhs=0;
  for(let i=0;i<P.length;i++){let es=P[i].filter(e=>open[e]);if(es.length)rhs+=w[i]**2;for(let e of es)s[e]+=w[i]}
  let by=Array(8).fill(0);for(let e=0;e<s.length;e++)by[col(e)]+=s[e]**2;
  ck("YM",by.reduce((a,b)=>a+b,0)>=rhs&&8*Math.max(...by)>=rhs,"dense same-sign marked variance incidence");
 }
 return {counts,dimension:lo.length,ratioUpper};
}
console.log(JSON.stringify(campaign()));

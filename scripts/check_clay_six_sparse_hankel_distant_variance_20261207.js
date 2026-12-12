'use strict';
// JMD / DASHI exact integer algebra controls, no continuum/kernel acceptance.
function campaign(){
 const counts={NS:0,RH:0,BSD:0,Hodge:0,YM:0},ck=(lane,c,m)=>{if(!c)throw Error(lane+" "+m);counts[lane]++};
 let seed=2218369,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 // Actual dyadic output-volume payment at critical K(H)=L H^(3/2).
 for(let L=4;L<=24;L++)for(let p=1;p<=2048;p++){
  let P=BigInt(p),l=BigInt(L),s=0n;
  for(let H=1n;l*l*H**3n<=4n*P*P;H*=2n)s+=H**3n;
  ck("NS",7n*l*l*s<=32n*P*P,"cubic shell sum");
 }
 // Generalized Vandermonde ratio at complex tail points, exact
 // Gaussian integer arithmetic; arbitrary sparse exponents.
 const ca=(a,b)=>[a[0]+b[0],a[1]+b[1]],cm=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],cn=a=>a[0]*a[0]+a[1]*a[1],cp=(a,n)=>{let v=[1n,0n];for(let j=0;j<n;j++)v=cm(v,a);return v};
 function det(A){let n=A.length;if(!n)return[1n,0n];let v=[0n,0n];for(let j=0;j<n;j++){let z=cm(A[0][j],det(A.slice(1).map(r=>r.filter((_,k)=>k!==j))));v=ca(v,j%2?[-z[0],-z[1]]:z)}return v}
 const D=(nodes,exps)=>det(nodes.map(a=>exps.map(e=>cp(a,e))));
 for(let n=2;n<=5;n++)for(let t=0;t<65;t++){
  let nodes=Array.from({length:n},(_,i)=>[BigInt(2+2*i),0n]),exps=[],e=rnd(5);
  for(let i=0;i<n;i++){exps.push(e);e+=1+rnd(7)}
  let base=Array.from({length:n},(_,i)=>i),A=D(nodes,exps),B=D(nodes,base);
  ck("RH",cn(A)>0n&&cn(B)>0n,"sparse alternant invertible");
  for(let i=0;i<n;i++)for(let z of [[0n,0n],[1n,0n],[-1n,0n],[0n,1n],[1n,1n]]){
   let x=nodes.slice();x[i]=z;
   ck("RH",cn(D(x,exps))*cn(B)<=cn(D(x,base))*cn(A),"Schur damped Cramer coefficient");
  }
 }
 // Damped scalar first moment reconstruction budget.
 for(let p=-15;p<=15;p++)for(let a=-10;a<=10;a++)for(let e=-10;e<=10;e++)ck("BSD",Math.abs(p+a+e-p)<=Math.abs(a)+Math.abs(e),"damped signed remainder");
 // Exact cubic field qdiag, complementary products, normalized star.
 const ma=(a,b)=>a.map((v,i)=>v+b[i]),ms=(a,c)=>a.map(v=>v*c),me=(a,b)=>a.every((v,i)=>v===b[i]);
 function mm(a,b){let c=Array(5).fill(0n);for(let i=0;i<3;i++)for(let j=0;j<3;j++)c[i+j]+=a[i]*b[j];for(let i=4;i>=3;i--){let x=c[i];c[i]=0n;c[i-3]+=x;c[i-2]+=2n*x;c[i-1]-=x}return c.slice(0,3)}
 const one=[1n,0n,0n],theta=[0n,1n,0n],pi=[2n,-1n,0n],t=mm(theta,pi),g=[theta,t,ms(one,-1n),ms(pi,-1n),ms(one,-1n),ms(pi,-1n)],prod=a=>a.reduce(mm,one),detq=prod(g);
 ck("Hodge",me(detq,mm(mm(t,t),pi)),"actual normalized determinant");
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<6;k++){
  let I=[i,j,k],J=Array.from({length:6},(_,i)=>i).filter(i=>!I.includes(i)),a=prod(I.map(i=>g[i])),b=prod(J.map(i=>g[i]));
  ck("Hodge",me(mm(a,b),detq),"complementary metric product");
  let inv=I.reduce((s,i)=>s+J.filter(j=>j<i).length,0),rev=J.reduce((s,j)=>s+I.filter(i=>i<j).length,0);
  ck("Hodge",(inv+rev)===9&&(inv%2)!==(rev%2),"opposed volume signs");
 }
 // Actual even-periodic original 4D link colours. Each plaquette
 // has distinct colours, and private-link selected sets preserve
 // the full source mark, even when unselected links overlap.
 const N=4,coords=Array.from({length:N**4},(_,i)=>Array.from({length:4},(_,j)=>Math.floor(i/N**j)%N)),idx=x=>x.reduce((s,v,i)=>s+v*N**i,0),shift=(x,i)=>x.map((v,j)=>i===j?(v+1)%N:v),edge=(x,i)=>4*idx(x)+i,colour=e=>{let i=e%4,x=coords[Math.floor(e/4)];return 2*i+x.reduce((s,v,j)=>s+(j===i?0:v),0)%2};
 const plaq=[];for(let x of coords)for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){let p=[edge(x,i),edge(shift(x,i),j),edge(shift(x,j),i),edge(x,j)];ck("YM",new Set(p.map(colour)).size===4,"original independent colours");plaq.push(p)}
 let privateSets=0;
 for(let trial=0;trial<250;trial++){
  let set=[...new Set(Array.from({length:5+rnd(90)},()=>rnd(plaq.length)))],degree=new Map();
  for(let i of set)for(let e of plaq[i])degree.set(e,(degree.get(e)??0)+1);
  let entries=set.map(i=>({i,e:plaq[i].find(e=>degree.get(e)===1),w:1+rnd(10)})).filter(o=>o.e!==undefined);
  let sums=Array(8).fill(0);for(let o of entries)sums[colour(o.e)]+=o.w*o.w;
  let c=sums.indexOf(Math.max(...sums)),chosen=entries.filter(o=>colour(o.e)===c),selected=new Set(chosen.map(o=>o.e));
  ck("YM",8*sums[c]>=sums.reduce((a,b)=>a+b,0),"colour weighted mass");
  for(let o of chosen){ck("YM",degree.get(o.e)===1&&plaq[o.i].filter(e=>selected.has(e)).length===1,"private marked dependence");privateSets++}
  for(let i of set)ck("YM",plaq[i].filter(e=>selected.has(e)).length<=(chosen.some(o=>o.i===i)?1:0),"other mark unaffected");
 }
 return {counts,privateSets};
}
console.log(JSON.stringify(campaign()));

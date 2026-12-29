#!/usr/bin/env node
"use strict";
// Classical public Leech lattice coordinates and supplied Gram checks.
function make(){
 const n=24,g=[0,1,5,6,7,9,11],bit=(x,i)=>(x>>>i)&1;
 let rows=Array.from({length:12},(_,i)=>g.reduce((s,j)=>s|(1<<(i+j)),1<<23));
 for(let i=0;i<12;i++){let k=i;while(k<12&&!bit(rows[k],i))k++;if(k===12)throw Error("pivot");[rows[i],rows[k]]=[rows[k],rows[i]];for(let j=0;j<12;j++)if(j!==i&&bit(rows[j],i))rows[j]^=rows[i]}
 const A=rows.map(r=>Array.from({length:24},(_,i)=>bit(r,i))),basis=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
 const t=basis[0].map((_,i)=>i===0?-3:1);
 const evenCols=[...A.map(r=>r.map(x=>2*x)),...basis.slice(12,23).map(r=>r.map((x,i)=>4*x-(i===23?4:0))),basis[23].map(x=>8*x)];
 const readEven=x=>{const c=x.slice(0,12).map(a=>a/2),z=x.map((a,i)=>(a-c.reduce((s,v,j)=>s+v*evenCols[j][i],0))/4);return [...c,...z.slice(12,23),z.slice(12).reduce((s,a)=>s+a,0)/2]};
 const d=readEven(t.map(x=>2*x));if(d[1]!==1)throw Error("pivot2");
 const cols=evenCols.map((r,i)=>i===1?t:r);
 const readLinear=x=>{let c=readEven(x),k=c[1];return c.map((a,i)=>i===1?2*k:a-d[i]*k)};
 const tr=A=>A[0].map((_,i)=>A.map(r=>r[i])),B=tr(cols),N=tr(basis.map(x=>readLinear(x).map(y=>8*y)));
 const mm=(A,B)=>A.map(r=>tr(B).map(c=>c.reduce((s,x,i)=>s+x*r[i],0))),G=mm(tr(B),B).map(r=>r.map(x=>x/8)),Gi=mm(N,tr(N)).map(r=>r.map(x=>x/8));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),I=basis.map(r=>r.map(x=>8*x));
 let checks=0;const ck=b=>{if(!b)throw Error("check "+checks);checks++};
 ck([B,N,G,Gi].every(m=>m.flat().every(Number.isInteger)));ck(eq(mm(N,B),I));ck(eq(mm(B,N),I));ck(eq(mm(G,Gi),basis));ck(eq(mm(Gi,G),basis));ck(G.every((r,i)=>r[i]%2===0));
 const mod=(x,q)=>(x%q+q)%q;
 const code=mask=>Array.from({length:n},(_,i)=>A.reduce((s,r,j)=>s+bit(mask,j)*r[i],0)%2);
 const member=x=>{const m=mod(x[0],2);if(x.some(a=>mod(a,2)!==m)||mod(x.reduce((s,a)=>s+a,0)-4*m,8)!==0)return false;const r=x.map(a=>mod((a-m)/2,2));return eq(r,code(r.slice(0,12).reduce((s,a,i)=>s+(a<<i),0)))};
 const mv=(M,v)=>M.map(r=>r.reduce((s,x,i)=>s+x*v[i],0)),read=x=>mv(N,x).map(a=>a/8),chart=x=>read(x).every(Number.isInteger);
 const hist={};for(let m=0;m<4096;m++){let c=code(m),w=c.reduce((s,a)=>s+a,0);hist[w]=(hist[w]||0)+1;ck(w%4===0);ck(w===0||w>=8);for(let parity=0;parity<2;parity++){let x=c.map((a,i)=>2*a+parity*t[i]);ck(member(x));ck(chart(x));ck(eq(mv(B,read(x)),x));}}
 ck(eq(hist,{0:1,8:759,12:2576,16:759,24:1}));
 for(let i=0;i<n;i++){ck(member(cols[i]));ck(eq(read(cols[i]),basis[i]));}
 let seed=369;const rnd=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%k;};
 for(let k=0;k<1500;k++){const v=basis.map(()=>rnd(101)-50),x=mv(B,v);ck(member(x));ck(eq(read(x),v));const y=x.slice();y[rnd(24)]+=1+rnd(7);ck(member(y)===chart(y));}
 function det(A){let a=A.map(r=>r.map(BigInt)),prev=1n,sign=1n;if(!a.length)return 1n;for(let k=0;k<a.length-1;k++){let j=k;while(j<a.length&&!a[j][k])j++;if(j===a.length)return 0n;if(j!==k){[a[j],a[k]]=[a[k],a[j]];sign=-sign}const p=a[k][k];for(let i=k+1;i<a.length;i++){for(let j=k+1;j<a.length;j++){const x=a[i][j]*p-a[i][k]*a[k][j];if(x%prev)throw Error("nonexact");a[i][j]=x/prev}a[i][k]=0n;}prev=p;}return sign*a.at(-1).at(-1);}
 const db=det(B),dg=det(G);ck(db===-(8n**12n)||db===8n**12n);ck(dg===1n);
 // Supplied independent sublattice bases only, not a sublattice search.
 for(let k=1;k<=24;k++){const H=basis.slice(0,k).map((r,i)=>r.map((a,j)=>j===i?1:(j>=k?rnd(5)-2:0)));const D=mm(mm(H,G),tr(H)),base=det(D);ck(base>=1n);for(const w of [1,2,3,7]){const scaled=det(D.map(r=>r.map(a=>w*a)));ck(scaled===BigInt(w)**BigInt(k)*base);ck(scaled>=BigInt(w)**BigInt(k));}}
 return {A,B,N,G,Gi,checks,hist,d,detB:String(db),detG:String(dg)};
}
const r=make();console.log(JSON.stringify({checks:r.checks,hist:r.hist,detB:r.detB,detG:r.detG}));

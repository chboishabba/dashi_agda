"use strict";
function campaign(){
 const ck=(b,m)=>{if(!b)throw Error(m)};
 let harmonic=0,transpose=0,blocks=0,gevrey=0,cosets=0,monster=0;
 // Exact denominator-cleared sharp harmonic product and quadratic variational bound.
 for(let e=0;e<=12;e++)for(let f=0;f<=12;f++)for(let a=0;a<=12;a++)for(let b=0;b<=12;b++){
  ck(Math.min(e*b,f*a)*(a+b)<=(e+f)*a*b,"harmonic");harmonic++;
 }
 // Literal first-Tits polynomial and transpose of pass58 nilpotent.
 const key=x=>x.slice().sort((a,b)=>a-b).join(","),add=(p,k,v)=>{let z=(p.get(k)||0n)+v;if(z)p.set(k,z);else p.delete(k);};
 const idx=(b,i,j)=>9*b+3*i+j,perms=[[0,1,2,1],[0,2,1,-1],[1,0,2,-1],[1,2,0,1],[2,0,1,1],[2,1,0,-1]];
 let N=new Map();for(let b=0;b<3;b++)for(let [i,j,k,s] of perms)add(N,key([idx(b,0,i),idx(b,1,j),idx(b,2,k)]),BigInt(s));
 for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++)add(N,key([idx(0,i,j),idx(1,j,k),idx(2,k,i)]),-1n);
 let G=new Map();for(let b=0;b<3;b++){let p=(b+2)%3;G.set(idx(b,1,0),[idx(p,0,2),-1n]);G.set(idx(b,2,0),[idx(p,0,1),1n]);}
 let T=new Map([...G].map(([i,[j,s]])=>[j,[i,s]]));
 for(let A of [G,T]){let p=new Map();for(let [k,v] of N){let xs=k.split(",").map(Number);for(let i=0;i<3;i++)if(A.has(xs[i])){let [j,s]=A.get(xs[i]),ys=xs.slice();ys[i]=j;add(p,key(ys),v*s);}}
 ck(p.size===0,"norm infinitesimal");transpose++;
 for(let [i,[j,s]] of A){ck(!A.has(j),"square zero");transpose++;}}
 // Within-block full units and cross-block nonzero graph generate all units.
 let reach=Array.from({length:27},(_,i)=>Array.from({length:27},(_,j)=>Math.floor(i/9)===Math.floor(j/9)));
 for(let [i,[j]] of G)reach[i][j]=reach[j][i]=true;
 for(let k=0;k<27;k++)for(let i=0;i<27;i++)for(let j=0;j<27;j++)reach[i][j]||=reach[i][k]&&reach[k][j];
 for(let row of reach)for(let b of row){ck(b,"full matrix algebra");blocks++}
 for(let p=1n,fac=1n;p<=40n;p++){fac*=p;ck(fac<=p**p,"factorial cap");gevrey++;}
 // Exact quotient fibres of a single Eisenstein block; d=3.
 const D=[[1n,1n],[-1n,2n]],mul=(A,B)=>A.map(row=>B[0].map((_,j)=>row.reduce((s,v,k)=>s+v*B[k][j],0n)));
 function code(A,v){let d=A[0][0]*A[1][1]-A[0][1]*A[1][0],m=x=>((x%d)+d)%d;return m(A[1][1]*v[0]-A[0][1]*v[1])+","+m(-A[1][0]*v[0]+A[0][0]*v[1]);}
 let P=D;for(let n=1;n<=4;n++){let Q=mul(P,D),d=3**(n+1),cells=new Map(),rows=new Map();for(let a=0;a<d;a++)for(let b=0;b<d;b++){let v=[BigInt(a),BigInt(b)],k=code(Q,v);if(!cells.has(k))cells.set(k,v);}
 for(let v of cells.values()){let h=code(D,v),l=code(P,v);if(!rows.has(h))rows.set(h,new Set());rows.get(h).add(l);}
 ck(rows.size===3&&[...rows.values()].every(x=>x.size===3**(n-1)),"coset ranks");cosets+=rows.size;P=Q}
 let sym=Array(13).fill(0),ext=Array(13).fill(0),hom=Array(13).fill(0);for(let a=1;a<13;a++)for(let b=1;b<13;b++){hom[(a-b+13)%13]++;if(a<=b)sym[(a+b)%13]++;if(a<b)ext[(a+b)%13]++;}
 for(let i=0;i<13;i++){ck(sym[i]===6&&ext[i]===(i===0?6:5)&&hom[i]===(i===0?12:11),"Singer census");monster++}
 return {harmonic,transpose,blocks,gevrey,cosets,monster};
}
if(typeof module!=="undefined")module.exports={campaign};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(campaign()));

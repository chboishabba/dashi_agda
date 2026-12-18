// Johl Brown / DASHI, ChatGPT-assisted. Brox CP102-F and classical Fano/non-Fano characteristic-dependent rank inequalities (Dougherty, Freiling, Zeger, arXiv:1401.2507). Explicit graph-chart rank budget, not general Gaussian flag limit or priority claim.
function suite(){
 const ok=(b,m)=>{if(!b)throw Error(m)},mod=(x,p)=>((x%p)+p)%p,vec=(n,f)=>Array.from({length:n},(_,i)=>f(i)),id=n=>vec(n,i=>vec(n,j=>+(i===j))),zero=n=>vec(n,()=>vec(n,()=>0)),mul=(A,B,p)=>A.map(r=>vec(B[0].length,j=>mod(r.reduce((s,x,k)=>s+x*B[k][j],0),p))),add=(A,B,p,sign=1)=>A.map((r,i)=>r.map((x,j)=>mod(x+sign*B[i][j],p))),stack=(...A)=>A.flat(),join=(...A)=>A[0].map((r,i)=>A.flatMap(B=>B[i]));
 function rank(A,p){A=A.map(r=>r.slice());let k=0;for(let j=0;j<A[0].length&&k<A.length;j++){let i=k;while(i<A.length&&!A[i][j])i++;if(i===A.length)continue;[A[i],A[k]]=[A[k],A[i]];let v=1;while(mod(v*A[k][j],p)!==1)v++;A[k]=A[k].map(x=>mod(v*x,p));for(let i=k+1;i<A.length;i++){let z=A[i][j];if(z)A[i]=A[i].map((x,t)=>mod(x-z*A[k][t],p))}k++}return k}
 let seed=86369,rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},counts={odd:0,even:0,sharp:0,zeroEven:0,rankChecks:0,graphChecks:0,leakChecks:0,minRatio:Infinity};
 for(let p of [2,3,5,7,11])for(let k=0;k<400;k++){let n=1+rng(7),I=id(n),O=zero(n),random=()=>vec(n,()=>vec(n,()=>rng(p))),invertible=()=>{let M;do{M=random()}while(rank(M,p)!==n);return M};
 let U=invertible(),V=invertible(),W=invertible(),S=invertible(),T=invertible(),X=random(),Y=random(),Z=random();
 if(k%5===0){W=invertible();V=mul(W,U,p);S=U;T=V;X=Y=Z=O}
 if(k%5===1){V=mul(W,U,p).map(r=>r.map(x=>mod(-x,p)));S=U;T=V;X=Y=Z=O}
 let A=stack(I,O,O),B=stack(O,I,O),C=stack(O,O,I),D=stack(I,U,X),E=stack(I,Y,V),F=stack(Z,I,W),H=stack(I,S,T),D0=stack(I,U,O),E0=stack(I,O,V),F0=stack(O,I,W);
 let l=[rank(X,p),rank(Y,p),rank(Z,p)],h=[rank(join(C,D,H),p)-2*n,rank(join(B,E,H),p)-2*n,rank(join(A,F,H),p)-2*n],r=rank(join(D,E,F),p),r0=rank(join(D0,E0,F0),p);
 ok(h[0]===rank(add(S,U,p,-1),p)&&h[1]===rank(add(T,V,p,-1),p)&&h[2]===rank(add(T,mul(W,S,p),p,-1),p),"H graph defect");
 ok(r0===2*n+rank(add(V,mul(W,U,p),p),p),"projected rank");ok(r0<=r+l.reduce((a,b)=>a+b,0),"leak perturbation");counts.graphChecks+=4;counts.leakChecks++;
 let budget=r-2*n+[...l,...h].reduce((a,b)=>a+b,0);if(p!==2){ok(budget>=n,"odd quantitative Fano");counts.odd++;if(budget===n)counts.sharp++;counts.minRatio=Math.min(counts.minRatio,budget/n)}else{counts.even++;if(budget===0)counts.zeroEven++}counts.rankChecks+=7;
 }return counts
}
console.log(JSON.stringify(suite(),null,2));

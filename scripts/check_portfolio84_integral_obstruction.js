// Johl Brown / DASHI, ChatGPT-assisted. Classical integer lattice diagonalization and multiplication-by-c kernel/image chase. Source donor arithmetic PrecisionPathSaturationExact; finite abelian presentations only.
function suite(){
 const ok=(x,m)=>{if(!x)throw Error(m)},abs=x=>x<0n?-x:x,mod=(x,n)=>((x%n)+n)%n,vec=(n,f)=>Array.from({length:n},(_,i)=>f(i)),dot=(a,b)=>a.reduce((z,x,i)=>z+x*b[i],0n);
 function solve(M,b){
  let n=M.length,m=M[0].length,A=M.map(r=>r.slice()),U=vec(n,i=>vec(n,j=>BigInt(i===j))),V=vec(m,i=>vec(m,j=>BigInt(i===j)));
  function rs(i,j){[A[i],A[j]]=[A[j],A[i]];[U[i],U[j]]=[U[j],U[i]]}
  function cs(i,j){for(let r of A)[r[i],r[j]]=[r[j],r[i]];for(let r of V)[r[i],r[j]]=[r[j],r[i]]}
  function ra(i,j,q){A[i]=A[i].map((x,k)=>x+q*A[j][k]);U[i]=U[i].map((x,k)=>x+q*U[j][k])}
  function ca(i,j,q){for(let r of A)r[i]+=q*r[j];for(let r of V)r[i]+=q*r[j]}
  let k=0;for(;k<Math.min(n,m);k++){let ij=null;for(let i=k;i<n&&!ij;i++)for(let j=k;j<m;j++)if(A[i][j]){ij=[i,j];break}if(!ij)break;rs(k,ij[0]);cs(k,ij[1]);
   for(;;){let changed=false;for(let i=k+1;i<n;i++)if(A[i][k]){ra(i,k,-(A[i][k]/A[k][k]));if(A[i][k])rs(i,k);changed=true;break}if(changed)continue;
    for(let j=k+1;j<m;j++)if(A[k][j]){ca(j,k,-(A[k][j]/A[k][k]));if(A[k][j])cs(j,k);changed=true;break}if(!changed)break}
   if(A[k][k]<0n){A[k]=A[k].map(x=>-x);U[k]=U[k].map(x=>-x)}
  }
  let y=U.map(r=>dot(r,b)),z=vec(m,()=>0n);for(let i=0;i<n;i++){let d=i<k?A[i][i]:0n;if(d?y[i]%d:y[i]){let w=U[i];ok(vec(m,j=>dot(w,M.map(r=>r[j]))).every(x=>d?x%d===0n:x===0n),"dual columns");ok(d?dot(w,b)%d!==0n:dot(w,b)!==0n,"dual target");return {w,d}}if(d)z[i]=y[i]/d}
  let x=V.map(r=>dot(r,z));ok(M.every((r,i)=>dot(r,x)===b[i]),"integer witness");return {x}
 }
 let seed=84369,rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 function all(D){let a=[[]];for(let d of D)a=a.flatMap(x=>vec(Number(d),i=>[...x,BigInt(i)]));return a}
 function mat(D,R,c){return R.map((r,i)=>[...r.map(v=>c*v),...vec(D.length,j=>i===j?D[i]:0n)])}
 function hom(D,E){return E.map(e=>D.map(d=>{let v;do{v=BigInt(rng(Number(e)))}while(v*d%e);return v}))}
 const counts={fixtures:0,sourceLift:0,imageOnly:0,imageObstruction:0,detectorOnly:0,saturated:0,sourceKernel:0,correctionChecks:0,integerChecks:0};
 for(let k=0;k<1300;k++){let D=vec(1+rng(3),()=>BigInt(2+rng(7))),E=vec(1+rng(3),()=>BigInt(2+rng(7))),F=vec(1+rng(2),()=>BigInt(2+rng(7))),R=hom(D,E),J=hom(E,F),T=J.map(r=>vec(D.length,i=>dot(r,R.map(t=>t[i])))),p=D.map(d=>BigInt(rng(Number(d)))),l=BigInt(1+rng(8)),q=BigInt(1+rng(8)),c=l*q,I=vec(D.length,i=>vec(D.length,j=>BigInt(i===j))),A=all(D);
  let b=p.map(x=>l*x),h=R.map(r=>dot(r,b)),f=T.map(r=>dot(r,b)),S=solve(mat(D,I,c),b),H=solve(mat(E,R,c),h),G=solve(mat(F,T,c),f);
  const oracle=(M,ds,v)=>A.some(a=>M.every((r,i)=>mod(dot(r,a)*c-v[i],ds[i])===0n));
  ok(Boolean(S.x)===oracle(I,D,b)&&Boolean(H.x)===oracle(R,E,h)&&Boolean(G.x)===oracle(T,F,f),"enumerated oracle");counts.integerChecks+=3;
  ok(!S.x||H.x,"source implies image");ok(!H.x||G.x,"image implies detector");
  if(S.x)counts.sourceLift++;else if(H.x)counts.imageOnly++;else{counts.imageObstruction++;if(G.x)counts.detectorOnly++}
  // actual saturation premise rho(Pi) in kH, not assumed for arbitrary tests.
  let sat=solve(mat(E,vec(E.length,i=>vec(E.length,j=>BigInt(i===j))),q),R.map(r=>dot(r,p)));if(sat.x){counts.saturated++;if(H.x&&!S.x)counts.sourceKernel++}
  if(H.x){let a=H.x.slice(0,D.length),res=b.map((x,i)=>x-c*a[i]);ok(R.every((r,i)=>mod(dot(r,res),E[i])===0n),"residual in kernel");let z=solve(mat(D,I,c),res);ok(Boolean(z.x)===Boolean(S.x),"correction independence");if(z.x){let y=a.map((v,i)=>v+z.x[i]);ok(b.every((v,i)=>mod(v-c*y[i],D[i])===0n),"source corrected")}counts.correctionChecks++}
  counts.fixtures++;
 }
 // explicit attached example and a detector-only failure with saturation premise.
 let S=solve([[25n,25n]],[5n]),H=solve([[125n,25n]],[25n]);ok(!S.x&&H.x,"Z25 rho5 k=l=5");
 let P=solve([[10n,25n]],[5n]),Q=solve([[10n,5n]],[5n]);ok(!P.x===false&&!!Q.x,"arithmetic control");
 // rectangular signed free-lattice fixtures, independent generated witness or congruence refusal.
 for(let i=0;i<300;i++){let n=1+rng(4),m=1+rng(5),M=vec(n,()=>vec(m,()=>BigInt(rng(15)-7))),x=vec(m,()=>BigInt(rng(9)-4)),b=M.map(r=>dot(r,x));ok(solve(M,b).x,"generated integer witness");counts.integerChecks++}
 return counts
}
console.log(JSON.stringify(suite(),null,2));

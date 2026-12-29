// Classical finite etale Frobenius, divisor inversion, and linear algebra. DASHI actual p13 and GF3^9 donor attachment. Finite reference only.
function campaign(){
 let checks=0,accepted=0,rejected=0,wild=0,rankChecks=0,seed=369;
 const ck=(c,m)=>{checks++;if(!c)throw Error(m)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const mod=(x,p)=>(x%p+p)%p,z=n=>Array(n).fill(0),trim=a=>{a=a.slice();while(a.length&&a.at(-1)===0)a.pop();return a};
 function div(a,b,p){a=trim(a.map(x=>mod(x,p)));let q=z(Math.max(0,a.length-b.length+1));while(a.length>=b.length){let k=a.length-b.length,c=a.at(-1);q[k]=c;for(let i=0;i<b.length;i++)a[i+k]=mod(a[i+k]-c*b[i],p);a=trim(a)}return [trim(q),a]}
 function mul(a,b,p){if(!a.length||!b.length)return [];let c=z(a.length+b.length-1);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j],p);return trim(c)}
 const rem=(a,f,p)=>div(a,f,p)[1];
 function pow(a,k,f,p){let b=[1];a=rem(a,f,p);while(k){if(k%2)b=rem(mul(a,b,p),f,p);k=Math.floor(k/2);a=rem(mul(a,a,p),f,p)}return b}
 function poly(k,d,p){let g=[];for(let i=0;i<d;i++){g.push(k%p);k=Math.floor(k/p)}return [...g,1]}
 function factors(f,p){let a=f.slice(),out=[];for(let d=1;2*d<=a.length-1;d++)for(let k=0;k<p**d&&2*d<=a.length-1;k++){let g=poly(k,d,p);while(a.length>=g.length){let [q,r]=div(a,g,p);if(r.length)break;out.push(g);a=q}}if(a.length>1)out.push(a);return out}
 function inv(a,p){for(let i=1;i<p;i++)if(a*i%p===1)return i;throw Error("nonunit")}
 function rank(M,p){let A=M.map(r=>r.slice()),r=0;for(let j=0;j<A[0].length&&r<A.length;j++){let i=r;while(i<A.length&&!A[i][j])i++;if(i===A.length)continue;[A[i],A[r]]=[A[r],A[i]];let u=inv(A[r][j],p);A[r]=A[r].map(x=>mod(x*u,p));for(let i=r+1;i<A.length;i++){let a=A[i][j];if(a)A[i]=A[i].map((x,k)=>mod(x-a*A[r][k],p))}r++}return r}
 const mm=(A,B,p)=>A.map(r=>B[0].map((_,j)=>mod(r.reduce((s,x,k)=>s+x*B[k][j],0),p)));
 const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
 const gcd=(a,b)=>b?gcd(b,a%b):a,phi=n=>Array.from({length:n},(_,i)=>i+1).filter(i=>gcd(i,n)===1).length;
 function mu(n){let k=n,s=1;for(let p=2;p*p<=k;p++)if(k%p===0){k/=p;s=-s;if(k%p===0)return 0}return k>1?-s:s}
 function Fmatrix(f,p){let n=f.length-1,x=pow([0,1],p,f,p),cs=[],a=[1];for(let j=0;j<n;j++){cs.push(a);a=rem(mul(a,x,p),f,p)}return I(n).map((r,i)=>r.map((_,j)=>cs[j][i]??0))}
 function detPoly(F,p){const n=F.length,L=1<<n,dp=Array.from({length:L},()=>z(n+1));dp[0][0]=1;for(let mask=0;mask<L-1;mask++){let i=0;for(let k=0;k<n;k++)if(mask>>k&1)i++;for(let j=0;j<n;j++)if(!(mask>>j&1)){let sign=1;for(let k=j+1;k<n;k++)if(mask>>k&1)sign=-sign;let dst=dp[mask|1<<j];for(let d=0;d<=i;d++){if(i===j)dst[d]=mod(dst[d]+sign*dp[mask][d],p);dst[d+1]=mod(dst[d+1]-sign*dp[mask][d]*F[i][j],p)}}}return dp[L-1]}
 function verify(f,p){f=f.map(x=>mod(x,p));let n=f.length-1,F=Fmatrix(f,p),fac=factors(f,p),sf=new Set(fac.map(g=>g.join(","))).size===fac.length;
  ck(eq(fac.reduce((a,g)=>mul(a,g,p),[1]),f),"factor replay");let invertible=rank(F,p)===n;ck(invertible===sf,"squarefree iff Frobenius invertible");
  if(!invertible){rejected++;return null}let b=[0],A=I(n),s=[0],c=z(n+1);
  for(let k=1;k<=n;k++){A=mm(A,F,p);b.push(n-rank(A.map((r,i)=>r.map((x,j)=>mod(x-+(i===j),p))),p));let a=0;for(let d=1;d<=k;d++)if(k%d===0)a+=mu(k/d)*b[d];ck(a>=0&&a%phi(k)===0,"divisible multiples");s.push(a/phi(k));rankChecks++}
  for(let d=n;d>=1;d--){c[d]=s[d];for(let k=2*d;k<=n;k+=d)c[d]-=c[k];ck(c[d]>=0,"nonnegative cycle counts")}
  let ref=z(n+1);fac.forEach(g=>ref[g.length-1]++);ck(eq(c,ref),"trial factorization");ck(c.reduce((a,x,d)=>a+x*d,0)===n,"dimension");
  for(let k=1;k<=n;k++)ck(b[k]===c.reduce((a,x,d)=>a+x*gcd(d,k),0),"nullity replay");
  let P=[1];for(let d=1;d<=n;d++)for(let j=0;j<c[d];j++)P=mul(P,[1,...z(d-1),p-1],p);
  ck(eq(detPoly(F,p),P),"independent subset determinant");accepted++;if(c.some((v,d)=>d>0&&d%p===0&&v>0))wild++;
  return {p,degree:n,nullities:b.slice(1),cycleCounts:c.slice(1),factorPolynomials:fac,detModP:P}
 }
 for(const [p,N] of [[2,6],[3,5],[5,4],[7,3]])for(let d=1;d<=N;d++)for(let k=0;k<p**d;k++)verify(poly(k,d,p),p);
 for(let t=0;t<120;t++){seed=(Math.imul(seed,1664525)+1013904223)>>>0;let p=[2,3,5,7][(seed>>>16)%4],n=4+(seed>>>24)%3,a=[];for(let i=0;i<n;i++){seed=(Math.imul(seed,1664525)+1013904223)>>>0;a.push((seed>>>8)%p)}verify([...a,1],p)}
 const original13=verify([16,0,20,0,1],13);ck(eq(original13.cycleCounts,[0,2,0,0]),"original biquadratic 13");
 const originalGF3=verify([-1,0,0,0,1,0,0,0,0,1],3);ck(originalGF3.cycleCounts[8]===1&&originalGF3.nullities[5]===3,"original GF3^9 sixth power");
 const cubicTypes={};for(let p=5;p<200;p++){if(Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(d=>p%d===0))continue;let r=verify([-2,0,0,1],p),k=r.cycleCounts.join(",");cubicTypes[k]=(cubicTypes[k]??0)+1}
 return {checks,accepted,rejected,rankChecks,wild,original13,originalGF3,cubicTypes}
}
console.log(JSON.stringify(campaign(),null,2));

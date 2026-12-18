// Johl Brown / DASHI: independent exact finite-field arithmetic
// comparator for the ORIGINAL E8 four Smith pairs. Classical finite DFT
// and root-of-unity arithmetic retain attribution. Finite field results
// do not constitute complex/Bishop/Lean kernel acceptance.
function audit(source,coxeterAudit){
 const c=coxeterAudit(source,true),ok=(b,m)=>{if(!b)throw Error(m)};
 const H=[[1,0,0,0,0,-1,0,0],[1,0,0,0,0,-2,1,0],[0,1,0,0,0,0,-1,-1],[0,1,0,0,0,0,-2,-1],[0,0,1,0,-1,0,0,-1],[0,0,1,0,-2,1,0,-1],[0,0,0,1,-1,0,-1,0],[0,0,0,1,-2,0,-1,1]];
 const J=[[3,-2,1,-1,0,1,-1,0],[-1,1,-1,1,0,-1,1,0],[-1,3,-2,1,-1,0,1,0],[0,-1,1,-1,1,0,-1,0],[-1,-1,3,-2,1,-1,0,-1],[1,0,-1,1,-1,1,0,0],[1,-1,-1,3,-1,0,0,-1],[-1,1,0,-1,0,0,0,1]];
 const Ji=[[0,-2,0,-2,-1,-3,0,-1],[-1,-5,0,-4,-2,-6,0,-2],[-2,-8,-1,-7,-3,-9,0,-3],[-2,-7,-1,-6,-3,-8,0,-3],[-2,-6,-1,-5,-3,-7,-1,-4],[-2,-5,-1,-4,-2,-4,-1,-3],[-1,-2,-1,-3,-1,-2,-1,-2],[-1,-4,-1,-4,-2,-5,0,-1]];
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),mv=(m,v)=>m.map(r=>dot(r,v));
 const T=m=>m[0].map((_,i)=>m.map(r=>r[i])),mm=(a,b)=>a.map(r=>T(b).map(s=>dot(r,s)));
 const I=H.map((r,i)=>r.map((_,j)=>+(i===j))),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ok(eq(mm(T(H),J),c.G)&&eq(mm(J,Ji),I)&&eq(mm(Ji,J),I),"actual metric chart");
 const prime=n=>{if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true};
 const maxPeriod=3**8;let p=maxPeriod+1;while(!prime(p))p+=maxPeriod;
 ok(p*p<Number.MAX_SAFE_INTEGER,"exact safe integer modular products");
 const mod=(x,n=p)=>((x%n)+n)%n;
 const pow=(x,n)=>{let r=1;x=mod(x);while(n){if(n%2)r=mod(r*x);x=mod(x*x);n=Math.floor(n/2)}return r};
 const primeFactors=n=>{let a=[];for(let k=2;k*k<=n;k++){if(n%k===0){a.push(k);while(n%k===0)n/=k}}if(n>1)a.push(n);return a};
 const factors=primeFactors(p-1);let generator=2;
 while(factors.some(d=>pow(generator,(p-1)/d)===1))generator++;
 const root=n=>{ok((p-1)%n===0,"root exists");return pow(generator,(p-1)/n)};
 const dims=n=>Array.from({length:8},(_,i)=>3**(i%2?Math.ceil(n/2):Math.floor(n/2)));
 const size=d=>d.reduce((a,b)=>a*b,1);
 const digits=(i,d)=>d.map(m=>{const a=i%m;i=Math.floor(i/m);return a});
 const index=(x,d)=>{let n=0,s=1;for(let i=0;i<8;i++){n+=mod(x[i],d[i])*s;s*=d[i]}return n};
 const exp=(k,x,d)=>{let N=d[1];return mod(k.reduce((a,v,i)=>a+mod(v,d[i])*mod(x[i],d[i])*(N/d[i]),0),N)};
 const phase=(k,x,d,sign=1)=>pow(root(d[1]),mod(sign*exp(k,x,d),d[1]));
 // Every axis is transformed independently, then the inverse uses
 // the opposite phase and per-axis inverse normalization.
 function axis(a,d,i,inverse){
  const m=d[i],s=size(d.slice(0,i)),b=new Array(a.length),w=root(m),r=inverse?pow(m,p-2):1;
  const table=Array.from({length:m},(_,k)=>Array.from({length:m},(_,j)=>pow(w,mod((inverse?1:-1)*j*k,m))));
  for(let base=0;base<a.length;base+=s*m)for(let offset=0;offset<s;offset++)for(let k=0;k<m;k++){
   let t=0;for(let j=0;j<m;j++)t=mod(t+table[k][j]*a[base+offset+j*s]);
   b[base+offset+k*s]=mod(r*t);
  }
  return b;
 }
 const transform=(a,d,inverse=false)=>{for(let i=0;i<8;i++)a=axis(a,d,i,inverse);return a};
 let inverseChecks=0,directChecks=0,orthogonalityChecks=0,conductorChecks=0,metricChecks=0,liftChecks=0;
 let dense=[];
 for(let n=0;n<=2;n++){
  const d=dims(n),N=size(d),a=Array.from({length:N},(_,i)=>mod((i*37+19)*(i%23-11))),f=transform(a,d),back=transform(f,d,true);
  for(let i=0;i<N;i++){ok(a[i]===back[i],"actual eight-axis inverse");inverseChecks++}
  const bins=n<=1?Array.from({length:N},(_,i)=>i):Array.from({length:24},(_,i)=>(i*271+17)%N);
  for(const i of bins){const k=digits(i,d);let t=0;for(let j=0;j<N;j++)t=mod(t+phase(k,digits(j,d),d,-1)*a[j]);ok(t===f[i],"direct vs separable");directChecks++}
  for(const i of bins){const k=digits(i,d);let t=0;for(let j=0;j<N;j++)t=mod(t+phase(k,digits(j,d),d));ok(t===(i===0?mod(N):0),"character orthogonality");orthogonalityChecks++}
  if(n){const old=dims(n-1),grown=d.map((v,i)=>v!==old[i]),expected=size(old);let count=0;
   for(let i=0;i<N;i++){const k=digits(i,d),condition=k.every((v,j)=>!grown[j]||v%3===0);
    const probes=k.every((v,j)=>{const x=Array(8).fill(0);x[j]=old[j];return phase(k,x,d)===1});
    ok(condition===probes,"exact coarse conductor via coordinate probes");conductorChecks++;if(condition)count++;
   }
   ok(count===expected,"exact old/primitive count");
  }
  dense.push({depth:n,points:N,directBins:bins.length});
 }
 // Arbitrary-depth normalized labels on the actual E8 metric
 // lattice; adjacent-level lift agrees on original lattice vectors.
 for(let n=0;n<=16;n++){
  const d=dims(n),N=d[1],w=root(N);
  ok(pow(w,N)===1&&(N===1||pow(w,N/3)!==1),"primitive scalar root");
  for(let a=0;a<64;a++){
   const k=d.map((m,i)=>mod(a*(19+i*7)+i*13+1,m)),x=Array.from({length:8},(_,i)=>(a*47+i*29)%113-56);
   const hx=mv(H,x),row=k.map((v,i)=>v*(N/d[i])),metricLabel=mv(Ji,row);
   ok(eq(mv(J,metricLabel),row)&&dot(metricLabel,mv(c.G,x))===dot(row,hx),"original metric label read");
   ok(pow(w,mod(dot(metricLabel,mv(c.G,x)),N))===phase(k,hx,d),"normalized original metric phase");metricChecks+=2;
   for(let i=0;i<8;i++){const y=hx.slice();y[i]+=d[i]*(a-31);
    ok(phase(k,y,d)===phase(k,hx,d),"actual rectangle phase descent");conductorChecks++}
   if(n<16){const next=dims(n+1),kl=k.map((v,i)=>v*(next[i]/d[i]));
    ok(phase(kl,hx,next)===phase(k,hx,d),"adjacent original level scalar lift");liftChecks++}
  }
 }
 return {prime:p,generator,dense,inverseChecks,directChecks,orthogonalityChecks,conductorChecks,metricChecks,liftChecks};
}
const fs=require("fs");
if(require.main===module){
 const cox=require("./check_e8_coxeter_golden_phase_weld.cjs");
 console.log(JSON.stringify(audit(fs.readFileSync("scripts/exceptional_e8_centralizer_transport.py","utf8"),cox.audit),null,2));
}
module.exports={audit};

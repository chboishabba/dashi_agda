'use strict';
// Finite-field Hankel minimization of an explicitly supplied weighted automaton.
// Classical Fliess/Hankel realization; CSLib Frontier Rep/Hankel at 39bf4f39;
// DASHI contextual completeness and boundary phase history application.
// Exact small prime field reference; no general series oracle or native kernel claim.
function minimize(F,p){
 // Small prime fields, exact integer arithmetic. A field-operation reference,
 // not a bit-cost or black-box rank-discovery theorem.
 const mod=x=>((x%p)+p)%p, inv=x=>{for(let i=1;i<p;i++)if(mod(x*i)===1)return i;throw Error('nonunit')};
 const dot=(x,y)=>x.reduce((s,v,i)=>mod(s+v*y[i]),0), mv=(M,v)=>M.map(r=>dot(r,v)), vm=(v,M)=>M[0]?.map((_,i)=>dot(v,M.map(r=>r[i])))??[];
 function coords(B,v){
  let m=B.length,n=v.length,A=Array.from({length:n},(_,i)=>[...B.map(b=>mod(b[i])),mod(v[i])]),r=0;
  for(let j=0;j<m;j++){
   let k=A.findIndex((a,i)=>i>=r&&a[j]!==0);if(k<0)throw Error('dependent basis');
   [A[r],A[k]]=[A[k],A[r]];let a=inv(A[r][j]);A[r]=A[r].map(x=>mod(x*a));
   for(let i=0;i<n;i++)if(i!==r){let t=A[i][j];A[i]=A[i].map((x,l)=>mod(x-t*A[r][l]))}r++;
  }
  if(A.slice(r).some(a=>a[m]!==0))return null;
  return A.slice(0,r).map(a=>a[m])
 }
 function close(seed,step){
  let B=[],words=[];if(coords(B,seed)===null){B.push(seed);words.push([])}
  for(let i=0;i<B.length;i++)for(let a=0;a<F.mu.length;a++){let v=step(B[i],a);if(coords(B,v)===null){B.push(v);words.push([...words[i],a])}}
  return {B,words}
 }
 let U=close(F.lam,(r,a)=>vm(r,F.mu[a])),V=close(F.gam,(v,a)=>mv(F.mu[a],v));
 const obs=v=>U.B.map(u=>dot(u,v));let B=[],raw=[];
 for(const v of V.B){let z=obs(v);if(coords(B,z)===null){B.push(z);raw.push(v)}}
 const n=B.length,need=(v)=>{let c=coords(B,obs(v));if(c===null)throw Error('not closed');return c};
 const gamma=need(F.gam),lam=raw.map(v=>dot(F.lam,v));
 const mu=F.mu.map(M=>{let columns=raw.map(v=>need(mv(M,v)));return Array.from({length:n},(_,i)=>columns.map(c=>c[i]))});
 // Independent closure checks: every original reachable generator and letter
 // commutes with quotient; exact output on each generator.
 const combine=(v,B,i)=>dot(v,B.map(b=>b[i]));
 for(const v of V.B){
  const c=need(v);if(dot(lam,c)!==dot(F.lam,v))throw Error('output mismatch');
  for(let a=0;a<mu.length;a++){
   const x=need(mv(F.mu[a],v)),y=mv(mu[a],c);if(x.some((z,i)=>z!==y[i]))throw Error('transition mismatch');
  }
 }
 return {lam,mu,gam:gamma,rank:n,reachable:V.B.length,observable:U.B.length}
}

function campaign(minimize){
 const ck=(p,m)=>{if(!p)throw Error(m)};
 function value(F,w,p){let v=F.gam.slice();for(let k=w.length-1;k>=0;k--)v=F.mu[w[k]].map(r=>r.reduce((s,x,i)=>((s+x*v[i])%p+p)%p,0));return F.lam.reduce((s,x,i)=>((s+x*v[i])%p+p)%p,0)}
 let seed=66001,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n,models=0,words=0,reduced=0,phaseChecks=0,zero=0;
 for(const p of [2,3,5,7])for(let t=0;t<40;t++){
  const n=1+rnd(7),v=()=>Array.from({length:n},()=>rnd(p)),F={lam:v(),gam:v(),mu:[Array.from({length:n},v),Array.from({length:n},v)]};
  if(t%5===0)F.gam.fill(0);
  const G=minimize(F,p);ck(G.rank<=n,'rank');reduced+=Number(G.rank<n);zero+=Number(G.rank===0);models++;
  for(let l=0;l<=5;l++)for(let j=0;j<2**l;j++){let w=Array.from({length:l},(_,i)=>(j>>i)&1);ck(value(F,w,p)===value(G,w,p),'word equivalence');words++}
 }
 for(const p of [2,3,5,7]){
  const F={lam:[1,0,0],gam:[1,0,0],mu:[0,1,2].map(a=>Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>Number(j===(i+a)%3))))};
  const G=minimize(F,p);ck(G.rank===3,'phase rank, including characteristic 3');
  for(let n=0;n<=6;n++)for(let j=0;j<3**n;j++){let w=Array.from({length:n},(_,i)=>Math.floor(j/3**i)%3);ck(value(G,w,p)===Number(w.reduce((a,b)=>a+b,0)%3===0),'phase series');phaseChecks++}
 }
 return {models,words,reduced,zero,phaseChecks};
}
module.exports={minimize,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(minimize)));

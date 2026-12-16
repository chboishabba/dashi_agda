"use strict";
// Exact-cover -> one-deficit positive exchange, connected dummy switch.
// Polynomial reduction; not a separation of P and NP.
function switchEngine(){
 const ck=(v,m)=>{if(!v)throw Error(m)};
 function build(C,n){
  ck(Number.isInteger(n)&&n>0&&n%3===0,"source rows");
  ck(C.every(c=>c.length===3&&new Set(c).size===3&&c.every(r=>Number.isInteger(r)&&r>=0&&r<n)),"source incidence");
  const k=n/3,v=2*k+1,edges=[];
  for(let i=0;i<2*k;i++)edges.push([i,i+1]);
  for(let i=0;i<k;i++)edges.push([2*i,2*i+1]);
  ck(edges.length===n,"edge count");
  const M=C.map(c=>c.slice()),X=[],B=[],dummy=Array.from({length:v},()=>[]);
  for(let r=0;r<n;r++){
   const a=n+2*r,b=a+1;X.push(M.length);M.push([r,a,b]);dummy[edges[r][0]].push(a);dummy[edges[r][1]].push(b);
  }
  const holes=[3*n,3*n+1,3*n+2];let h=0;
  for(const a of dummy){while(a.length<3)a.push(holes[h++]);ck(a.length===3,"switch degree");B.push(M.length);M.push(a);}
  ck(h===3,"holes");
  return {C:M,n:3*n+3,X,B,holes,edges,sourceColumns:C.length,sourceRows:n};
 }
 function cover(C,n,W){
  if(!Array.isArray(W)||W.length!==n/3||new Set(W).size!==W.length||W.some(j=>!Number.isInteger(j)||j<0||j>=C.length))return false;
  const a=Array(n).fill(0);for(const j of W)for(const r of C[j])a[r]++;
  return a.every(v=>v===1);
 }
 function lift(C,n,W){const s=build(C,n);ck(cover(C,n,W),"source witness");const z=W.concat(s.B);ck(cover(s.C,s.n,z),"lift");return z;}
 function lower(C,n,W){
  const s=build(C,n);ck(cover(s.C,s.n,W),"endpoint witness");
  const J=new Set(W);ck(s.B.every(j=>J.has(j))&&s.X.every(j=>!J.has(j)),"switch propagation");
  const z=W.filter(j=>j<C.length);ck(cover(C,n,z),"source projection");
  return z;
 }
 // Independently inspect actual dummy-row incidence, not the construction's
 // intended graph. Every connected switch block must be selected.
 function audit(C,n,s){
  const N=s.n,post=Array.from({length:N},()=>[]);for(let j=0;j<s.C.length;j++)for(const r of s.C[j])post[r].push(j);
  const inc=new Set(s.X),sw=new Set(s.B),seen=new Set(),Q=[];
  ck(s.X.length===N/3-1&&new Set(s.X.flatMap(j=>s.C[j])).size===N-3,"incumbent");
  ck(s.C.slice(0,C.length).every((a,j)=>JSON.stringify(a)===JSON.stringify(C[j])),"original source");
  for(let r=0;r<n;r++)ck(post[r].filter(j=>inc.has(j)).length===1&&post[r].every(j=>inc.has(j)||j<C.length),"original row");
  for(let r=n;r<3*n;r++)ck(post[r].length===2&&post[r].some(j=>inc.has(j))&&post[r].some(j=>sw.has(j)),"dummy two payer");
  for(let r=3*n;r<N;r++){ck(post[r].length===1&&sw.has(post[r][0]),"hole forced");if(!seen.has(post[r][0])){seen.add(post[r][0]);Q.push(post[r][0]);}}
  for(let i=0;i<Q.length;i++)for(const r of s.C[Q[i]])if(r>=n&&r<3*n){
   for(const j of post[r])if(!seen.has(j)){seen.add(j);Q.push(j);}
  }
  ck(s.X.concat(s.B).every(j=>seen.has(j)),"connected switch");
  return {sourceRows:n,sourceColumns:C.length,rows:N,columns:s.C.length,incumbent:s.X.length,requiredIntroduced:N/3,forcedSwitch:s.B.length,connected:seen.size};
 }
 function controls(){
  let seed=3697,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};const T={sources:0,sourceSubsets:0,endpointSubsets:0,lifts:0,lowers:0,audits:0,large:[]};
  for(let t=0;t<150;t++){
   const n=t%3?3:6,m=1+rnd(5),C=Array.from({length:m},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});
   if(t%4===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);
   const s=build(C,n);audit(C,n,s);T.audits++;
   const W=[],V=[];
   for(let b=0;b<2**C.length;b++){T.sourceSubsets++;const a=C.map((_,j)=>j).filter(j=>b>>j&1);if(cover(C,n,a)){W.push(a.join(","));const z=lift(C,n,a);ck(cover(s.C,s.n,z),"lift replay");T.lifts++;}}
   for(let b=0;b<2**s.C.length;b++){T.endpointSubsets++;const a=s.C.map((_,j)=>j).filter(j=>b>>j&1);if(cover(s.C,s.n,a)){ck(a.every(j=>!s.X.includes(j)),"all incumbent released");V.push(lower(C,n,a).join(","));T.lowers++;}}
   ck(JSON.stringify(W.sort())===JSON.stringify(V.sort()),"bijection");T.sources++;
  }
  for(const n of [12,48,192,768]){
   const C=Array.from({length:n/3},(_,j)=>[3*j,3*j+1,3*j+2]),s=build(C,n);const a=audit(C,n,s);const W=lift(C,n,C.map((_,j)=>j));ck(lower(C,n,W).length===n/3,"large");T.large.push(a);
  }
  return T;
 }
 return {build,cover,lift,lower,audit,controls};
}
module.exports=switchEngine();
if(require.main===module)console.log(JSON.stringify(module.exports.controls()));

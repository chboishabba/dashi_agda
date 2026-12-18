'use strict';
// Actual common orthogonal quotient, classical Chevalley-Warning.
function campaign(Q){
 const ck=(b,m)=>{if(!b)throw Error(m)},mod=x=>(x%3+3)%3;
 const caps={work:2e8,cells:2e7,coarse:6,isotropicSearch:5};
 const ev=(f,x)=>mod(f.c+f.l.reduce((s,[i,a])=>s+a*x[i],0)+f.q.reduce((s,[i,j,a])=>s+a*x[i]*x[j],0));
 const C={cases:0,points:0,witness:0,empty:0,extensions:0,probes:0,guaranteeChecks:0,productive:0,capRefused:0,family:[]};
 let seed=36926;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 for(let n=1;n<=6;n++)for(let t=0;t<48;t++){
  const m=1+rnd(2),F=Array.from({length:m},()=>{const q=[],l=[];for(let i=0;i<n;i++){if(rnd(2))l.push([i,rnd(3)-1]);for(let j=i;j<n;j++)if(rnd(2))q.push([i,j,rnd(3)-1])}return {c:rnd(3)-1,l,q}});
  let yes=false;for(let x=0;x<3**n;x++){const a=Array.from({length:n},(_,i)=>Math.floor(x/3**i)%3);C.points++;if(F.every(f=>ev(f,a)===0))yes=true}
  const p=Q.quadraticAcquire(n,F,caps);ck(p.status===(yes?'WITNESS':'EMPTY'),'original oracle');if(yes)ck(F.every(f=>ev(f,p.word)===0),'source witness');
  ck(p.fibre>=Math.max(0,Math.ceil((n-2*m)/(m+1))),'Chevalley Warning guarantee');C.guaranteeChecks++;
  const old=Q.quadraticAcquire(n,F,{...caps,coarse:Math.max(0,p.coarse),isotropicSearch:0});
  if(old.status==='UNKNOWN')C.productive++;
  C.cases++;C[yes?'witness':'empty']++;C.extensions+=p.isotropicExtensions;C.probes+=p.isotropicProbes;
 }
 for(const n of [6,8,10,12]){
  const F=[{c:-1,l:[],q:Array.from({length:n},(_,i)=>[i,i,1])}];
  const p=Q.quadraticAcquire(n,F,{...caps,coarse:Math.ceil(n/2)+1,isotropicSearch:3});
  const o=Q.quadraticAcquire(n,F,{...caps,coarse:Math.ceil(n/2)+1,isotropicSearch:0});
  ck(o.status==='UNKNOWN'&&p.status==='WITNESS'&&F.every(f=>ev(f,p.word)===0),'dense isotropic acquisition');
  C.family.push({n,old:o.coarse,new:p.coarse,fibre:p.fibre,work:p.work,probes:p.isotropicProbes});
  ck(Q.quadraticAcquire(n,F,{...caps,work:0}).status==='UNKNOWN','cap');C.capRefused++;
 }
 return C
}
module.exports={campaign};if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_simultaneous_quadratic_fibre_20261208.js'))));

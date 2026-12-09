'use strict';
// Actual mixed/row-span/isotropic/Gauss composition, exact original oracle.
function campaign(P,K,Q,R){
 const mod=x=>(x%3+3)%3,ck=(b,m)=>{if(!b)throw Error(m)};
 const caps={work:200000000,cells:20000000,coarse:6,width:12,isotropicSearch:5,gaussEquations:3};
 const ev=(f,x)=>mod(f.c+f.l.reduce((s,[i,a])=>s+a*x[i],0)+f.q.reduce((s,[i,j,a])=>s+a*x[i]*x[j],0));
 let seed=369270;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 const C={cases:0,points:0,witness:0,empty:0,gaussWitness:0,fallbackWitness:0,family:[],cap:0};
 for(let n=0;n<=6;n++)for(let t=0;t<48;t++){
  let F=Array.from({length:rnd(6)},()=>{let q=[],l=[];for(let i=0;i<n;i++){if(rnd(2))l.push([i,rnd(3)-1]);for(let j=i;j<n;j++)if(rnd(3)===0)q.push([i,j,rnd(3)-1])}return {c:rnd(3)-1,l,q}});
  let N=0;for(let x=0;x<3**n;x++){const a=Array.from({length:n},(_,i)=>Math.floor(x/3**i)%3);C.points++;N+=Number(F.every(f=>ev(f,a)===0))}
  const p=R.rowSpanAcquire(n,F,caps,P,K,Q);ck(p.status===(N?'WITNESS':'EMPTY'),'source decision');
  if(N){ck(F.every(f=>ev(f,p.word)===0),'original replay');if(p.gaussSolutions!==undefined){ck(BigInt(p.gaussSolutions)===BigInt(N),'affine bijection count');C.gaussWitness++}else C.fallbackWitness++}
  C.cases++;C[N?'witness':'empty']++
 }
 for(let n of [12,24,48]){const q=Array.from({length:n},(_,i)=>[i,i,1]),F=[{c:-1,l:[],q}];
  const p=R.rowSpanAcquire(n,F,{...caps,coarse:0},P,K,Q);ck(p.status==='WITNESS'&&p.gaussSolutions!==undefined&&F.every(f=>ev(f,p.word)===0),'dense original');
  C.family.push({n,solutions:p.gaussSolutions,work:p.work});
 }
 ck(R.rowSpanAcquire(2,[{c:-1,l:[],q:[[0,0,1],[1,1,1]]}],{...caps,work:0},P,K,Q).status==='UNKNOWN','cap');C.cap++;
 return C
}
module.exports={campaign};if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_projective_column_witness_20261208.js'),require('./check_pnp_f3_functional_motif_20261208.js'),require('./check_pnp_simultaneous_quadratic_fibre_20261208.js'),require('./check_pnp_quadratic_row_span_20261208.js'))));

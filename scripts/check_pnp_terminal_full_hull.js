// Exact majority lift of ordered nonempty <=3-CNF to full-hull CNF.
// Classical Boolean substitution; not a lower bound on the original task.
const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m)=>{if(!x)throw Error(m||'majority lift')};
function liftSource(n,F){
 const pair=(l,p)=>{let a=3*(Math.abs(l)-1)+1,b=l>0?1:-1;return [[a,a+1],[a,a+2],[a+1,a+2]][p].map(i=>b*i)};
 let H=[];for(let c of F){
  ck(c.length>0&&c.length<=3&&c.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n));
  let [a,b,d]=[...c,...seq(3-c.length).map(()=>c.at(-1))];
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++)H.push([...pair(a,i),...pair(b,j),...pair(d,k)]);
 }
 return {n:3*n,F:H};
}
function pull(n,y){let x=0n;for(let i=0;i<n;i++){let v=(y>>BigInt(3*i))&7n;if(v===3n||v===5n||v===6n||v===7n)x|=1n<<BigInt(i)}return x}
function lift(n,x){let y=0n;for(let i=0;i<n;i++)if(x>>BigInt(i)&1n)y|=7n<<BigInt(3*i);return y}
function campaign(Mix){
 let seed=3601,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)},cases=0,words=0,points=0,inhabited=0,random=0,rows=[];
 for(let n=1;n<=4;n++)for(let t=0;t<24;t++){
  let F=seq(rnd(7)).map(()=>seq(1+rnd(3)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));
  let H=liftSource(n,F);let sat=false;
  for(let y=0n;y<1n<<BigInt(H.n);y++){
   let a=Mix.valid(H.F,y),b=Mix.valid(F,pull(n,y));ck(a===b,'literal source equivalence');words++;sat||=a
  }
  if(sat)inhabited++;
  for(let x=0n;x<1n<<BigInt(n);x++)if(Mix.valid(F,x)){
   let y=lift(n,x);ck(Mix.valid(H.F,y)&&pull(n,y)===x);points++;
   for(let i=0;i<H.n;i++){let z=y^(1n<<BigInt(i));ck(Mix.valid(H.F,z)&&pull(n,z)===x,'full neighbourhood');points++}
  }
  cases++;
 }
 // Test actual existing watched recovery and original witness reopening.
 for(let n=3;n<=8;n++)for(let t=0;t<4;t++){
  let plant=BigInt(rnd(1<<n)),F=seq(3*n).map(()=>{let c=seq(3).map(()=> (rnd(2)?1:-1)*(1+rnd(n)));if(!Mix.valid([c],plant))c[0]=-c[0];return c});
  let H=liftSource(n,F),B=new Mix.Work(2000000);
  let z=Mix.unitGeometrySolve(H.n,H.F,B.left,'watched');B.pay(z.work);
  if(z.status==='WITNESS'){let y=BigInt(z.witness);ck(Mix.valid(H.F,y)&&Mix.valid(F,pull(n,y)));random++}
  else ck(z.status==='UNKNOWN','planted source cannot be empty');
  rows.push({n,variables:H.n,clauses:H.F.length,status:z.status,work:z.work});
 }
 return {cases,words,points,inhabited,watchedWitnesses:random,watchedCases:rows.length,rows}
}

 // Section38: guard the actual majority-lifted source by a new
 // majority switch. Seed 001 (low bit set) violates exactly one pin.
function oneDebtSource(n,F){
 const H=liftSource(n,F),a=H.n+1,b=a+1,c=a+2,P=[[a,b],[a,c],[b,c]];
 return {n:H.n+3,F:[...P,...H.F.flatMap(d=>P.map(p=>[...p.map(v=>-v),...d]))],
   seed:1n<<BigInt(H.n),pin:P};
}
function oneDebtCampaign(Mix){
 let cases=0,words=0,neighbourhood=0,seeds=0,seed=3801;
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)};
 for(let n=1;n<=3;n++)for(let t=0;t<24;t++){
  const F=seq(rnd(6)).map(()=>seq(1+rnd(3)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));
  const H=oneDebtSource(n,F);
  ck(H.F.filter(c=>!Mix.valid([c],H.seed)).length===1,'exactly one original clause occurrence');
  seeds++;
  for(let y=0n;y<(1n<<BigInt(H.n));y++){
   const a=Mix.valid(H.F,y),x=pull(n,y),z=pull(n+1,y)>>BigInt(n)&1n;
   ck(a===(z===1n&&Mix.valid(F,x)),'one-debt original pullback');words++;
  }
  for(let x=0n;x<(1n<<BigInt(n));x++)if(Mix.valid(F,x)){
   const y=lift(n,x)|(7n<<BigInt(3*n));ck(Mix.valid(H.F,y));neighbourhood++;
   for(let i=0;i<H.n;i++){
    const q=y^(1n<<BigInt(i));ck(Mix.valid(H.F,q)&&pull(n,q)===x,'full hull at zero defect');neighbourhood++;
   }
  }
  cases++;
 }
 return {cases,words,neighbourhood,seeds};
}

function globalAcquisitionCampaign(Mix){
 let seed=4101,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},counts={},rows=[],sum={};
 for(let n=2;n<=5;n++)for(let t=0;t<8;t++){
  let F=seq(3*n).map(()=>seq(3).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),truth=seq(1<<n).some(i=>Mix.valid(F,BigInt(i))),z=oneDebtSource(n,F);
  ck(z.F.filter(c=>!Mix.valid([c],z.seed)).length===1);
  for(let mode of ['watched','global-acquire']){
   let q=Mix.unitGeometrySolve(z.n,z.F,5000000,mode);
   if(q.status==='WITNESS')ck(truth&&Mix.valid(z.F,BigInt(q.witness))&&Mix.valid(F,pull(n,BigInt(q.witness))),'original recovery');
   else if(q.status==='EMPTY')ck(!truth&&Mix.verifyUnit(z.n,z.F,q.receipt,new Mix.Work(5000000)),'original empty replay');
   ck(q.work<=5000000);
   counts[mode]??={WITNESS:0,EMPTY:0,UNKNOWN:0};counts[mode][q.status]++;sum[mode]=(sum[mode]??0)+q.work;
   rows.push({n,t,mode,truth,status:q.status,work:q.work,attempts:q.attempts})
  }
 }
 return {counts,sum,rows};
}

 // Redundant selector guards couple every nonempty original autarky
 // to an actual witness, but do not change the full-hull language.
function guardedAutarkySource(n,F,dense=false){
 let H=oneDebtSource(n,F),m=3*n,extra=[];
 for(let p of H.pin){
  for(let i=1;i<=m;i++)for(let l of [i,-i])extra.push([...p,l]);
  if(dense)for(let i=1;i<=m;i++)for(let j=i+1;j<=m;j++)for(let u of [i,-i])for(let v of [j,-j])extra.push([...p,u,v]);
 }
 return {...H,F:H.F.concat(extra),base:H.F,extra:extra.length}
}
function guardedAutarkyCampaign(Mix){
 let cases=0,words=0,autarkies=0,nonempty=0,neighbourhood=0,rows=[],counts={},sum={},seed=4303;
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)};
 for(let n=1;n<=2;n++)for(let t=0;t<8;t++){
  let F=seq(1+rnd(4)).map(()=>seq(1+rnd(3)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),H=guardedAutarkySource(n,F,true);
  for(let y=0n;y<1n<<BigInt(H.n);y++){
   ck(Mix.valid(H.F,y)===Mix.valid(H.base,y),'redundant guard semantic equivalence');words++;
   let A=Mix.orientedAutarky(H.n,H.F,y,new Mix.Work(1000000));autarkies++;
   if(A.fixed.length){
    let x=0n;for(let [i,b] of A.fixed)if(b)x|=1n<<BigInt(i);
    ck(Mix.valid(F,pull(n,x)),'autarky yields literal original witness');nonempty++;
   }
  }
  for(let x=0n;x<1n<<BigInt(n);x++)if(Mix.valid(F,x)){
   let y=lift(n,x)|(7n<<BigInt(3*n));for(let i=-1;i<H.n;i++){let z=i<0?y:y^(1n<<BigInt(i));ck(Mix.valid(H.F,z));neighbourhood++}
  }
  cases++
 }
 for(let n of [4,5,6])for(let t=0;t<2;t++){
  let plant=BigInt(rnd(1<<n)),F=seq(3*n).map(()=>{let ids=[];while(ids.length<3){let i=1+rnd(n);if(!ids.includes(i))ids.push(i)}
   let c=ids.map(i=>rnd(2)?i:-i);if(!Mix.valid([c],plant))c[0]=-c[0];return c});
  let H=guardedAutarkySource(n,F,true),B=new Mix.Work(100000000),G=Mix.subsumeSource(H.n,H.F,B);
  let z=Mix.noGrowthProject(H.n,H.F,new Mix.Work(100000000),true);
  ck(z.trace.length===0,'dense raw admission obstruction');
  for(let x of [0n,H.seed,lift(n,plant)|(7n<<BigInt(3*n))])ck(Mix.valid(G,x)===Mix.valid(H.F,x));
  let q=Mix.jointNormalize(H.n,H.F,new Mix.Work(100000000));
  let report={n,t,clauses:H.F.length,normalized:G.length,width:z.width,rawPivots:z.trace.length,normalizedResidual:q.F.length,terminal:q.terminal,arms:{}};rows.push(report);
  for(let mode of ['frontier-acquire','joint-acquire','quotient-joint']){
   let p=Mix.unitGeometrySolve(H.n,H.F,10000000,mode);
   ck(p.status!=='EMPTY','planted original source');if(p.status==='WITNESS')ck(Mix.valid(H.F,BigInt(p.witness))&&Mix.valid(F,pull(n,BigInt(p.witness))));
   report.arms[mode]={status:p.status,work:p.work,stats:p.stats,chart:p.chart};counts[mode]??={WITNESS:0,UNKNOWN:0};counts[mode][p.status]++;sum[mode]=(sum[mode]??0)+p.work
  }
 }
 return {cases,words,autarkies,nonempty,neighbourhood,rows,counts,sum}
}


function quotientGuardCampaign(Mix){
 let seed=43,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)},checks=0,cases=0;
 for(let n=1;n<=3;n++)for(let j=0;j<12;j++){
  let F=seq(1+rnd(5)).map(()=>seq(1+rnd(3)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),z=guardedAutarkySource(n,F,true),Q=Mix.majorityGuardQuotient(z.n,z.F,new Mix.Work(10000000));ck(Q);
  for(let x=0n;x<1n<<BigInt(n);x++){ck(Mix.valid(F,x)===Mix.valid(Q.F,x));checks++}
  let p=Mix.quotientJointSolve(z.n,z.F,10000000);
  if(p.status==='EMPTY')ck(Mix.verifyUnit(z.n,z.F,p.receipt,new Mix.Work(10000000)));
  else{ck(p.status==='WITNESS'&&Mix.valid(F,pull(n,BigInt(p.witness))))}cases++;
 }
 let q=guardedAutarkySource(2,[[1,2]],false);q.F.push([1]);ck(Mix.majorityGuardQuotient(q.n,q.F,new Mix.Work(10000000))===null,'nonconstant fibre rejected');
 return {checks,cases}
}

module.exports={quotientGuardCampaign,guardedAutarkySource,guardedAutarkyCampaign,liftSource,pull,lift,campaign,oneDebtSource,oneDebtCampaign,globalAcquisitionCampaign};
if(require.main===module){const Mix=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(process.argv[2]==='--quotient-guard'?quotientGuardCampaign(Mix):process.argv[2]==='--guarded-autarky'?guardedAutarkyCampaign(Mix):process.argv[2]==='--global-acquisition'?globalAcquisitionCampaign(Mix):{majority:campaign(Mix),oneDebt:oneDebtCampaign(Mix)}))}

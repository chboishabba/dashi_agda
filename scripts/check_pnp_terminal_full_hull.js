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
module.exports={liftSource,pull,lift,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_mixed_source_certificate_20261129.js'))));

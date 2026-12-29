"use strict";
function campaign(E,Switch){
 const ck=(x,m)=>{if(!x)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i),bit=i=>1n<<BigInt(i),mask=a=>a.reduce((s,i)=>s|bit(i),0n);
 function binom(n,k){let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);return a;}
 function source(k){return range(k).flatMap(i=>range(k).map(j=>[2*i,2*i+1,2*k+j]));}
 function geometry(k,o){
  const p=new Set(),s=new Set(),paid=new Set();let cut=0;
  for(const r of o){paid.add(r);if(r<2*k)p.add(r>>1);else s.add(r-2*k);cut++;if(p.size+s.size===k/2)break;}
  const L=[...p],R=[...s],U=range(k).filter(i=>!p.has(i)),V=range(k).filter(i=>!s.has(i));
  ck(V.length>=2*L.length&&U.length>=2*R.length,"private options");
  const options=L.map((i,t)=>({left:i,right:[V[2*t],V[2*t+1]]})).concat(R.map((j,t)=>({right:j,left:[U[2*t],U[2*t+1]]})));
  return {cut,paid,L,R,options,side:source(k).map(a=>a.some(r=>paid.has(r))?0:1)};
 }
 function witness(k,g,b){
  const W=[],L=new Set(),R=new Set();
  for(let t=0;t<g.options.length;t++){
   const q=g.options[t],d=Number((b>>BigInt(t))&1n),i=Array.isArray(q.left)?q.left[d]:q.left,j=Array.isArray(q.right)?q.right[d]:q.right;
   ck(!L.has(i)&&!R.has(j),"disjoint cross option");L.add(i);R.add(j);W.push(k*i+j);
  }
  const a=range(k).filter(i=>!L.has(i)),c=range(k).filter(i=>!R.has(i));ck(a.length===c.length,"remaining balanced");
  for(let t=0;t<a.length;t++)W.push(k*a[t]+c[t]);return W;
 }
 function profile(k,o,full=false){
  const C=source(k),g=geometry(k,o),states=new Set(),K=mask(o.slice(g.cut)),count=1n<<BigInt(k/2),samples=full?range(Number(count)).map(BigInt):[0n,...range(k/2).map(bit),count-1n],seams=[];
  let zero=null;const independent=[];
  for(const b of new Set(samples)){
   const W=witness(k,g,b),rows=W.flatMap(j=>C[j]);ck(W.length===k&&new Set(rows).size===3*k&&Switch.cover(C,3*k,W),"full endpoint");
   const x=mask(W.filter(j=>g.side[j]===0).flatMap(j=>C[j])),y=mask(W.filter(j=>g.side[j]===1).flatMap(j=>C[j]));
   ck(!(x&y)&&(x|y)===((1n<<BigInt(3*k))-1n),"complement meet");
   const m=x&K;ck(!states.has(m),"different extendible seam");states.add(m);seams.push(m);
   if(b===0n)zero=m;else if((b&(b-1n))===0n)independent.push(m^zero);
  }
  let support=0n;for(const d of independent){ck(d!==0n&&!(d&support),"independent seam switches");support|=d;}
  // Every certified state has a distinct right completion; the restricted
  // compatibility matrix is equality on the paid future-row mask.
  let matrixChecks=0;if(full)for(let i=0;i<seams.length;i++)for(let j=0;j<seams.length;j++){const m=seams[i],right=K^seams[j];ck((!(m&right)&&(m|right)===K)===(i===j),"identity compatibility");matrixChecks++;}
  const lower=binom(k-g.R.length,g.L.length)*binom(k-g.L.length,g.R.length);
  ck(lower>=count,"combinatorial bound");
  const query=g.options.flatMap(q=>Array.isArray(q.left)?q.left.map(i=>[2*i,1]):q.right.map(j=>[2*k+j,1]));
  // Require both options of every private resource pair to be paid from
  // the right, leaving no cross options in these named choices. Other
  // resources may exist, so query status is not presupposed.
  const z=E.solve(C,3*k,g.side,query),v=E.replay(C,3*k,g.side,query,z);
  ck(z.status!=="UNKNOWN","implicit seam query");
  // Strict refusal: demand that every unprocessed token be paid by the
  // suffix; processed tokens can only match one another, impossible if
  // counts differ, but when equal an additional processed-left mismatch
  // supplies the strict contradiction via one forced side requirement.
  const badReq=[[o[0],1]],bad=E.solve(C,3*k,g.side,badReq),bv=E.replay(C,3*k,g.side,badReq,bad);
  ck(bad.status==="REFUSED","processed row cannot be paid by suffix");
  return {k,cut:g.cut,processedPairs:g.L.length,processedSingles:g.R.length,statesLower:count.toString(),crossStates:lower.toString(),samples:states.size,affineIndependent:independent.length,matrixChecks,query:{status:z.status,work:z.T.work,checks:v.checks},refusal:{status:bad.status,work:bad.T.work,checks:bv.checks}};
 }
 let seed=369911,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},orders=0,states=0,matrixChecks=0,profiles=[];
 for(const k of [2,4,8,12,16,32,64,128]){
  const runs=k<=12?32:3;let last;
  for(let t=0;t<runs;t++){
   const o=range(3*k);for(let i=o.length-1;i>0;i--){const j=rnd(i+1);[o[i],o[j]]=[o[j],o[i]];}
   if(t===0)o.sort((a,b)=>a-b);if(t===1)o.sort((a,b)=>b-a);
   const z=profile(k,o,k<=12);orders++;states+=z.samples;matrixChecks+=z.matrixChecks;last=z;
  }
  profiles.push(last);
 }
 // The existing one-deficit reduction forces all switches on, hence
 // preserves the exact original matching family after substitution.
 const k=8,C=source(k),sw=Switch.build(C,3*k),g=geometry(k,range(3*k)),W=witness(k,g,0n),lift=Switch.lift(C,3*k,W),lower=Switch.lower(C,3*k,lift);
 ck(Switch.cover(C,3*k,lower)&&sw.B.every(j=>lift.includes(j))&&sw.X.every(j=>!lift.includes(j)),"switch reduction");
 return {orders,states,matrixChecks,profiles,switchControl:{rows:sw.n,columns:sw.C.length,oneDeficit:sw.X.length,forcedSwitch:sw.B.length,sourceStatesLower:(1n<<BigInt(k/2)).toString()},scope:"All row orders have a cut with k/2 first-activated twin/single tokens. Explicit compatible states and identity submatrix lower bound, not a bound on implicit matching or general algorithms."};
}
module.exports={campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_bidi_implicit_matching_seam_20261215.js").engine(require("./check_pnp_bidi_implicit_hall_payment_20261215.js")),require("./check_pnp_bidi_one_deficit_switch_reduction_20261215.js"))));

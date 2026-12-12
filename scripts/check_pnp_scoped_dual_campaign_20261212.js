'use strict';
// Actual mode10 conditioning, original fixture and ingress owners.
function dualCampaign(S,L){
 const opts={maxRows:90,period:32,probes:2,retain:4,floor:true},root={maxRows:0,period:1,probes:1,retain:0,rootAfter:128};
 const replay=(P,z)=>{if(z.status!=="WITNESS")return;let seen=0n;for(let i=0;i<P.ids.length;i++)if(BigInt(z.witness)>>BigInt(i)&1n){if(seen&P.cols[i])throw Error("replay overlap");seen|=P.cols[i]}if(seen!==(1n<<BigInt(P.rows.length))-1n)throw Error("replay incomplete")};
 const dense=[],gauged=[];let seed=369172;const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 function short(z){return {status:z.status,work:z.work,nodes:z.nodes,admitted:z.dualAdmitted,calls:z.dualCalls,rootCalls:z.dualRootCalls,rootWitness:z.dualRootWitness,retained:z.dualRetained,prunes:z.dualPrunes,floor:z.dualFloorPrunes,hall:z.dualHall,cuts:z.dualCuts,updates:z.dualUpdates,witness:z.dualWitness,dualWork:z.dualWork}}
 for(const a of S.fixtureSources()){
  let {H,fixed,work}=S.normalize(a.n,a.F),P=L.pullExactOne(a.n,H,1e7);if(P.status!=="ADMITTED")throw Error("ingress");
  let baseline=S.sparseReopen(P,8e7,1590369,false,10),conditioned=S.sparseReopen(P,8e7,1590369,false,10,24,opts),portfolio=S.sparseReopen(P,8e7,1590369,false,10,24,root);
  for(const z of [baseline,conditioned,portfolio]){replay(P,z);if(z.status==="WITNESS"){let bits=0n;for(const [v,b] of fixed)if(b)bits|=1n<<BigInt(v-1);for(let i=0;i<P.ids.length;i++)if(BigInt(z.witness)>>BigInt(i)&1n)bits|=1n<<BigInt(P.ids[i]-1);if(!a.F.every(c=>c.some(l=>!!(bits>>BigInt(Math.abs(l)-1)&1n)===(l>0))))throw Error("CNF replay")}}
  dense.push({k:a.k,t:a.t,rows:P.rows.length,normalization:work,ingress:P.work,baseline:short(baseline),conditioned:short(conditioned),portfolio:short(portfolio)});
  if(!portfolio.dualAdmitted)continue;
  const k=P.rows.length/3;if(!Number.isInteger(k))throw Error("gauge partition");
  for(let gauge=0;gauge<2;gauge++){
   let perm=Array.from({length:3},(_,p)=>Array.from({length:k},(_,i)=>p*k+i));for(const q of perm)for(let i=q.length-1;i>0;i--){let j=rng(i+1);[q[i],q[j]]=[q[j],q[i]]}
   let rows=perm.flat().map(r=>P.rows[r]),cols=P.ids.map(v=>rows.reduce((b,r,i)=>r.includes(v)?b|1n<<BigInt(i):b,0n)),Q={...P,rows,cols};
   let b=S.sparseReopen(Q,8e7,1590369,false,10),z=S.sparseReopen(Q,8e7,1590369,false,10,24,root);
   for(const q of [b,z]){replay(Q,q);replay(P,q)}
   gauged.push({k:a.k,t:a.t,gauge,baseline:short(b),portfolio:short(z)});
  }
 }
 let small={cases:0,positive:0,negative:0,assignments:0,retained:0,prunes:0,floor:0,hall:0,cuts:0,caps:0};
 seed=369171;
 for(let t=0;t<500;t++){let k=2+rng(3),T=[];for(let a=0;a<k;a++)for(let b=0;b<k;b++)for(let c=0;c<k;c++)if(rng(5)===0&&T.length<12)T.push([a,k+b,2*k+c]);let V=T.length,R=3*k,cols=T.map(a=>a.reduce((x,r)=>x|1n<<BigInt(r),0n)),P={status:"ADMITTED",cols,ids:cols.map((_,i)=>i+1),rows:Array.from({length:R},(_,r)=>T.flatMap((a,i)=>a.includes(r)?[i+1]:[]))};let any=false;for(let x=0;x<2**V;x++){let seen=0n,ok=true;for(let i=0;i<V;i++)if(x>>i&1){if(seen&cols[i]){ok=false;break}seen|=cols[i]}if(ok&&seen===(1n<<BigInt(R))-1n)any=true;small.assignments++}
  let o={maxRows:1000,period:1,probes:3,retain:4,floor:true,audit:true},z=S.sparseReopen(P,8e7,1590369,true,10,24,o);if((z.status==="WITNESS")!==any)throw Error("small truth");replay(P,z);small.cases++;small[any?"positive":"negative"]++;small.retained+=z.dualRetained;small.prunes+=z.dualPrunes;small.floor+=z.dualFloorPrunes;small.hall+=z.dualHall;small.cuts+=z.dualCuts;if(any){let b=S.sparseReopen(P,z.work-1,1590369,true,10,24,o),q=S.sparseReopen(P,z.work,1590369,true,10,24,o);if(b.status==="WITNESS"||q.witness!==z.witness)throw Error("cap");small.caps++}
 }
 return {dense,gauged,small}
}
if(require.main===module)console.log(JSON.stringify(dualCampaign(require('./check_pnp_owner_partition_repair_20261210.js'),require('./check_pnp_ndim_boundary_fabric_20261210.js')),null,2));
module.exports={dualCampaign};

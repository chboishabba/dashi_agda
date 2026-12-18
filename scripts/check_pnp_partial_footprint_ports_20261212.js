'use strict';
// Actual partial-footprint port qualification; source IDs retained.
function partialPortCampaign(S,L){
 const ck=(v,m)=>{if(!v)throw Error(m)},mk=(R,T)=>({status:"ADMITTED",rows:Array.from({length:R},(_,r)=>T.flatMap((a,i)=>a.includes(r)?[i+1]:[])),ids:T.map((_,i)=>i+1),cols:T.map(a=>a.reduce((b,r)=>b|1n<<BigInt(r),0n))});
 const valid=(P,x)=>{let mask=0n;for(let i=0;i<P.cols.length;i++)if(x>>BigInt(i)&1n){if(mask&P.cols[i])return false;mask|=P.cols[i]}return mask===(1n<<BigInt(P.rows.length))-1n};
 const models=P=>{const out=[];for(let x=0n;x<1n<<BigInt(P.cols.length);x++)if(valid(P,x))out.push(x.toString());return out};
 const port={maxRows:1000,period:1,cap:1000000,split:true},arms=[{partial:true},{partial:true,width:3,maxRows:1000,equalPhase:true,memo:32},{port},{port:{...port,cap:1}}];
 let seed=369175;const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 const small={cases:0,positive:0,negative:0,assignments:0,comparisons:0,caps:0,portModels:0,portCases:0,dead:0,skip:0,drops:0,partialAudits:0,refusals:0};
 for(let t=0;t<600;t++){let R=1+rng(9),V=1+rng(11),T=Array.from({length:V},()=>{let x=1+rng((1<<R)-1);return Array.from({length:R},(_,i)=>i).filter(i=>x>>i&1)}),P=mk(R,T),orig=models(P),A=Array(V).fill(1),live=Array(R).fill(1),post=P.rows.map(a=>a.map(v=>v-1)),sup=T;
  small.assignments+=2**V;let q=S.phaseQuotient(P,A,live,post.map(a=>a.length),post,sup,()=>{});
  if(q.dead){ck(!orig.length,"false quotient dead");small.dead++}else if(q.skip)small.skip++;else{let out=[];for(let x of models(q.P)){let m=0n;for(let i=0;i<q.lift.length;i++)if(BigInt(x)>>BigInt(i)&1n)for(let v of q.lift[i])m|=1n<<BigInt(v);ck(valid(P,m),"bad lift");out.push(m.toString())}ck(out.sort().join()===orig.sort().join(),"not bijective");small.portModels+=out.length;small.portCases++}
  for(let o of arms){let z=S.sparseReopen(P,8e7,1590369,true,10,24,null,o);if(o.port)ck(z.portSearchMax<=o.port.cap,'local cap');ck((z.status==="WITNESS")===!!orig.length,"truth "+JSON.stringify({T,o,z}));if(z.status==="WITNESS"){ck(valid(P,BigInt(z.witness)),"original");let a=S.sparseReopen(P,z.work-1,1590369,true,10,24,null,o),b=S.sparseReopen(P,z.work,1590369,true,10,24,null,o);ck(a.status==="UNKNOWN"&&b.witness===z.witness,"cap");small.caps++}small.comparisons++;small.drops+=z.partialDrops;small.partialAudits+=z.partialAudit;small.refusals+=z.portRefused}
  small.cases++;small[orig.length?"positive":"negative"]++;
 }
 const structured=[];
 for(let g of [2,4,6,8,10,12])for(let positive of [false,true]){
  const k=3+2*g,T=[];
  for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)if((Number(a===0)+Number(b===0)+Number(c===0))%2===0)T.push([a,k+b,2*k+c]);
  if(positive)T.push([0,k,2*k]);
  for(let i=0;i<g;i++){let x=3+2*i,y=x+1;T.push([x,k+x,2*k+x],[x,k+x,2*k+y],[y,k+y,2*k+x],[y,k+y,2*k+y],[i%3,k+x,2*k+x],[i%3,k+x,2*k+y])}
  ck(new Set(T.map(a=>a.join())).size===T.length,"duplicates");
  let P=mk(3*k,T),base=S.sparseReopen(P,8e7,1590369,false,10),p=S.sparseReopen(P,8e7,1590369,false,10,24,null,{partial:true}),q=S.sparseReopen(P,8e7,1590369,false,10,24,null,{port:{...port,period:100000000}});
  for(let z of [base,p,q]){ck((z.status==="WITNESS")===positive,"structured truth");if(positive)ck(valid(P,BigInt(z.witness)),"structured lift");else ck(z.reason==="exhausted without published proof","structured exhaustive")}
  structured.push({g,positive,rows:3*k,cols:T.length,base:base.work,bnodes:base.nodes,partial:p.work,pnodes:p.nodes,port:q.work,qnodes:q.nodes,subNodes:q.portSubNodes,factors:q.portFactors,factorCalls:q.portFactorCalls,common:q.portCommon,drops:q.portRemoved})
 }
 const dense=[];for(let a of S.fixtureSources()){
  const {H,fixed}=S.normalize(a.n,a.F),P=L.pullExactOne(a.n,H,1e7),base=S.sparseReopen(P,8e7,1590369,false,10);
  let rows=[];for(let o of [{partial:true},{port:{maxRows:90,period:64,cap:100000,split:true}},{port:{maxRows:1000,period:100000000,cap:1000000,split:true}}]){
   let z=S.sparseReopen(P,8e7,1590369,false,10,24,null,o);if(o.port)ck(z.portSearchMax<=o.port.cap,'dense local cap');ck(z.status==="WITNESS","dense refusal");ck(valid(P,BigInt(z.witness)),"dense mask");
   let bits=0n;for(const [v,b] of fixed)if(b)bits|=1n<<BigInt(v-1);for(let i=0;i<P.ids.length;i++)if(BigInt(z.witness)>>BigInt(i)&1n)bits|=1n<<BigInt(P.ids[i]-1);ck(a.F.every(c=>c.some(l=>!!(bits>>BigInt(Math.abs(l)-1)&1n)===(l>0))),"CNF replay");
   rows.push({o,work:z.work,nodes:z.nodes,subNodes:z.portSubNodes,factors:z.portFactors,calls:z.portCalls,witness:z.portWitness,dead:z.portDead,drops:z.partialDrops,common:z.portCommon,maxSearch:z.portSearchMax,refused:z.portRefused})
  }dense.push({k:a.k,t:a.t,base:base.work,rows})
 }
 return {small,structured,dense}
}
function gatedCampaign(S,L){
 const opts={port:{maxRows:1000,period:100000000,cap:1000000,split:true,requireSplit:true}};
 const out=[];let seed=369176;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 for(const a of S.fixtureSources()){
  let {H,fixed}=S.normalize(a.n,a.F),P=L.pullExactOne(a.n,H,1e7);
  for(let g=0;g<3;g++){
   let Q=P;
   if(g){let perm=Array.from({length:P.rows.length},(_,i)=>i);for(let i=perm.length-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]]}let rows=perm.map(i=>P.rows[i]);Q={...P,rows,cols:P.ids.map(v=>rows.reduce((b,r,i)=>r.includes(v)?b|1n<<BigInt(i):b,0n))}}
   let b=S.sparseReopen(Q,8e7,1590369,false,10),z=S.sparseReopen(Q,8e7,1590369,false,10,24,null,opts);
   for(let x of [b,z]){if(x.status!=="WITNESS")throw Error("dense refusal");let bits=0n;for(const [v,c] of fixed)if(c)bits|=1n<<BigInt(v-1);for(let i=0;i<P.ids.length;i++)if(BigInt(x.witness)>>BigInt(i)&1n)bits|=1n<<BigInt(P.ids[i]-1);if(!a.F.every(c=>c.some(l=>!!(bits>>BigInt(Math.abs(l)-1)&1n)===(l>0))))throw Error("CNF")}
   if(z.portSearchMax>opts.port.cap)throw Error("cap");out.push({k:a.k,t:a.t,g,base:b.work,work:z.work,nodes:z.nodes,baseNodes:b.nodes,gate:z.portGateSkips,factors:z.portFactors,subNodes:z.portSubNodes,witness:z.portWitness,portWork:z.portWork});
  }
 }
 return out
}
if(require.main===module){const S=require('./check_pnp_owner_partition_repair_20261210.js'),L=require('./check_pnp_ndim_boundary_fabric_20261210.js');console.log(JSON.stringify({...partialPortCampaign(S,L),gated:gatedCampaign(S,L)},null,2))}
module.exports={partialPortCampaign,gatedCampaign};

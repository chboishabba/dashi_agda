'use strict';
// Actual mode10 phase comparison; original source IDs retained.
function phaseCampaign(S,L){
 const mk=(R,T)=>({status:"ADMITTED",rows:Array.from({length:R},(_,r)=>T.flatMap((a,i)=>a.includes(r)?[i+1]:[])),ids:T.map((_,i)=>i+1),cols:T.map(a=>a.reduce((b,r)=>b|1n<<BigInt(r),0n))});
 const check=(x,m)=>{if(!x)throw Error(m)}, replay=(P,z)=>{if(z.status!=="WITNESS")return;let seen=0n;for(let i=0;i<P.ids.length;i++)if(BigInt(z.witness)>>BigInt(i)&1n){check(!(seen&P.cols[i]),"overlap");seen|=P.cols[i]}check(seen===(1n<<BigInt(P.rows.length))-1n,"cover")};
 const arms=[{width:3,maxRows:1000},{memo:32768,equalPhase:true},{pressure:"none"},{pressure:"min"}];
 let seed=369174;const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let small={cases:0,positive:0,negative:0,assignments:0,comparisons:0,caps:0,eq:0,zero:0,folds:0,hits:0,prunes:0};
 for(let t=0;t<500;t++){
  let R=1+rng(9),V=1+rng(11),T=Array.from({length:V},()=>{let x=1+rng((1<<R)-1);return Array.from({length:R},(_,i)=>i).filter(i=>x>>i&1)}),P=mk(R,T),any=false;
  for(let x=0;x<2**V;x++){let seen=0n,ok=true;for(let i=0;i<V;i++)if(x>>i&1){if(seen&P.cols[i]){ok=false;break}seen|=P.cols[i]}if(ok&&seen===(1n<<BigInt(R))-1n)any=true;small.assignments++}
  for(let o of arms){let z=S.sparseReopen(P,8e7,1590369,true,10,24,null,o);check((z.status==="WITNESS")===any,"truth "+JSON.stringify({T,o,z,any}));replay(P,z);small.comparisons++;small.eq+=z.cancelEqual;small.zero+=z.cancelZero;small.folds+=z.equalPhase;small.hits+=z.quotientHits;small.prunes+=z.pressurePrunes;if(any){let a=S.sparseReopen(P,z.work-1,1590369,true,10,24,null,o),b=S.sparseReopen(P,z.work,1590369,true,10,24,null,o);check(a.status==="UNKNOWN"&&b.witness===z.witness,"cap");small.caps++}}
  small.cases++;small[any?"positive":"negative"]++;
 }
 const structured=[];
 for(let g of [2,4,6,8,10,12]){
  const k=g+2,T=[];
  for(let i=0;i<g;i++){const x=i+2;T.push([x,k+x,2*k+x],[x,k+x,2*k+x],[i%2,k+x,2*k+(i%2)])}
  for(let a=0;a<2;a++)for(let b=0;b<2;b++){let c=a^b;T.push([a,k+b,2*k+c],[a,k+b,2*k+c])}
  const P=mk(3*k,T);
  let base=S.sparseReopen(P,8e7,1590369,false,10),fold=S.sparseReopen(P,8e7,1590369,false,10,24,null,{equalPhase:true}),memo=S.sparseReopen(P,8e7,1590369,false,10,24,null,{memo:32768});
  check([base,fold,memo].every(z=>z.status==="UNKNOWN"),"impossible core");
  check(fold.reason==="exhausted without published proof"&&memo.reason==="exhausted without published proof","fold exhaustion");
  structured.push({g,rows:3*k,columns:T.length,base:base.work,baseNodes:base.nodes,baseReason:base.reason,fold:fold.work,foldNodes:fold.nodes,folds:fold.equalPhase,memo:memo.work,memoNodes:memo.nodes,hits:memo.quotientHits})
 }
 return {small,structured}
}
if(require.main===module)console.log(JSON.stringify(phaseCampaign(require('./check_pnp_owner_partition_repair_20261210.js'),require('./check_pnp_ndim_boundary_fabric_20261210.js')),null,2));
module.exports={phaseCampaign};

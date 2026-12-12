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
function distinctPhaseCampaign(S){
 const out=[];for(let g of [2,4,6,8,10,12]){
  const k=3+2*g,T=[];
  // Odd total of special row payments, every core triple has even parity.
  for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)if((Number(a===0)+Number(b===0)+Number(c===0))%2===0)T.push([a,k+b,2*k+c]);
  for(let i=0;i<g;i++){let x=3+2*i,y=x+1;T.push([x,k+x,2*k+x],[y,k+y,2*k+y],[x,k+y,2*k+y],[y,k+x,2*k+x],[i%3,k+x,2*k+(i%3)])}
  if(new Set(T.map(t=>t.join())).size!==T.length)throw Error("duplicate columns");
  const R=3*k,P={status:"ADMITTED",rows:Array.from({length:R},(_,r)=>T.flatMap((a,i)=>a.includes(r)?[i+1]:[])),ids:T.map((_,i)=>i+1),cols:T.map(a=>a.reduce((b,r)=>b|1n<<BigInt(r),0n))};
  const base=S.sparseReopen(P,8e7,1590369,false,10),fold=S.sparseReopen(P,8e7,1590369,false,10,24,null,{equalPhase:true}),memo=S.sparseReopen(P,8e7,1590369,false,10,24,null,{memo:32768});
  if([base,fold,memo].some(z=>z.status!=="UNKNOWN")||fold.reason!=="exhausted without published proof"||memo.reason!=="exhausted without published proof")throw Error("parity family");
  out.push({g,rows:R,columns:T.length,base:base.work,baseNodes:base.nodes,baseReason:base.reason,fold:fold.work,foldNodes:fold.nodes,folds:fold.equalPhase,memo:memo.work,memoNodes:memo.nodes,hits:memo.quotientHits});
 }return out
}
function canonicalAudit(S,L){
 function canonical(P){
  let work=0;const rows=P.rows.map(a=>{work+=a.length;return a.slice().sort((x,y)=>{work++;return x-y})});
  rows.sort((a,b)=>{work++;for(let i=0;i<Math.min(a.length,b.length);i++){work++;if(a[i]!==b[i])return a[i]-b[i]}return a.length-b.length});
  const ix=new Map(P.ids.map((v,i)=>[v,i])),cols=P.ids.map(()=>0n),W=1+Math.ceil((rows.length+cols.length)/32);work+=P.ids.length;
  for(let r=0;r<rows.length;r++)for(const v of rows[r]){work+=W;cols[ix.get(v)]|=1n<<BigInt(r)}
  return {P:{...P,rows,cols},work};
 }
 let seed=369173;const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let out=[];
 for(const a of S.fixtureSources()){
  let {H,fixed}=S.normalize(a.n,a.F),P=L.pullExactOne(a.n,H,1e7),c=canonical(P),z=S.sparseReopen(c.P,8e7-c.work,1590369,false,10);
  const modes=[null,{pressure:"min"},{pressure:"none"},{width:3,maxRows:1000},{memo:32768,equalPhase:true}];let rows=[];
  function replay(y){if(y.status!=="WITNESS")throw Error("dense refusal");let bits=0n;for(const [v,b] of fixed)if(b)bits|=1n<<BigInt(v-1);for(let i=0;i<P.ids.length;i++)if(BigInt(y.witness)>>BigInt(i)&1n)bits|=1n<<BigInt(P.ids[i]-1);if(!a.F.every(c=>c.some(l=>!!(bits>>BigInt(Math.abs(l)-1)&1n)===(l>0))))throw Error("original CNF")}
  for(let g=0;g<3;g++){
   let Q=P;if(g){let p=Array.from({length:P.rows.length},(_,i)=>i);for(let i=p.length-1;i>0;i--){let j=rng(i+1);[p[i],p[j]]=[p[j],p[i]]}let rows=p.map(i=>P.rows[i]),cols=P.ids.map(v=>rows.reduce((m,r,i)=>r.includes(v)?m|1n<<BigInt(i):m,0n));Q={...P,rows,cols}}
   const C=canonical(Q);if(JSON.stringify(C.P.rows)!==JSON.stringify(c.P.rows))throw Error("canonical");
   let result=[];for(const o of modes){let y=S.sparseReopen(Q,8e7,1590369,false,10,24,null,o);replay(y);result.push({o,work:y.work,nodes:y.nodes,prunes:y.pressurePrunes,hits:y.quotientHits,folds:y.equalPhase,eq:y.cancelEqual,zero:y.cancelZero});}
   let y=S.sparseReopen(C.P,8e7-C.work,1590369,false,10);replay(y);if(y.status!==z.status||y.witness!==z.witness||y.work!==z.work||y.nodes!==z.nodes)throw Error("invariant");
   rows.push({g,result,canonical:y.work+C.work,canonicalSolver:y.work,canonicalNodes:y.nodes})
  }out.push({k:a.k,t:a.t,rows})
 }return out
}
if(require.main===module){const S=require('./check_pnp_owner_partition_repair_20261210.js'),L=require('./check_pnp_ndim_boundary_fabric_20261210.js');console.log(JSON.stringify({...phaseCampaign(S,L),distinct:distinctPhaseCampaign(S),canonical:canonicalAudit(S,L)},null,2))}
module.exports={phaseCampaign,distinctPhaseCampaign,canonicalAudit};

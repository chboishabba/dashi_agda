// Collective semistability on public mathematical root-lattice fixtures.
// Classical reflection irreducibility and canonical-filtration invariance.
// Reuses original exact reducer, coordinate SCCs, Gram determinants and HNF.
"use strict";
function collective(api,hnf,coordinate) {
  const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
  const mm=(A,B)=>A.map(r=>tr(B).map(c=>r.reduce((s,x,i)=>s+x*c[i],0n)));
  const id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(i===j)));
  const eq=(A,B)=>A.length===B.length&&A.every((r,i)=>r.length===B[i].length&&r.every((x,j)=>x===B[i][j]));
  const cmp=(a,b)=>{
    const l=a.det**BigInt(b.indices.length),r=b.det**BigInt(a.indices.length);
    return l<r?-1:l>r?1:0;
  };
  function blocks(G,Z,n,reduction) {
    if(!hnf.validAction(G,Z,n)||!api.verify(G,reduction))return null;
    const {H,U,V}=reduction,A=mm(mm(V,Z),U),r=H.length;
    // Reflection in every basis direction is integral iff these ratios are integral.
    if(H.some((row,i)=>row.some(x=>(2n*x)%H[i][i]!==0n)))return null;
    // An invariant subspace under every reflection is a coordinate span,
    // closed under all nonorthogonality edges. Also include action edges.
    const graph=H.map((row,i)=>row.map((x,j)=>x!==0n||A[i][j]!==0n?1n:0n));
    const cs=coordinate.components(graph);
    const detail=api.geometricEndpoints(G,reduction).details;
    const out=[];
    for(const I of cs) {
      const S=new Set(I);
      if(I.length%n||I.some(i=>H[i].some((x,j)=>!S.has(j)&&(x!==0n||A[i][j]!==0n||A[j][i]!==0n))))return null;
      let det=1n,count=0;
      // Each Gram-connected component is wholly inside one collective block.
      for(const g of detail)if(S.has(g.indices[0])){
        if(!g.indices.every(j=>S.has(j)))return null;
        det*=g.normalizedDeterminantSquared*g.weight**BigInt(g.indices.length);
        count+=g.indices.length;
      }
      if(count!==I.length||det<=0n)return null;
      out.push({indices:I,det});
    }
    return out.sort((a,b)=>cmp(a,b)||a.indices[0]-b.indices[0]);
  }
  function stages(bs) {
    const order=[],ranks=[0];
    for(let i=0;i<bs.length;i++){
      if(i&&cmp(bs[i-1],bs[i])<0)ranks.push(order.length);
      order.push(...bs[i].indices);
    }
    ranks.push(order.length);return {order,ranks};
  }
  function verify(G,Z,n,w) {
    try{
      if(w.status!=="certified")return false;
      const bs=blocks(G,Z,n,w.reduction);if(!bs||bs.length!==w.blocks.length)return false;
      if(bs.some((b,i)=>b.det!==w.blocks[i].det||b.indices.join(",")!==w.blocks[i].indices.join(",")))return false;
      const {order,ranks}=stages(bs);
      if(ranks.join(",")!==w.ranks.join(",")||w.rows.length!==ranks.length)return false;
      return ranks.every((j,i)=>hnf.verifyHNF(order.slice(0,j).map(k=>w.reduction.U.map(row=>row[k])),w.rows[i]));
    }catch{return false}
  }
  function build(G,Z,n,limit=10000,suppliedReduction=null) {
    if(!hnf.validAction(G,Z,n))return {status:"invalid_action"};
    const reduction=suppliedReduction??api.reduce(G,limit);
    if(reduction.status!=="reduced")return {status:reduction.status};
    if(!api.verify(G,reduction))return {status:"invalid_reduction"};
    const bs=blocks(G,Z,n,reduction);
    if(!bs)return {status:"no_collective_certificate"};
    const {order,ranks}=stages(bs),rows=ranks.map(j=>hnf.rowHNF(order.slice(0,j).map(k=>reduction.U.map(row=>row[k]))));
    const w={status:"certified",reduction,blocks:bs,ranks,rows};
    if(!verify(G,Z,n,w))throw Error("certificate failed");
    return w;
  }
  function campaign(chart) {
    let seed=369,checks=0,fixtures=0,admitted=0;const byType={};
    const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
    const ck=x=>{if(!x)throw Error("assertion "+checks);checks++};
    function fixture(G0,Z0,n,expected,tag,expectedRows=null){
      const r=G0.length,B=id(r),V=id(r);
      for(let t=0;t<6;t++){
        const i=rand(r);let j=rand(r-1);if(j>=i)j++;
        const q=BigInt(rand(5)-2);
        for(let k=0;k<r;k++){B[k][j]+=q*B[k][i];V[i][k]-=q*V[j][k]}
      }
      ck(eq(mm(B,V),id(r)));const G=mm(mm(tr(B),G0),B),Z=mm(mm(V,Z0),B);
      const w=build(G,Z,n);fixtures++;byType[tag]??={total:0,admitted:0};byType[tag].total++;
      if(w.status!=="certified"){ck(w.status==="no_collective_certificate");return}
      admitted++;byType[tag].admitted++;ck(verify(G,Z,n,w));ck(w.ranks.join(",")===expected.join(","));
      if(expectedRows)for(let i=0;i<expected.length;i++){
        const rows=expectedRows[i].map(j=>V.map(row=>row[j]));
        ck(eq(hnf.rowHNF(rows).H,w.rows[i].H));
      }
      ck(!verify(G,Z,n,{...w,blocks:w.blocks.map((b,i)=>i===0?{...b,det:b.det+1n}:b)}));
      const bad=Z.map(row=>row.slice());bad[0][0]+=1n;ck(!verify(G,bad,n,w));
    }
    for(const [kind,r] of [["A",2],["A",3],["A",5],["D",4],["D",6],["E",6],["E",7],["E",8]]){
      const G=chart.canonical(kind,r).map(row=>row.map(BigInt)),Z=id(r).map(row=>row.map(x=>-x));
      for(let t=0;t<4;t++)fixture(G,Z,1,[0,r],kind+r);
    }
    for(const n of [2,4,8])for(const k of [2,3]){
      const C=chart.canonical("A",k).map(row=>row.map(BigInt)),r=n*k;
      const G=id(r).map((row,i)=>row.map((_,j)=>Math.floor(i/k)===Math.floor(j/k)?C[i%k][j%k]:0n));
      const Z=id(r).map(row=>row.map(()=>0n));
      for(let b=0;b<n;b++)for(let j=0;j<k;j++)Z[((b+1)%n)*k+j][b*k+j]=b===n-1?-1n:1n;
      for(let t=0;t<4;t++)fixture(G,Z,n,[0,r],"A"+k+"x"+n);
    }
    // Orthogonal blocks with different ranks, normalized determinants and scales.
    const G=[[4n,2n,0n],[2n,4n,0n],[0n,0n,5n]],Z=id(3).map(row=>row.map(x=>-x));
    for(let t=0;t<4;t++)fixture(G,Z,1,[0,2,3],"mixed", [[],[0,1],[0,1,2]]);
    const H=[[4n,2n],[2n,4n]],M=[[-1n,0n],[0n,-1n]];
    ck(coordinate.build(H,M,1).status==="decreasing_slope");
    const w=build(H,M,1);ck(w.status==="certified");ck(w.ranks.join(",")==="0,2");
    ck(build(H,M,1,0).status==="budget_exhausted");
    // A generic non-reflective integral Gram is not silently certified.
    ck(build([[5n,1n],[1n,7n]],M,1).status==="no_collective_certificate");
    return {checks,fixtures,admitted,byType};
  }
  return {build,verify,blocks,campaign};
}
if(require.main===module){
  const api=require("./check_hyperfabric_exact_gram_reduction.js")();
  const hnf=require("./check_hyperfabric_module_filtration.js")(api);
  const coordinate=require("./check_cyclotomic_coordinate_flags.js")(api,hnf);
  console.log(JSON.stringify(collective(api,hnf,coordinate).campaign(require("./check_hyperfabric_structured_gram_charts.js")())));
}
module.exports=collective;

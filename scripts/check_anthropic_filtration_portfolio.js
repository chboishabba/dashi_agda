// One shared Gram receipt, existing independent route verifiers, literal HNF output.
// Public mathematical lattices only. This is not Anthropic's general Find/Verify program.
"use strict";
function portfolio(api,hnf,coordinate,collective) {
  const routes=[
    ["orthogonal",(G,Z,n,r)=>hnf.build(G,Z,n,r),hnf.verify],
    ["projected",(G,Z,n,r)=>coordinate.build(G,Z,n,0,r),coordinate.verify],
    ["collective",(G,Z,n,r)=>collective.build(G,Z,n,0,r),collective.verify]
  ];
  const eq=(A,B)=>Array.isArray(A)&&Array.isArray(B)&&A.length===B.length&&A.every((x,i)=>Array.isArray(x)?eq(x,B[i]):x===B[i]);
  const strip=({reduction,...w})=>w;
  function verify(G,Z,n,w){
    try {
      if(w.status!=="certified"||!hnf.validAction(G,Z,n)||!api.verify(G,w.reduction))return false;
      const check=(a)=>{
        const r=routes.find(x=>x[0]===a.route);
        return !!r&&r[2](G,Z,n,{...a.proof,reduction:w.reduction})&&eq(a.proof.rows.map(x=>x.H),w.output);
      };
      if(!check(w.selected))return false;
      if(w.alternatives!==undefined){
        if(!Array.isArray(w.alternatives))return false;
        const seen=new Set([w.selected.route]);
        for(const a of w.alternatives){if(seen.has(a.route)||!check(a))return false;seen.add(a.route)}
      }
      return true;
    }catch{return false}
  }
  function build(G,Z,n,{limit=10000,audit=false}={}){
    if(!hnf.validAction(G,Z,n))return {status:"invalid_action"};
    const reduction=api.reduce(G,limit);
    if(reduction.status!=="reduced")return {status:reduction.status};
    if(!api.verify(G,reduction))return {status:"invalid_reduction"};
    const admitted=[],attempts=[];
    for(const [route,produce,check] of routes){
      const x=produce(G,Z,n,reduction);
      attempts.push({route,status:x.status});
      if(x.status!=="certified")continue;
      if(!check(G,Z,n,x))return {status:"invalid_route_certificate",route};
      if(admitted.length&&!eq(x.rows.map(y=>y.H),admitted[0].proof.rows.map(y=>y.H)))return {status:"certificate_disagreement",attempts};
      admitted.push({route,proof:strip(x)});
    }
    if(!admitted.length)return {status:"unclassified",attempts};
    const selected=admitted[0],w={status:"certified",reduction,selected,output:selected.proof.rows.map(x=>x.H),attempts};
    if(audit)w.alternatives=admitted.slice(1);
    if(!verify(G,Z,n,w))throw Error("portfolio verification failed");
    return w;
  }
  function campaign(chart,factories){
    const id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(i===j)));
    const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
    const mm=(A,B)=>A.map(r=>tr(B).map(c=>r.reduce((s,x,i)=>s+x*c[i],0n)));
    const shift=n=>id(n).map((row,i)=>row.map((_,j)=>i===(j+1)%n?(j===n-1?-1n:1n):0n));
    const diag=As=>{let r=As.reduce((s,A)=>s+A.length,0),G=id(r).map(a=>a.map(()=>0n)),o=0;for(const A of As){for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++)G[o+i][o+j]=A[i][j];o+=A.length}return G};
    let seed=369,checks=0,fixtures=0,certified=0,overlaps=0,reductions=0,routeCalls=0;
    const counts={orthogonal:0,projected:0,collective:0},byType={};
    const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
    const ck=x=>{if(!x)throw Error("assertion "+checks);checks++};
    // Count actual reducer invocations, not inferred inner arithmetic costs.
    const tracked={...api,reduce:(...args)=>{reductions++;return api.reduce(...args)}};
    const th=factories.hnf(tracked),tc=factories.coordinate(tracked,th),tl=factories.collective(tracked,th,tc);
    const p=portfolio(tracked,th,tc,tl);
    function fixture(G0,Z0,n,expected,tag,hidden=true){
      const r=G0.length,B=id(r),V=id(r);
      if(hidden&&r>1)for(let t=0;t<5;t++){
        const i=rand(r);let j=rand(r-1);if(j>=i)j++;
        const q=BigInt(rand(5)-2);
        for(let l=0;l<r;l++){B[l][j]+=q*B[l][i];V[i][l]-=q*V[j][l]}
      }
      ck(eq(mm(B,V),id(r)));
      const G=mm(mm(tr(B),G0),B),Z=mm(mm(V,Z0),B),before=reductions;
      const w=p.build(G,Z,n,{audit:true});fixtures++;ck(reductions===before+1);
      byType[tag]??={fixtures:0,certified:0};byType[tag].fixtures++;
      routeCalls+=w.attempts.length;
      if(expected===null){ck(w.status==="unclassified");return}
      ck(w.status==="certified");certified++;byType[tag].certified++;
      ck(p.verify(G,Z,n,w));ck(eq(w.output.map(x=>x.length),expected.map(x=>x.length)));
      for(let i=0;i<expected.length;i++)ck(eq(w.output[i],hnf.rowHNF(expected[i].map(j=>V.map(row=>row[j]))).H));
      const admitted=[w.selected,...w.alternatives];if(admitted.length>1)overlaps++;
      for(const a of admitted){counts[a.route]++;ck(p.verify(G,Z,n,{...w,selected:a,alternatives:undefined}))}
      const bad=w.output.map(H=>H.map(row=>row.slice()));bad.at(-1)[0][0]++;
      ck(!p.verify(G,Z,n,{...w,output:bad}));
      ck(!p.verify(G,Z,n,{...w,selected:{...w.selected,route:"unknown"}}));
      const corrupted={...w.reduction,V:w.reduction.V.map(row=>row.slice())};corrupted.V[0][0]++;
      ck(!p.verify(G,Z,n,{...w,reduction:corrupted}));
      if(w.alternatives.length)ck(!p.verify(G,Z,n,{...w,alternatives:[w.selected,...w.alternatives]}));
      const compact={...w};delete compact.alternatives;
      ck(p.verify(G,Z,n,compact));
    }
    const seq=r=>Array.from({length:r},(_,i)=>i);
    for(const n of [1,2,4,8])for(let t=0;t<4;t++){
      const I=id(n),scale=(A,w)=>A.map(row=>row.map(x=>x*w)),weights=t%2?[2n,2n,5n]:[1n,3n,5n],r=3*n;
      const expected=[[],...weights.flatMap((w,i)=>i===2||weights[i+1]!==w?[seq((i+1)*n)]:[])];
      fixture(diag(weights.map(w=>scale(I,w))),diag(weights.map(()=>shift(n))),n,expected,"orthogonal");
      const Z=diag(weights.map(()=>shift(n))),F=id(r);
      for(let i=0;i<n;i++){F[i][n+i]=0n;F[i][2*n+i]=1n}
      // Nonintegral shear: multiply all diagonal source coordinates by two.
      for(let i=0;i<r;i++)F[i][i]=2n;
      fixture(mm(mm(tr(F),diag(weights.map(w=>scale(I,w)))),F),Z,n,expected,"projected");
    }
    for(const [kind,r] of [["A",2],["A",5],["D",4],["E",8]])for(let t=0;t<3;t++){
      fixture(chart.canonical(kind,r).map(row=>row.map(BigInt)),id(r).map(row=>row.map(x=>-x)),1,[[],seq(r)],kind+r);
    }
    for(let t=0;t<4;t++)fixture([[4n,2n,0n],[2n,4n,0n],[0n,0n,5n]],id(3).map(row=>row.map(x=>-x)),1,[[],[0,1],[0,1,2]],"mixed");
    fixture([[5n,2n],[2n,5n]],diag([shift(1),shift(1)]),1,null,"refusal",false);
    ck(p.build([[4n,2n],[2n,4n]],diag([shift(1),shift(1)]),1,{limit:0}).status==="budget_exhausted");
    ck(p.build(id(2),id(2),2).status==="invalid_action");
    return {fixtures,certified,refused:fixtures-certified,overlaps,checks,reductions,routeCalls,counts,byType};
  }
  return {build,verify,campaign};
}
if(require.main===module){
  const api=require("./check_hyperfabric_exact_gram_reduction.js")();
  const hnf=require("./check_hyperfabric_module_filtration.js")(api);
  const coordinate=require("./check_cyclotomic_coordinate_flags.js")(api,hnf);
  const collective=require("./check_cyclotomic_collective_semistability.js")(api,hnf,coordinate);
  const factories={hnf:require("./check_hyperfabric_module_filtration.js"),coordinate:require("./check_cyclotomic_coordinate_flags.js"),collective:require("./check_cyclotomic_collective_semistability.js")};
  console.log(JSON.stringify(portfolio(api,hnf,coordinate,collective).campaign(require("./check_hyperfabric_structured_gram_charts.js")(),factories)));
}
module.exports=portfolio;

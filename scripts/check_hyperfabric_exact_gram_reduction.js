// Exact integral Euclidean Gram reduction for public mathematical fixtures.
// Classical LLL (Lenstra, Lenstra, Lovasz 1982), not a new reduction theorem.
// Full inverse/congruence receipt; restricted diagonal filtration endpoint.
function exactGramReduction(){
  const abs=x=>x<0n?-x:x;
  const gcd=(x,y)=>{x=abs(x);y=abs(y);while(y){[x,y]=[y,x%y]}return x};
  const rat=(a,b=1n)=>{if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]};
  const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
  const sub=(a,b)=>add(a,[-b[0],b[1]]);
  const mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]);
  const div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]);
  const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
  const floor=(a,b)=>a/b-(a<0n&&a%b!==0n?1n:0n);
  const nearest=([a,b])=>floor(2n*a+b,2n*b);
  const id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1n:0n));
  const trans=A=>A[0].map((_,j)=>A.map(r=>r[j]));
  const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0n)));
  const eq=(A,B)=>A.length===B.length&&A.every((r,i)=>r.length===B[i].length&&r.every((x,j)=>x===B[i][j]));
  function matrix(G){if(!Array.isArray(G)||!G.length||G.some(r=>!Array.isArray(r)||r.length!==G.length||r.some(x=>typeof x!=="bigint"&&!Number.isSafeInteger(x))))throw Error("matrix");return G.map(r=>r.map(BigInt))}
  function ldl(G){
    const n=G.length,D=[],L=Array.from({length:n},()=>Array.from({length:n},()=>rat(0n)));
    for(let i=0;i<n;i++){L[i][i]=rat(1n);for(let j=0;j<i;j++){let v=rat(G[i][j]);for(let k=0;k<j;k++)v=sub(v,mul(mul(L[i][k],L[j][k]),D[k]));L[i][j]=div(v,D[j])}
      let v=rat(G[i][i]);for(let k=0;k<i;k++)v=sub(v,mul(mul(L[i][k],L[i][k]),D[k]));if(v[0]<=0n)return null;D.push(v)}
    return {L,D};
  }
  function verify(G,result){
    try{
      G=matrix(G);const n=G.length;if(!eq(G,trans(G))||!ldl(G)||!result)return false;
      const U=matrix(result.U),V=matrix(result.V),H=matrix(result.H);
      return U.length===n&&V.length===n&&H.length===n&&eq(mm(U,V),id(n))&&eq(mm(V,U),id(n))&&eq(mm(mm(trans(U),G),U),H);
    }catch{return false}
  }
  function reduced(H){const d=ldl(H);if(!d)return false;const {L,D}=d;for(let i=1;i<H.length;i++){for(let j=0;j<i;j++){let [a,b]=L[i][j];if(2n*abs(a)>b)return false}if(lt(D[i],mul(sub(rat(3n,4n),mul(L[i][i-1],L[i][i-1])),D[i-1])))return false}return true}
  function reduce(input,limit=10000){
    let G;try{G=matrix(input)}catch{return {status:"invalid_matrix"}}
    if(!Number.isSafeInteger(limit)||limit<0)return {status:"invalid_limit"};
    if(!eq(G,trans(G)))return {status:"invalid_matrix"};
    const n=G.length,H=G.map(r=>r.slice()),U=id(n),V=id(n);
    let d=ldl(H);if(!d)return {status:"nonpositive"};
    let k=1,iterations=0,swaps=0,shears=0,ldlCalls=1;
    function refresh(){d=ldl(H);ldlCalls++;if(!d)throw Error("congruence violated")}
    function shear(k,j,q){
      for(let i=0;i<n;i++)H[i][k]-=q*H[i][j];
      for(let i=0;i<n;i++)H[k][i]-=q*H[j][i];
      for(let i=0;i<n;i++)U[i][k]-=q*U[i][j];
      for(let i=0;i<n;i++)V[j][i]+=q*V[k][i];
      shears++;refresh()
    }
    function swap(k,j){for(let i=0;i<n;i++){[H[i][k],H[i][j]]=[H[i][j],H[i][k]];[U[i][k],U[i][j]]=[U[i][j],U[i][k]]}[H[k],H[j]]=[H[j],H[k]];[V[k],V[j]]=[V[j],V[k]];swaps++;refresh()}
    while(k<n){
      if(iterations>=limit)return {status:"budget_exhausted",iterations,swaps,shears,ldlCalls};
      iterations++;
      for(let j=k-1;j>=0;j--){const q=nearest(d.L[k][j]);if(q)shear(k,j,q)}
      if(lt(d.D[k],mul(sub(rat(3n,4n),mul(d.L[k][k-1],d.L[k][k-1])),d.D[k-1]))){swap(k,k-1);k=Math.max(1,k-1)}else k++;
    }
    const result={status:"reduced",H,U,V,iterations,swaps,shears,ldlCalls};
    if(!verify(G,result)||!reduced(H))throw Error("invalid reduction result");
    return result
  }
  function diagonalGroups(H){
    if(H.some((r,i)=>r.some((x,j)=>i===j?x<=0n:x!==0n)))return null;
    const order=H.map((_,i)=>i).sort((i,j)=>H[i][i]<H[j][j]?-1:H[i][i]>H[j][j]?1:i-j);
    let groups=[];
    for(let i of order){const w=H[i][i];if(!groups.length||groups[groups.length-1].weight!==w)groups.push({weight:w,indices:[]});groups[groups.length-1].indices.push(i)}
    return groups;
  }
  function diagonalEndpoint(G,r){
    if(!verify(G,r))return null;
    const groups=diagonalGroups(r.H);if(!groups)return null;
    return {groups:groups.map(g=>({weight:g.weight,indices:g.indices,basis:g.indices.map(i=>r.U.map(row=>row[i]))})),unitDirections:groups.filter(g=>g.weight===1n).flatMap(g=>g.indices.map(i=>r.U.map(row=>row[i])))};
  }
  function verifyDiagonalEndpoint(G,r,e){
    if(!verify(G,r)||!e||!Array.isArray(e.groups)||!Array.isArray(e.unitDirections))return false;
    const expected=diagonalEndpoint(G,r);if(!expected||expected.groups.length!==e.groups.length||!eq(expected.unitDirections,e.unitDirections))return false;
    return expected.groups.every((g,i)=>g.weight===e.groups[i].weight&&g.indices.length===e.groups[i].indices.length&&g.indices.every((v,j)=>v===e.groups[i].indices[j])&&eq(g.basis,e.groups[i].basis))
  }
  function test(){
    let checks=0,fixtures=0,admitted=0,iterations=0,shears=0,swaps=0,ldlCalls=0;const ck=b=>{if(!b)throw Error("check "+checks);checks++};
    let state=369;function rand(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/4294967296*n)}
    const gram=(G,B)=>mm(mm(trans(B),G),B);
    function hidden(G,count,big=false){let n=G.length,B=id(n);for(let t=0;t<count;t++){let j=rand(n),k=rand(n-1);if(k>=j)k++;let q=BigInt(rand(7)-3);if(big&&t===0)q=(1n<<80n)+17n;for(let i=0;i<n;i++)B[i][k]+=q*B[i][j]}return gram(G,B)}
    for(let t=0;t<180;t++){
      const n=2+rand(5),weights=Array.from({length:n},()=>t<60?1n:BigInt(1+rand(8))),D=id(n).map((r,i)=>r.map(x=>x*weights[i]));
      const G=hidden(D,2+rand(8),t%30===0),r=reduce(G);
      fixtures++;ck(r.status==="reduced");ck(verify(G,r));ck(reduced(r.H));
      iterations+=r.iterations;shears+=r.shears;swaps+=r.swaps;ldlCalls+=r.ldlCalls;
      const e=diagonalEndpoint(G,r);
      if(e){admitted++;ck(verifyDiagonalEndpoint(G,r,e));ck(e.groups.flatMap(g=>g.indices.map(()=>g.weight)).join(",")===weights.slice().sort((a,b)=>a<b?-1:a>b?1:0).join(","));ck(e.unitDirections.length===weights.filter(w=>w===1n).length);const bad={...e,groups:e.groups.map(g=>({...g}))};bad.groups[0].weight+=1n;ck(!verifyDiagonalEndpoint(G,r,bad))}
      if(t<60)ck(e!==null);
      const bad={...r,V:r.V.map(a=>a.slice())};bad.V[0][0]+=1n;ck(!verify(G,bad));
    }
    const A=[[2n,-1n,0n],[-1n,2n,-1n],[0n,-1n,2n]];
    for(let t=0;t<40;t++){let G=hidden(A,4+rand(6)),r=reduce(G);fixtures++;ck(r.status==="reduced");ck(verify(G,r));ck(reduced(r.H));ck(diagonalEndpoint(G,r)===null);iterations+=r.iterations;shears+=r.shears;swaps+=r.swaps;ldlCalls+=r.ldlCalls}
    const example=reduce([[1,1],[1,2]]);ck(example.status==="reduced");ck(eq(example.H,id(2)));ck(diagonalEndpoint([[1,1],[1,2]],example).unitDirections.length===2);
    ck(reduce([[1,2],[2,1]]).status==="nonpositive");ck(reduce([[1,2],[0,1]]).status==="invalid_matrix");ck(reduce([[1,1],[1,2]],0).status==="budget_exhausted");
    return {checks,fixtures,diagonalAdmitted:admitted,diagonalFixtures:180,nonDiagonalFixtures:40,iterations,shears,swaps,ldlCalls,example:example.H.map(r=>r.map(String))};
  }
  return {reduce,verify,reduced,diagonalEndpoint,verifyDiagonalEndpoint,test};
}

function composeEndpoint(G,reduce,chart,limit=10000){
  const r=reduce.reduce(G,limit);if(r.status!=="reduced")return r;
  const diag=reduce.diagonalEndpoint(G,r);
  if(diag)return {status:"diagonal",reduction:r,endpoint:diag};
  if(r.H.some(row=>row.some(x=>x< -2n||x>2n)))return {status:"unclassified",reduction:r};
  const H=r.H.map(row=>row.map(Number)),b=chart.recognize(H);
  if(!b||!chart.verify(H,b))return {status:"unclassified",reduction:r};
  // columns of U composed with signed chart, rows of V composed with its inverse.
  const entries=b.flatMap(block=>block.order.map((i,j)=>({i,s:BigInt(block.signs[j])})));
  const U=r.U.map(row=>entries.map(({i,s})=>row[i]*s));
  const V=entries.map(({i,s})=>r.V[i].map(x=>x*s));
  const C=entries.map(({i,s})=>entries.map(({i:j,s:t})=>r.H[i][j]*s*t));
  if(!reduce.verify(G,{U,V,H:C}))throw Error("composite certificate");
  const units=[];let offset=0;
  for(const block of b){if(block.kind==="Z")units.push(U.map(row=>row[offset]));offset+=block.order.length}
  return {status:"structured",reduction:r,chart:b,U,V,H:C,unitDirections:units};
}
function integratedTest(reduce,chart,compose){
  let checks=0,fixtures=0;const ck=x=>{if(!x)throw Error("assertion "+checks);checks++};
  const id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1n:0n));
  const tr=A=>A[0].map((_,i)=>A.map(r=>r[i]));
  const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0n)));
  let seed=712369;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
  const types=[["A",2],["A",3],["A",5],["D",4],["D",6],["E",6],["E",7],["E",8]];
  const status={structured:0,unclassified:0,diagonal:0};
  const byType={};
  for(let t=0;t<112;t++){
    const [kind,m]=types[t%types.length],extra=t%3,n=m+extra,B=id(n);
    const D=id(n);const C=chart.canonical(kind,m);
    for(let i=0;i<m;i++)for(let j=0;j<m;j++)D[i][j]=BigInt(C[i][j]);
    for(let h=0;h<4+rand(7);h++){let i=rand(n),j=rand(n-1);if(j>=i)j++;let q=BigInt(rand(9)-4);for(let k=0;k<n;k++)B[k][j]+=q*B[k][i]}
    const G=mm(mm(tr(B),D),B),result=compose(G,reduce,chart);
    fixtures++;ck(result.reduction.status==="reduced");ck(reduce.verify(G,result.reduction));ck(result.status==="structured"||result.status==="unclassified");status[result.status]++;
    const tag=kind+m;byType[tag]??={structured:0,unclassified:0};byType[tag][result.status]++;
    if(result.status==="structured"){ck(reduce.verify(G,result));ck(result.unitDirections.length===extra);ck(result.chart.some(b=>b.kind===kind&&b.order.length===m))}
  }
  const diag=compose([[1,1],[1,2]],reduce,chart);ck(diag.status==="diagonal");ck(diag.endpoint.unitDirections.length===2);
  const bad=compose([[1,2],[2,1]],reduce,chart);ck(bad.status==="nonpositive");
  return {checks,fixtures,status,byType};
}

function geometricEndpoints(G,r,verify){
  if(!verify(G,r))return null;
  const H=r.H.map(a=>a.map(BigInt)),n=H.length;
  const unseen=new Set(H.map((_,i)=>i)),blocks=[];
  while(unseen.size){const root=unseen.values().next().value,idx=[root];unseen.delete(root);
    for(let p=0;p<idx.length;p++){for(const j of unseen)if(H[idx[p]][j]!==0n){idx.push(j);unseen.delete(j)}}
    idx.sort((a,b)=>a-b);blocks.push(idx);
  }
  const abs=x=>x<0n?-x:x;
  const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
  function determinant(A){
    A=A.map(a=>a.slice());let prev=1n;
    // positive definite principal pivots are positive, so no swaps required.
    for(let k=0;k<A.length-1;k++){const p=A[k][k];if(p<=0n)throw Error("nonpositive pivot");for(let i=k+1;i<A.length;i++)for(let j=k+1;j<A.length;j++){let x=A[i][j]*p-A[i][k]*A[k][j];if(x%prev!==0n)throw Error("inexact Bareiss");A[i][j]=x/prev}prev=p;for(let i=k+1;i<A.length;i++)A[i][k]=0n}
    return A[A.length-1][A.length-1]
  }
  const basis=idx=>idx.map(i=>r.U.map(row=>BigInt(row[i])));
  const details=blocks.map(idx=>{
    const M=idx.map(i=>idx.map(j=>H[i][j]));
    const weight=M.flat().reduce(gcd,0n),N=M.map(row=>row.map(x=>x/weight));
    const det=determinant(N),even=N.every((row,i)=>row[i]%2n===0n);
    const indecomposable=idx.length===1||(even&&N.every((row,i)=>row[i]===2n));
    return {indices:idx,weight,normalizedDeterminantSquared:det,indecomposable,basis:basis(idx)};
  });
  const decomposition=details.every(b=>b.indecomposable)?details.map(b=>({indices:b.indices,basis:b.basis})):null;
  // Every connected nontrivial even norm-two block has minimum >=2*weight;
  // singleton unit directions are therefore exhaustive when all blocks admitted.
  const units=decomposition?details.filter(b=>b.indices.length===1&&b.weight===1n).flatMap(b=>b.basis):null;
  let filtration=null;
  if(details.every(b=>b.normalizedDeterminantSquared===1n)){
    const ordered=details.slice().sort((a,b)=>a.weight<b.weight?-1:a.weight>b.weight?1:a.indices[0]-b.indices[0]);
    filtration=[];
    for(const b of ordered){if(!filtration.length||filtration[filtration.length-1].weight!==b.weight)filtration.push({weight:b.weight,indices:[],basis:[]});
      const group=filtration[filtration.length-1];group.indices.push(...b.indices);group.basis.push(...b.basis)}
  }
  return {details,decomposition,units,filtration};
}
function checkGeometricEndpoints(api,chart,geom){
  let checks=0,fixtures=0;const ck=x=>{if(!x)throw Error("assertion "+checks);checks++};
  const id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1n:0n));
  const tr=A=>A[0].map((_,i)=>A.map(r=>r[i]));
  const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0n)));
  let seed=712369;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
  const types=[["A",2],["A",3],["A",5],["D",4],["D",6],["E",6],["E",7],["E",8]],byType={};let recovered=0,filtered=0;
  for(let t=0;t<112;t++){
    const [kind,m]=types[t%types.length],extra=t%3,n=m+extra,B=id(n),D=id(n),C=chart.canonical(kind,m);
    for(let i=0;i<m;i++)for(let j=0;j<m;j++)D[i][j]=BigInt(C[i][j]);
    for(let h=0;h<4+rand(7);h++){let i=rand(n),j=rand(n-1);if(j>=i)j++;let q=BigInt(rand(9)-4);for(let k=0;k<n;k++)B[k][j]+=q*B[k][i]}
    const G=mm(mm(tr(B),D),B),r=api.reduce(G),e=geom(G,r,api.verify);fixtures++;ck(!!e);
    const tag=kind+m;byType[tag]??={decomposed:0,filtration:0,total:0};byType[tag].total++;
    if(e.decomposition){recovered++;byType[tag].decomposed++;ck(e.decomposition.length===1+extra);ck(e.decomposition.map(b=>b.indices.length).sort((a,b)=>a-b).join(",")===[...Array(extra).fill(1),m].join(","));ck(e.units.length===extra)}
    if(e.filtration){filtered++;byType[tag].filtration++;ck(kind==="E"&&m===8);ck(e.filtration.length===1&&e.filtration[0].weight===1n)}
  }
  // Known scaled unimodular E8 plus distinct rank-one factors. Equal slope
  // includes all equal-scale summands, not a separate step for each.
  const E=chart.canonical("E",8).map(r=>r.map(x=>3n*BigInt(x)));
  const D=id(11);for(let i=0;i<8;i++)for(let j=0;j<8;j++)D[i][j]=E[i][j];D[8][8]=2n;D[9][9]=3n;D[10][10]=7n;
  const known={U:id(11),V:id(11),H:D};const e=geom(D,known,api.verify);ck(!!e.filtration);ck(e.filtration.map(x=>`${x.weight}:${x.indices.length}`).join(",")==="2:1,3:9,7:1");ck(e.decomposition.length===4);ck(e.units.length===0);
  // An integral unimodular Gram can have a dense presentation; determinant
  // one by itself pays semistability, not indecomposability.
  const dense=[[2n,1n],[1n,1n]],direct={H:dense,U:id(2),V:id(2)};const x=geom(dense,direct,api.verify);ck(x.filtration.length===1);ck(x.decomposition===null);
  ck(geom([[2n,1n],[1n,2n]],{H:[[2n,1n],[1n,2n]],U:id(2),V:id(2)},api.verify).filtration===null);
  return {checks,fixtures,recovered,filtered,byType,scaledFiltration:e.filtration.map(g=>({weight:String(g.weight),rank:g.indices.length}))}
}
if(require.main===module){const r=exactGramReduction(),c=require('./check_hyperfabric_structured_gram_charts.js')();console.log(JSON.stringify({...r.test(),integrated:integratedTest(r,c,composeEndpoint),geometry:checkGeometricEndpoints(r,c,geometricEndpoints)}))}
module.exports=()=>{const r=exactGramReduction();return {...r,compose:(G,chart,limit)=>composeEndpoint(G,r,chart,limit),geometricEndpoints:(G,w)=>geometricEndpoints(G,w,r.verify)}};

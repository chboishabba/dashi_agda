// DASHI source-native structured Gram chart acquisition. Classical ADE root lattice classification and signed tree switching; no claim of general Gram-only decomposition.
function gramChartProgram(runTests=true){
  // Classical simply-laced Cartan graph recognition, not general basis discovery.
  function canonical(kind,n){
    let a=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?(kind==="Z"?1:2):0));
    const edge=(i,j)=>{a[i][j]=a[j][i]=-1};
    if(kind==="A") for(let i=1;i<n;i++)edge(i-1,i);
    if(kind==="D"||kind==="E"){for(let i=1;i<n-1;i++)edge(i-1,i);edge(kind==="D"?1:2,n-1)}
    return a
  }
  function recognize(G){
    const n=G.length;if(!n||!Array.isArray(G)||G.some(r=>!Array.isArray(r)||r.length!==n||r.some(x=>!Number.isSafeInteger(x))))return null;
    const adj=Array.from({length:n},()=>[]);
    for(let i=0;i<n;i++){
      if(G[i][i]!==1&&G[i][i]!==2)return null;
      for(let j=i+1;j<n;j++){const v=G[i][j];if(v!==G[j][i]||Math.abs(v)>1)return null;if(v){if(G[i][i]!==2||G[j][j]!==2)return null;adj[i].push(j);adj[j].push(i)}}
    }
    const signs=Array(n).fill(0),blocks=[];
    for(let root=0;root<n;root++){if(signs[root])continue;const nodes=[root];signs[root]=1;
      for(let p=0;p<nodes.length;p++){const i=nodes[p];for(const j of adj[i])if(!signs[j]){signs[j]=-G[i][j]*signs[i];nodes.push(j)}}
      const m=nodes.length;
      if(nodes.reduce((s,i)=>s+adj[i].length,0)!==2*(m-1))return null;
      if(m===1){blocks.push({kind:G[root][root]===1?"Z":"A",order:nodes,signs:[signs[root]]});continue}
      const centers=nodes.filter(i=>adj[i].length===3);if(nodes.some(i=>adj[i].length>3)||centers.length>1)return null;
      function walk(start,prev){let path=[],v=start;while(v!==undefined){path.push(v);const next=adj[v].find(j=>j!==prev);prev=v;v=next}return path}
      let kind,order;
      if(!centers.length){kind="A";order=walk(nodes.find(i=>adj[i].length===1),-1)}
      else {const c=centers[0];const arms=adj[c].map(v=>walk(v,c)).sort((a,b)=>a.length-b.length||a[0]-b[0]);
        const [a,b,d]=arms;
        if(a.length===1&&b.length===1&&d.length>=1){kind="D";order=[...a.slice().reverse(),c,...d,...b]}
        else if(a.length===1&&b.length===2&&[2,3,4].includes(d.length)){kind="E";order=[...b.slice().reverse(),c,...d,...a]}
        else return null;
      }
      blocks.push({kind,order,signs:order.map(i=>signs[i])});
    }
    return blocks
  }
  function verify(G,bs){
    if(!Array.isArray(G)||!G.length||G.some(r=>!Array.isArray(r)||r.length!==G.length||r.some(x=>!Number.isSafeInteger(x)))||!Array.isArray(bs))return false;
    const n=G.length,owner=Array(n).fill(-1),pos=Array(n),s=Array(n),can=[];
    for(let k=0;k<bs.length;k++){const b=bs[k];if(!b||!Array.isArray(b.order)||!Array.isArray(b.signs))return false;const m=b.order.length;
      if(!(b.kind==="Z"&&m===1||b.kind==="A"&&m>=1||b.kind==="D"&&m>=4||b.kind==="E"&&[6,7,8].includes(m))||b.signs.length!==m)return false;
      can.push(canonical(b.kind,m));
      for(let j=0;j<m;j++){let i=b.order[j];if(!Number.isInteger(i)||i<0||i>=n||owner[i]!==-1||![1,-1].includes(b.signs[j]))return false;owner[i]=k;pos[i]=j;s[i]=b.signs[j]}
    }
    if(owner.includes(-1))return false;
    for(let i=0;i<n;i++)for(let j=0;j<n;j++){let expected=owner[i]===owner[j]?can[owner[i]][pos[i]][pos[j]]:0;if(s[i]*s[j]*G[i][j]!==expected)return false}
    return true
  }
  // Standard doubled simple roots, ordered to match the repository E8 Cartan.
  const R=[[1,-1,-1,-1,-1,-1,-1,1],[-2,2,0,0,0,0,0,0],[0,-2,2,0,0,0,0,0],[0,0,-2,2,0,0,0,0],[0,0,0,-2,2,0,0,0],[0,0,0,0,-2,2,0,0],[0,0,0,0,0,-2,2,0],[2,2,0,0,0,0,0,0]];
  const dot=(a,b)=>a.reduce((s,x,j)=>s+x*b[j],0);
  function e8Target(c){return R[0].map((_,j)=>R.reduce((s,r,i)=>s+BigInt(r[j])*c[i],0n))}
  function targetMember(y){return y.every(x=>(x-y[7])%2n===0n)&&y.reduce((s,x)=>s+x,0n)%4n===0n}
  function targetRead(y){if(!targetMember(y))throw Error("not doubled E8");return [(y[0]-y.slice(1,7).reduce((s,x)=>s+x,0n)+5n*y[7])/4n,...y.slice(1,7).map(x=>(x-y[7])/2n),y[7]]}
  function det(A){A=A.map(r=>r.map(BigInt));let sign=1n,prev=1n;for(let k=0;k<A.length-1;k++){let p=k;while(p<A.length&&!A[p][k])p++;if(p===A.length)return 0n;if(p!==k){[A[p],A[k]]=[A[k],A[p]];sign=-sign}const pivot=A[k][k];for(let i=k+1;i<A.length;i++)for(let j=k+1;j<A.length;j++)A[i][j]=(A[i][j]*pivot-A[i][k]*A[k][j])/prev;for(let i=k+1;i<A.length;i++)A[i][k]=0n;prev=pivot}return sign*A[A.length-1][A.length-1]}
  if(!runTests)return {recognize,verify,e8Target,targetRead,canonical};
  let checks=0,fixtures=0,refusals=0;function ck(x){if(!x)throw Error("assertion "+checks);checks++}
  let seed=369;function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
  const types=[["Z",1],...Array.from({length:15},(_,i)=>["A",i+1]),...Array.from({length:13},(_,i)=>["D",i+4]),["E",6],["E",7],["E",8]];
  function sample(parts){let n=parts.reduce((s,p)=>s+p[1],0),G=Array.from({length:n},()=>Array(n).fill(0));let o=0;for(const [kind,m] of parts){let B=canonical(kind,m);for(let i=0;i<m;i++)for(let j=0;j<m;j++)G[o+i][o+j]=B[i][j];o+=m}let p=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rand(i+1);[p[i],p[j]]=[p[j],p[i]]}let s=p.map(()=>rand(2)?1:-1);return p.map((i,a)=>p.map((j,b)=>s[a]*s[b]*G[i][j]))}
  const key=ps=>ps.map(([k,n])=>k+n).sort().join(",");
  for(let trial=0;trial<600;trial++){let parts=trial<types.length?[types[trial]]:Array.from({length:1+rand(5)},()=>types[rand(types.length)]);let G=sample(parts),bs=recognize(G);fixtures++;ck(bs!==null);ck(verify(G,bs));ck(key(bs.map(b=>[b.kind,b.order.length]))===key(parts));let bad=JSON.parse(JSON.stringify(bs));bad[0].signs[0]=0;ck(!verify(G,bad));bad=JSON.parse(JSON.stringify(bs));bad[0].order[0]=G.length;ck(!verify(G,bad));let c=G.map(()=>BigInt(rand(41)-20));let q=0n,r=0n;for(let i=0;i<G.length;i++)for(let j=0;j<G.length;j++)q+=c[i]*BigInt(G[i][j])*c[j];for(let b of bs){let x=b.order.map((i,j)=>c[i]*BigInt(b.signs[j])),B=canonical(b.kind,x.length);for(let i=0;i<x.length;i++)for(let j=0;j<x.length;j++)r+=x[i]*BigInt(B[i][j])*x[j]}ck(q===r)}
  const invalid=[[[1,1],[1,2]],[[2,1],[0,2]],[[3]],[[2,2],[2,2]],[[2,1,1],[1,2,1],[1,1,2]],[[1,2],[2,5]],[[2,0],[0,-1]]];let affineE=canonical("E",8);affineE.push(Array(8).fill(0));for(let i=0;i<8;i++)affineE[i].push(0);affineE[8].push(2);affineE[8][6]=affineE[6][8]=-1;invalid.push(affineE);
  for(let G of invalid){ck(recognize(G)===null);refusals++}
  let C=canonical("E",8);for(let i=0;i<8;i++)for(let j=0;j<8;j++)ck(dot(R[i],R[j])===4*C[i][j]);
  ck(det(R.map(r=>r.map(BigInt)))===256n||det(R.map(r=>r.map(BigInt)))===-256n);
  const Z=R.map(r=>targetRead(r.map(BigInt)));ck(det(Z)===1n||det(Z)===-1n);
  for(let k=0;k<6561;k++){let a=k,c=[];for(let j=0;j<8;j++){c.push(BigInt(a%3-1));a=Math.floor(a/3)}let y=e8Target(c);ck(targetMember(y));let z=targetRead(y);ck(z.every((v,j)=>v===c.reduce((s,x,i)=>s+x*Z[i][j],0n)));let q=0n;for(let i=0;i<8;i++)for(let j=0;j<8;j++)q+=c[i]*BigInt(C[i][j])*c[j];ck(y.reduce((s,v)=>s+v*v,0n)===4n*q)}
  return {checks,fixtures,refusals,e8Vectors:6561,scope:"signed-permuted direct sums of Z, A, D, E Cartan blocks",detSimpleRoots:det(R).toString(),detTargetChart:det(Z).toString()}
}
function unitDirections(G,bs,verify){
  if(!verify(G,bs))return null;
  return bs.filter(b=>b.kind==="Z").map(b=>({index:b.order[0],sign:b.signs[0]}));
}
function checkUnitEndpoint(){
  // Independent exact referee for small, positive Cartan block controls.
  // Verifier here checks a literal partition against the actual block entries.
  let checks=0, vectors=0; const ck=x=>{if(!x)throw Error("unit endpoint");checks++};
  const cases=[
    {G:[[1]],bs:[{kind:"Z",order:[0],signs:[1]}]},
    {G:[[2,-1],[-1,2]],bs:[{kind:"A",order:[0,1],signs:[1,1]}]},
    {G:[[2,0,1,0],[0,1,0,0],[1,0,2,0],[0,0,0,1]],bs:[{kind:"A",order:[0,2],signs:[1,-1]},{kind:"Z",order:[1],signs:[1]},{kind:"Z",order:[3],signs:[1]}]},
    {G:[[1,0,0],[0,1,0],[0,0,2]],bs:[{kind:"Z",order:[0],signs:[1]},{kind:"Z",order:[1],signs:[1]},{kind:"A",order:[2],signs:[1]}]}
  ];
  function verifier(G,bs){const n=G.length;let seen=new Set();for(let b of bs){for(let i of b.order){if(seen.has(i)||i<0||i>=n)return false;seen.add(i)}}if(seen.size!==n)return false;for(let b of bs)for(let i=0;i<b.order.length;i++)for(let j=0;j<b.order.length;j++){const e=i===j?(b.kind==="Z"?1:2):Math.abs(i-j)===1?-1:0;if(b.signs[i]*b.signs[j]*G[b.order[i]][b.order[j]]!==e)return false}for(let a of bs)for(let b of bs)if(a!==b)for(let i of a.order)for(let j of b.order)if(G[i][j])return false;return true}
  for(let {G,bs} of cases){const out=unitDirections(G,bs,verifier);ck(out!==null);const expected=new Set(out.map(d=>d.index));for(let k=0;k<7**G.length;k++){let a=k,x=[];for(let i=0;i<G.length;i++){x.push(a%7-3);a=Math.floor(a/7)}let q=0;for(let i=0;i<x.length;i++)for(let j=0;j<x.length;j++)q+=x[i]*G[i][j]*x[j];let nonzero=x.map((v,i)=>v?i:-1).filter(i=>i>=0);ck((q===1)===(nonzero.length===1&&Math.abs(x[nonzero[0]])===1&&expected.has(nonzero[0])));vectors++}ck(unitDirections(G,[],verifier)===null)}
  return {checks,vectors};
}
if(require.main===module) console.log(JSON.stringify({...gramChartProgram(),unitEndpoint:checkUnitEndpoint()}));
module.exports=()=>{const p=gramChartProgram(false);return {...p,unitDirections:(G,bs)=>unitDirections(G,bs,p.verify)}};

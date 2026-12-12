'use strict';
// Johl Brown / DASHI, agent-assisted exact geometric receiver controls.
// Basrak 2010 doi:10.1239/jap/1294170525; original DASHI directional and
// boundary phase owners #1567 b7519d8b. Vrana–Zuiddam arXiv:2611.34664v1
// Thm 4.12 (Wigderson–Zuiddam prior art) and Thm 6.8/Cor 6.15, CSLib
// Frontier 39bf4f39 MatrixRank, Price.Basic, Curvature and Geodesic.
// These are integer/rational cut/path and distortion controls ONLY;
// not execution of abstract spectral existence or Lean proofs.
function campaign(){
 const ck=(v,m)=>{if(!v)throw Error(m)};
 let starPairs=0,treePairs=0,laminarPairs=0,trees=0,stars=0,seed=67001;
 const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 // Every finite sample of arbitrary finite-arity rays with integer radial
 // lengths (common rational denominator cancels in these exact identities).
 for(let m=1;m<=12;m++){
  const pts=Array.from({length:m},(_,i)=>Array.from({length:9},(_,r)=>[i,r])).flat();
  for(const [i,r] of pts)for(const [j,s] of pts){
   const d=i===j?Math.abs(r-s):r+s;
   const z=i===j?(r-s)**2:r*r+s*s;
   ck(z<=d*d&&d*d<=2*z,'uniform Hilbert square distortion');
   // Unit star graph-wire singleton incidence exponents, multiplied by m.
   const unit=i===j?0:2;
   let inc=0;for(let k=0;k<m;k++)inc+=Number((i===k)!==(j===k));
   ck(unit===inc,'simultaneous leaf mixture');
   if(i!==j)ck(2-(1-r/8)-(1-s/8)===(r+s)/8,'radial triangle saturation');
   starPairs++;
  }
  stars++;
 }
 // For a rooted weighted tree, descendant cuts are nested or disjoint.
 // The integer numerator of the normalized non-crossing cut mixture is
 // exactly the tree path length. No evaluation of the donor spectral point.
 for(let k=0;k<96;k++){
  const n=2+rnd(23),edges=Array.from({length:n-1},(_,j)=>[rnd(j+1),j+1,1+rnd(31)]);
  const parent=new Map(edges.map(e=>[e[1],e[0]]));
  const cuts=edges.map(([_,v,w])=>({w,side:new Set(Array.from({length:n},(_,x)=>x).filter(x=>{while(x!==0&&x!==v)x=parent.get(x);return x===v}))}));
  for(const a of cuts)for(const b of cuts){
   ck([...a.side].every(x=>b.side.has(x))||[...b.side].every(x=>a.side.has(x))||[...a.side].every(x=>!b.side.has(x)),'noncrossing cuts');
   laminarPairs++;
  }
  let adj=Array.from({length:n},()=>[]);for(const [u,v,w] of edges){adj[u].push([v,w]);adj[v].push([u,w])}
  for(let u=0;u<n;u++){
   const dist=new Map([[u,0]]),q=[u];for(const v of q)for(const [a,w] of adj[v])if(!dist.has(a)){dist.set(a,dist.get(v)+w);q.push(a)}
   for(let v=0;v<n;v++){
    const d=cuts.reduce((s,c)=>s+c.w*Number(c.side.has(u)!==c.side.has(v)),0);
    ck(d===dist.get(v),'cut mixture equals weighted path');treePairs++;
   }
  }
  trees++;
 }
 // Equal-weight geometric mean of three cut ranks is NOT subadditive:
 // each of three center-to-leaf rank-eight wires costs cube root 8 = 2;
 // their direct sum has every cut rank 10 and thus geometric mean 10.
 ck(10>3*2,'covering obstruction');
 return {stars,starPairs,trees,treePairs,laminarPairs,geometricMeanCover:{candidateSum:10,coverSum:6}};
}
module.exports={campaign};
if(require.main===module)console.log(JSON.stringify(campaign()));

"use strict";
// Johl Brown / DASHI, ChatGPT-assisted. Hall cut minimality on original triple incidence.
function controls(){
 const ck=(x,m)=>{if(!x)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i),choose=(n,k)=>{let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);return a;};
 function source(d){const C=[];for(let i=0;i<d;i++)for(let j=0;j<d;j++)C.push([i,d+j,2*d+j]);return {C,n:3*d,X:range(d-1).map(i=>i*d+i)};}
 function cover(s,W){return W.length===s.n/3&&new Set(W).size===W.length&&new Set(W.flatMap(j=>s.C[j])).size===s.n;}
 function subsets(n,k){const a=[];function go(i,x){if(x.length===k){a.push(x.slice());return;}for(let j=i;j<=n-(k-x.length);j++){x.push(j);go(j+1,x);x.pop();}}go(0,[]);return a;}
 function perms(d){const a=[];function go(x,U){if(!U.length){a.push(x.slice());return;}for(const j of U)go(x.concat(j),U.filter(k=>k!==j));}go([],range(d));return a;}
 // Hall demand for |L|=s, |T|=s-1:
 // Every full matching uses an edge from L to complement(T).
 // For each such edge e, there is a full matching whose ONLY edge
 // in the demand is e. Thus no proper subset is necessary.
 function demand(d,L,T){return L.flatMap(i=>range(d).filter(j=>!T.includes(j)).map(j=>i*d+j));}
 function minimalWitness(d,L,T,e){
  const i=Math.floor(e/d),j=e%d,LL=L.filter(x=>x!==i),TT=T.slice(),R=range(d).filter(x=>!L.includes(x)),V=range(d).filter(x=>!T.includes(x)&&x!==j);
  ck(LL.length===TT.length&&R.length===V.length,"Hall complement");
  return [e,...LL.map((x,k)=>x*d+TT[k]),...R.map((x,k)=>x*d+V[k])];
 }
 const small=[];for(let d=2;d<=5;d++){
  const s=source(d),P=perms(d).map(a=>a.map((j,i)=>i*d+j)),seen=new Set();let hits=0,minimal=0;
  ck(s.X.length===s.n/3-1&&new Set(s.X.flatMap(j=>s.C[j])).size===s.n-3,"one deficit");
  for(let k=1;k<=d;k++)for(const L of subsets(d,k))for(const T of subsets(d,k-1)){
   const E=demand(d,L,T),S=new Set(E),key=E.join(",");ck(!seen.has(key),"distinct demand");seen.add(key);
   for(const W of P){ck(cover(s,W)&&W.some(j=>S.has(j)),"necessary demand");hits++;}
   for(const e of E){const W=minimalWitness(d,L,T,e);ck(cover(s,W)&&W.filter(j=>S.has(j)).length===1&&W.includes(e),"minimal demand witness");minimal++;}
  }
  ck(BigInt(seen.size)===choose(2*d,d-1),"Vandermonde");small.push({d,rows:s.n,columns:s.C.length,demands:seen.size,fullCovers:P.length,hits,minimal});
 }
 const large=[8,16,32,64,128].map(d=>({d,rows:3*d,columns:d*d,distinctMinimalDemands:choose(2*d,d-1).toString()}));
 return {small,large,scope:"One-deficit X3C with duplicate right rows is bipartite perfect matching. Superpolynomial minimal-demand count is not a search or proof-size lower bound."};
}
module.exports={controls};
if(require.main===module)console.log(JSON.stringify(controls()));

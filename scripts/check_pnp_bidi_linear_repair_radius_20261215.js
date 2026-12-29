"use strict";
// Johl Brown / DASHI, agent-assisted. Exact connected shifted-chain negative control.
function controls(){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 function source(k){
  const C=Array.from({length:k},(_,i)=>[3*i,3*i+1,3*i+2]);
  for(let i=0;i<k-1;i++)C.push([3*i,3*i+1,3*(i+1)+2]);
  const X=Array.from({length:k-1},(_,i)=>k+i),W=Array.from({length:k},(_,i)=>i),Y=X.concat(k-1);
  return {C,n:3*k,X,W,Y};
 }
 const small=[],large=[];
 for(const k of [2,3,4,5,6,7,8,16,32,64,128,256]){
  const {C,n,X,W,Y}=source(k),cover=a=>a.length===k&&new Set(a.flatMap(j=>C[j])).size===n;
  ck(cover(W)&&new Set(X.flatMap(j=>C[j])).size===n-3,"one deficit");
  const count=Array(n).fill(0);for(const j of Y)for(const r of C[j])count[r]++;
  const holes=count.flatMap((x,r)=>x===0?[r]:[]),overlap=count.flatMap((x,r)=>x===2?[r]:[]);
  ck(holes.length===1&&holes[0]===2&&overlap.length===1&&overlap[0]===n-1&&count.every(x=>x<=2),"defect two");
  // Constructive uniqueness by backward row ownership.
  // At last block, row a_{k-1} only has W_{k-1}. Once W_i
  // is paid, X_{i-1} conflicts at c_i, so row a_{i-1}
  // can only be paid by W_{i-1}.
  const forced=[],forbidden=new Set();
  for(let i=k-1;i>=0;i--){
   const payers=C.flatMap((a,j)=>a.includes(3*i)&&!forbidden.has(j)?[j]:[]);
   ck(payers.length===1&&payers[0]===i,"forced original payer");forced.push(i);
   for(let j=0;j<C.length;j++)if(j!==i&&C[j].some(r=>C[i].includes(r)))forbidden.add(j);
  }
  ck(cover(forced)&&Y.filter(j=>!forced.includes(j)).length===k-1,"unique radius");
  if(k<=8){let exact=0,subsets=0;for(let b=0;b<2**C.length;b++){subsets++;const a=C.map((_,j)=>j).filter(j=>b>>j&1);if(cover(a)){exact++;ck(a.every(j=>W.includes(j)),"unique endpoint");}}ck(exact===1,"oracle");small.push({k,rows:n,columns:C.length,subsets,exact,release:k-1});}
  else large.push({k,rows:n,columns:C.length,defect:2,forcedRows:k,release:k-1});
 }
 return {small,large,scope:"Distinct original triples, connected one-deficit source, unique full cover and constant two-row defect. Linear required release radius is not an algorithmic lower bound."};
}
module.exports={controls};
if(require.main===module)console.log(JSON.stringify(controls()));

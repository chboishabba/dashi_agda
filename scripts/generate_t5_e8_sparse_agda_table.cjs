// Johl Brown / DASHI. Native basis-order sparse acceleration data.
const fs=require('node:fs'),path=require('node:path');
const {build}=require('./check_t5_antipodal5_e8_chevalley.cjs');
function generate(source,indexed,build){
 const {assert:ok,key,labelIndex,T,N}=build(source),tr={zer:0,pos:1,neg:2};
 const order=[...indexed.split("rootLabels =")[1].split("basisForward :")[0].matchAll(/\(([^()]*∷ᵥ \[\]ᵥ)\)/g)].map(m=>labelIndex.get(key([...m[1].matchAll(/(zer|pos|neg)/g)].map(x=>tr[x[1]]))));
 ok(order.length===240&&new Set(order).size===240&&!order.includes(undefined),"native order");
 order.push(...Array.from({length:8},(_,i)=>240+i));const rev=new Map(order.map((x,i)=>[x,i]));
 const table=order.map(i=>order.map(j=>T[i][j].map(([k,v])=>[rev.get(k),v]).sort((a,b)=>a[0]-b[0])));
 const rows=table.map(row=>row.flatMap((ts,j)=>ts.length?[[j,ts]]:[]));
 const active=rows.map(row=>row.map(([j])=>j));
 for(let i=0;i<N;i++)for(let m=0;m<N;m++)ok(!!table[i][m].length===active[m].includes(i),"transpose support");
 let paths=0;const classes=new Set(),acc=new Int32Array(N);
 for(let j=0;j<N;j++)for(const [k,ts] of rows[j])for(const [m] of ts)for(const i of active[m]){
  let touched=[];for(const [a,b,c] of [[i,j,k],[j,k,i],[k,i,j]])for(const [q,v] of table[b][c])for(const [r,w] of table[a][q]){acc[r]+=v*w;touched.push(r)}
  for(const r of touched){ok(acc[r]===0,"path Jacobi");acc[r]=0}paths++;
  classes.add([[i,j,k],[j,k,i],[k,i,j]].map(x=>x.join(",")).sort()[0]);
 }
 ok(paths===1079904&&classes.size===500704,"path inventory");
 // Reverse test: every ordered triple with a potential nested term
 // must hit one of the cyclic classes in the compressed path audit.
 const has=(i,j,k)=>table[j][k].some(([m])=>table[i][m].length!==0);
 let covered=0,empty=0;
 for(let i=0;i<N;i++)for(let j=0;j<N;j++)for(let k=0;k<N;k++){
  if(has(i,j,k)||has(j,k,i)||has(k,i,j)){
   ok(classes.has([[i,j,k],[j,k,i],[k,i,j]].map(x=>x.join(",")).sort()[0]),"omitted active triple");
   covered++;
  }else empty++;
 }
 ok(covered===1502112&&empty===13750880,"complete support partition");
 // Negative controls: missing incidence cannot be admitted, and a
 // corrupted single structure coefficient must break a Jacobi path.
 const first=rows.findIndex(row=>row.length>0),missing=rows[first][0][0];
 ok(active[first].slice(1).includes(missing)===false&&table[missing][first].length>0,"missing-support control");
 let mutation=null;
 outer:for(let j=0;j<N;j++)for(const [k,ts] of rows[j])for(const [m] of ts)for(const i of active[m]){
  const [q,v]=table[j][k][0];
  if(!table[i][q].length)continue;
  const [[l,w]]=table[i][q];
  // Change precisely C_jk^q and recompute the entire cyclic expression.
  // A repeated index could cancel the perturbation, so require distinct labels.
  if(new Set([i,j,k,q]).size!==4)continue;
  const delta=new Int32Array(N);
  for(const [a,b,c] of [[i,j,k],[j,k,i],[k,i,j]])for(const [p,v0] of table[b][c])for(const [r,w0] of table[a][p]){
   const v1=v0+Number(b===j&&c===k&&p===q);
   const w1=w0+Number(a===j&&p===k&&r===q);
   delta[r]+=v1*w1;
  }
  if(delta.some(x=>x!==0)){mutation={i,j,k,q};break outer}
 }
 ok(mutation!==null,"corrupted coefficient control");

 const z=x=>x<0?`(- (+ ${-x}))`:`(+ ${x})`;
 const raw=ts=>ts.map(([k,v])=>`(${k} , ${z(v)}) ∷ `).join("")+"[]";
 const tree=(entries,value)=>{if(!entries.length)return "empty";const mid=entries.length>>1,[k,v]=entries[mid];return `(node ${k} ${value(v)} ${tree(entries.slice(0,mid),value)} ${tree(entries.slice(mid+1),value)})`};
 const data=`module DASHI.Cognition.Teleodynamics.T5E8SparseJacobiTableExact where

-- Johl Brown / DASHI: generated acceleration table, indexed by the
-- actual native basis order. Classical E8 bracket and root construction
-- retain Frenkel--Kac, Conway--Sloane and Manivel prior art.
-- No proof or external receipt is imported as an axiom.
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_; _<_)
open import Agda.Builtin.Bool using (true; false)
open import Data.Integer using (ℤ; +_; -_)
open import Data.List.Base as L using (List; []; _∷_; _++_)
open import Data.Product using (_×_; _,_)
import DASHI.Cognition.Teleodynamics.T5Antipodal5E8FreeModuleExact as F
import DASHI.Cognition.Teleodynamics.T5Antipodal5E8IndexedBasisExact as B
import DASHI.Cognition.Teleodynamics.T5Antipodal5E8NativePhaseCubeExact as Native
open import Data.Sum.Base using (inj₁; inj₂)
open import Agda.Builtin.Equality using (refl)

data Tree (A : Set) : Set where
  empty : Tree A
  node : Nat → A → Tree A → Tree A → Tree A

get : {A : Set} → A → Nat → Tree A → A
get fallback n empty = fallback
get fallback n (node k v l r) with n == k
... | true = v
... | false with n < k
...   | true = get fallback n l
...   | false = get fallback n r

keys : {A : Set} → Tree A → List Nat
keys empty = []
keys (node k v l r) = keys l ++ (k ∷ keys r)

Raw : Set
Raw = List (Nat × ℤ)

${rows.map((row,i)=>`row${i} : Tree Raw\nrow${i} = ${tree(row,ts=>"("+raw(ts)+")")}\n`).join("\n")}
table : Tree (Tree Raw)
table = ${tree(rows.map((_,i)=>[i,i]),i=>"row"+i)}

coordTable : Tree F.Coordinate
coordTable = ${tree(Array.from({length:248},(_,i)=>[i,i]),i=>i<240?`(inj₁ (B.rootIndex ${i} refl))`:`(inj₂ (Native.${["blockSecondAxis","blockFirstAxis","blockSameSign","blockOppositeSign"][(i-240)>>1]} , ${(i-240)%2?"true":"false"}))`)}

coord : Nat → F.Coordinate
coord n = get (inj₁ (B.rootIndex 0 refl)) n coordTable

fast : F.Coordinate → F.Coordinate → F.Sparse
fast i j = L.map (λ { (k , c) → coord k , c })
  (get [] (F.code j) (get empty (F.code i) table))

active : F.Coordinate → List F.Coordinate
active m = L.map coord (keys (get empty (F.code m) table))
`;
 return {data,paths,covered,empty,mutation,cyclicClasses:classes.size,entries:rows.reduce((s,r)=>s+r.length,0)};
}
const root=path.join(__dirname,'..');
const r=generate(fs.readFileSync(path.join(__dirname,'check_tetracode_e8_explicit_map.py'),'utf8'),fs.readFileSync(path.join(root,'DASHI/Cognition/Teleodynamics/T5Antipodal5E8IndexedBasisExact.agda'),'utf8'),build);
if(process.argv.includes('--check')){if(fs.readFileSync(path.join(root,'DASHI/Cognition/Teleodynamics/T5E8SparseJacobiTableExact.agda'),'utf8')!==r.data)throw Error('table drift');console.log(JSON.stringify({paths:r.paths,covered:r.covered,empty:r.empty,mutation:r.mutation,cyclicClasses:r.cyclicClasses,entries:r.entries}));}else process.stdout.write(r.data);

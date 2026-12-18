// Johl Brown / DASHI: reproduce original Weyl Tits action data in native order.
const fs=require('node:fs'),path=require('node:path');
const {build}=require('./check_t5_antipodal5_e8_chevalley.cjs');
const {groupOrder}=require('./check_t5_e8_joint_weyl_lift.cjs');
const {audit:coxeterAudit}=require('./check_e8_coxeter_golden_phase_weld.cjs');
const {liftAudit}=require('./check_t5_antipodal5_e8_rotation_lift.cjs');
const {crossAudit}=require('./check_t5_e8_tetracode_coxeter_crosschart.cjs');
const {weylAudit}=require('./check_t5_e8_original_weyl_tits_lift.cjs');
function generate(tSource,owner,normalizer,centralizerSource,indexed,build,groupOrder,coxeterAudit,liftAudit,crossAudit,weylAudit){
 const t=build(tSource),w=weylAudit(tSource,owner,normalizer,build,groupOrder,coxeterAudit,liftAudit,crossAudit,true,centralizerSource),tr={zer:0,pos:1,neg:2};
 const order=[...indexed.split("rootLabels =")[1].split("basisForward :")[0].matchAll(/\(([^()]*∷ᵥ \[\]ᵥ)\)/g)].map(m=>t.labelIndex.get(t.key([...m[1].matchAll(/(zer|pos|neg)/g)].map(x=>tr[x[1]]))));
 t.assert(order.length===240&&new Set(order).size===240&&!order.includes(undefined),"native root order");
 order.push(...Array.from({length:8},(_,i)=>240+i));const rev=new Map(order.map((v,i)=>[v,i]));
 const rows=w.actions.map(A=>order.map(i=>A[i].map(([j,v])=>[rev.get(j),v]).sort((a,b)=>a[0]-b[0])));
 const z=x=>x<0?`(- (+ ${-x}))`:`(+ ${x})`,raw=ts=>ts.map(([k,v])=>`(${k} , ${z(v)}) ∷ `).join("")+"[]";
 const tree=(entries,value)=>{if(!entries.length)return "D.empty";const mid=entries.length>>1,[k,v]=entries[mid];return `(D.node ${k} ${value(v)} ${tree(entries.slice(0,mid),value)} ${tree(entries.slice(mid+1),value)})`};
 const data=`module DASHI.Cognition.Teleodynamics.T5E8OriginalWeylActionDataExact where

-- Johl Brown / DASHI: native basis data from original E8 Weyl owner
-- PR #1098 and exceptional_e8_centralizer_transport.py.
-- Classical Tits, Chevalley and Frenkel--Kac constructions retain credit.
-- Columns are THREE TIMES the original rational Tits representatives.
-- No proof acceptance inferred from generated data.
open import Agda.Builtin.Nat using (Nat)
open import Data.Integer using (ℤ; +_; -_)
open import Data.List.Base as L using (List; []; _∷_)
open import Data.Product using (_×_; _,_)
import DASHI.Cognition.Teleodynamics.T5Antipodal5E8FreeModuleExact as F
import DASHI.Cognition.Teleodynamics.T5E8SparseJacobiTableExact as D

${rows.map((row,i)=>`reflection${i} : D.Tree D.Raw\nreflection${i} = ${tree(row.map((ts,i)=>[i,ts]),ts=>"("+raw(ts)+")")}\n`).join("\n")}
actors : D.Tree (D.Tree D.Raw)
actors = ${tree(rows.map((_,i)=>[i,i]),i=>"reflection"+i)}

column : Nat → F.Coordinate → F.Sparse
column a i = L.map (λ { (k , c) → D.coord k , c })
  (D.get [] (F.code i) (D.get D.empty a actors))

-- Original simple roots in the actual indexed root-list order.
simpleRootCodes : List Nat
simpleRootCodes = ${w.si.map(i=>rev.get(i)).join(" ∷ ")} ∷ []
`;
 return {data,receipt:w.receipt,terms:rows.flat(1).reduce((s,x)=>s+x.length,0)};
}
const root=path.join(__dirname,'..'),read=p=>fs.readFileSync(path.join(root,p),'utf8');
const r=generate(read('scripts/check_tetracode_e8_explicit_map.py'),read('scripts/exceptional_e8_centralizer_transport.py'),read('DASHI/Cognition/Teleodynamics/ExceptionalE8NormalizerE6ProjectiveActionExact.agda'),read('DASHI/Cognition/Teleodynamics/ExceptionalE8Order3CentralizerTransportExact.agda'),read('DASHI/Cognition/Teleodynamics/T5Antipodal5E8IndexedBasisExact.agda'),build,groupOrder,coxeterAudit,liftAudit,crossAudit,weylAudit);
if(process.argv.includes('--check')){if(read('DASHI/Cognition/Teleodynamics/T5E8OriginalWeylActionDataExact.agda')!==r.data)throw Error('source drift');console.log(JSON.stringify({terms:r.terms,receipt:r.receipt}));}else process.stdout.write(r.data);

// Johl Brown / DASHI: original U carry in the integral cyclotomic chart.
const fs=require('node:fs'),path=require('node:path');
function generate(chart,owner,history){
 const U=JSON.parse(owner.match(/U = np.array\((\[[\s\S]*?\])\s*,\s*dtype=int\)/)[1].replace(/,\s*\]/g,"]")),mm=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,v,i)=>s+v*b[i][j],0))),mod=x=>(x%3+3)%3;
 const I=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j))),red=a=>{let x=a.slice();while(x.length>4){let k=x.length-1,n=x.pop();for(const [i,a] of [[0,-1],[1,1],[2,-1],[3,1]])x[k-4+i]+=a*n}return x},tr=a=>a[0].map((_,i)=>a.map(r=>r[i])),M=tr(I.map(red)).map(r=>r.map(mod)),actual=mm(U,chart.B),K=chart.K, KM=mm(K,M),carry=actual.map((r,i)=>r.map((x,j)=>(x-KM[i][j])/3));if(!carry.flat().every(Number.isInteger))throw Error("carry");
 const vars="abcdefgh",v=i=>({v:i}),c=n=>({c:n}),add=(a,b)=>({op:"+",a,b}),times=(a,b)=>({op:"*",a,b}),vec=I.map((_,i)=>v(i)),z=n=>n<0?`(-[1+ ${-n-1} ])`:`(+ ${n})`,expr=(e,sol=false)=>e.v!==undefined?vars[e.v]:e.c!==undefined?(sol?`con ${z(e.c)}`:z(e.c)):`(${expr(e.a,sol)} ${sol?":"+e.op:e.op} ${expr(e.b,sol)})`;
 const lin=(r,x)=>{let a=r.flatMap((k,i)=>k===0?[]:[k===1?x[i]:times(c(k),x[i])]);return a.length?a.reduce(add):c(0)},app=(M,x)=>M.map(r=>lin(r,x)),b=app(chart.B,vec),re=app(M,vec),raw=app(K,re),lhs=app(U,b),ca=app(carry,vec),rhs=raw.map((r,i)=>add(r,times(c(3),ca[i]))),vs=vars.split("").join(" ");
 const te=e=>e.v!==undefined?`(R.res ${vars[e.v]})`:e.c===0?"zer":e.op==="+"?`(${te(e.a)} P.⊕ ${te(e.b)})`:`(P.neg3 ${te(e.b)})`;
 const rp=e=>e.v!==undefined||e.c===0?"refl":e.op==="+"?`(trans (R.resAdd ${expr(e.a)} ${expr(e.b)}) (cong₂ P._⊕_ ${rp(e.a)} ${rp(e.b)}))`:`(trans (R.resDouble ${expr(e.b)}) (cong P.neg3 ${rp(e.b)}))`;
 // Prove original residue through the integer carry rather than exhaustive integer state enumeration.
 const qp=app(K,[v(0),v(1),v(2),v(3)]);
 let code=`module DASHI.Cognition.Teleodynamics.T5E8CoxeterOriginalResidueExact where

-- Johl Brown / DASHI: actual U on the original cyclic chart factors via
-- Phi10 reduction with a literal integer carry. Existing F81 owner used.
-- Classical cyclotomic reduction retained; source-written only.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import DASHI.Algebra.Trit using (Trit; zer; pos; neg)
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Cognition.Teleodynamics.T5E8CoxeterCyclotomicChartExact as C
import DASHI.Cognition.Teleodynamics.T5E8CoxeterTraceResidueExact as F
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H
import DASHI.Cognition.Teleodynamics.T5E8OriginalResidueExact as R
import DASHI.Cognition.Teleodynamics.T5E8OriginalFieldTraceExact as Field
import DASHI.Cognition.Teleodynamics.ExceptionalE6E8PluckerDualityExact as P
open E using (v8)

reduceInteger : C.Lattice → H.V4 ℤ
reduceInteger (v8 ${vs}) = H.v4
  ${re.map(e=>expr(e)).join("\n  ")}

reduce10 : C.Lattice → P.Symplectic4
reduce10 x = R.res4 (reduceInteger x)

rawInteger : H.V4 ℤ → H.V4 ℤ
rawInteger (H.v4 a b c d) = H.v4
  ${qp.map(e=>expr(e)).join("\n  ")}

rawRead : (x : H.V4 ℤ) → R.res4 (rawInteger x) ≡ F.rawQuotient (R.res4 x)
rawRead (H.v4 a b c d) = P.s4Cong
  ${qp.map(rp).join("\n  ")}

carry : C.Lattice → H.V4 ℤ
carry (v8 ${vs}) = H.v4
  ${ca.map(e=>expr(e)).join("\n  ")}

`;
 // local congruence avoiding assumptions about original projection names
 code=code.replace("P.s4Cong","s4Cong").replace("rawRead :",`s4Cong : ∀ {a b c d e f g h : Trit} →
  a ≡ e → b ≡ f → c ≡ g → d ≡ h → P.s4 a b c d ≡ P.s4 e f g h
s4Cong refl refl refl refl = refl

rawRead :`);
 for(let i=0;i<4;i++)code+=`carryRow${i} : ∀ (${vs} : ℤ) → ${expr(lhs[i])} ≡ ${expr(rhs[i])}\ncarryRow${i} ${vs} = solve 8 (λ ${vs} → ${expr(lhs[i],true)} := ${expr(rhs[i],true)}) refl ${vs}\n\n`;
 code+=`carryExact : (x : C.Lattice) → H.originalU (C.toLattice x) ≡
  H.addCarry (rawInteger (reduceInteger x)) (carry x)
carryExact (v8 ${vs}) = H.v4Cong
  ${Array.from({length:4},(_,i)=>`(carryRow${i} ${vs})`).join("\n  ")}

originalReduction : (x : C.Lattice) → R.originalQuotient (C.toLattice x) ≡ F.rawQuotient (reduce10 x)
originalReduction x = trans (sym (R.uRes (C.toLattice x)))
  (trans (cong R.res4 (carryExact x))
    (trans (sym (R.convertRes (H.addCarry (rawInteger (reduceInteger x)) (carry x))))
      (trans (cong R.convert (H.residue4Carry (rawInteger (reduceInteger x)) (carry x)))
        (trans (R.convertRes (rawInteger (reduceInteger x))) (rawRead (reduceInteger x))))))

normalizedReduction : (x : C.Lattice) →
  F.toField (reduce10 x) ≡ Field.multiply F.seedInverse (R.originalQuotient (C.toLattice x))
normalizedReduction x = trans (F.normalized (reduce10 x))
  (cong (Field.multiply F.seedInverse) (sym (originalReduction x)))
`;
 // Original U expression matches left-associated matrix linear form.
 if(!history.includes("(a + (+ 2) * b + f + h)"))throw Error("U source changed");
 let bal=0;for(const c of code){if(c==="(")bal++;if(c===")")bal--;}if(bal!==0)throw Error("balance");
 return {code,carry,M};
}
const root=path.join(__dirname,'..'),read=p=>fs.readFileSync(path.join(root,p),'utf8');
const source=read('scripts/generate_t5_e8_coxeter_cyclotomic_chart.cjs');
const owner=read('scripts/exceptional_e8_centralizer_transport.py');
const chart=new Function(source.slice(source.indexOf('function generate('),source.indexOf("const root=path.join(__dirname,'..')"))+'return generate')()(owner,read('DASHI/Cognition/Teleodynamics/T5E8DirectionalLatticeExact.agda'),read('DASHI/Cognition/Teleodynamics/T5E8ElserSloaneSourceChartExact.agda'),read('DASHI/Cognition/Teleodynamics/T5E8GoldenQuotientExact.agda'));
const r=generate(chart,owner,read('DASHI/Cognition/Teleodynamics/T5E8RamifiedHistoryExact.agda'));
if(process.argv.includes('--check')){if(read('DASHI/Cognition/Teleodynamics/T5E8CoxeterOriginalResidueExact.agda')!==r.code)throw Error('source drift');console.log(JSON.stringify({carry:r.carry,M:r.M}));}else process.stdout.write(r.code);

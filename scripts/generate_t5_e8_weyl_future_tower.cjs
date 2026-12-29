// Johl Brown / DASHI: original lattice all-depth future kernel generator.
const fs=require('node:fs'),path=require('node:path');
function generate(owner,directional,futureSource,normalizer){
 const I=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j))),edges=[...owner.match(/edges = \((.*)\)/)[1].matchAll(/\((\d+),(\d+)\)/g)].map(m=>[+m[1],+m[2]]),G=I.map((row,i)=>row.map((v,j)=>2*v-Number(edges.some(([a,b])=>a===i&&b===j||b===i&&a===j)))),S=I.map((_,k)=>I.map((row,i)=>row.map((v,j)=>v-(i===k?G[k][j]:0))));
 const mul=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,v,k)=>s+v*b[k][j],0))),key=a=>JSON.stringify(a),eq=(a,b)=>key(a)===key(b),ok=(x,m)=>{if(!x)throw Error(m)},word=xs=>xs.reduce((r,i)=>mul(S[i],r),I),pow=(m,n)=>Array.from({length:n}).reduce(v=>mul(m,v),I);
 const W=pow(word([0,1,2,3,4,5,6,7]),10),D=I.map((r,i)=>r.map((v,j)=>v-W[i][j])),M=word([0,1,2,3]),V=W.map(r=>r.map(x=>-x)),T=pow(W,2).map(r=>r.map(x=>-x));
 ok(eq(mul(V,T),I)&&eq(mul(T,V),I)&&eq(mul(D,D),V.map(r=>r.map(x=>3*x))),"actual unit identities");
 const vs="abcdefgh",v=i=>({v:i}),c=n=>({c:n}),add=(a,b)=>({op:"+",a,b}),times=(a,b)=>({op:"*",a,b}),vec=[...vs].map((_,i)=>v(i)),z=n=>n<0?`(-[1+ ${-n-1} ])`:`(+ ${n})`;
 const parse=(name)=>{const start=directional.indexOf("\n"+name+" (v8 a b c d e f g h) = v8\n");ok(start>=0,"missing "+name);const s=directional.slice(start).split("\n\n")[0].split("\n").slice(2).join(" ");const tokens=s.match(/\(|\)|[^\s()]+/g);let i=0;function read(){let x=tokens[i++];if(vs.includes(x)&&x.length===1)return v(vs.indexOf(x));ok(x==="(","parse");let op=tokens[i++],e;if(op==="Z.+")e=c(+tokens[i++]);else if(op==="Z.-"){const q=read();ok(q.c!==undefined,"neg");e=c(-q.c)}else{ok(op==="Z._+_"||op==="Z._*_","op");let a=read(),b=read();e=op==="Z._+_"?add(a,b):times(a,b)}ok(tokens[i++]===")","close");return e}let es=[];while(i<tokens.length)es.push(read());return es};
 const dExpr=parse("refineZ"),wExpr=parse("phaseZ");
 const lin=(r,x)=>{const ts=r.flatMap((a,i)=>a===0?[]:[a===1?x[i]:times(c(a),x[i])]);return ts.length?ts.reduce(add):c(0)},app=(m,x)=>m.map(r=>lin(r,x)),mExpr=app(M,vec),tExpr=app(T,vec),unitExpr=wExpr.map(e=>times(c(-1),e)),scale=(es,k)=>es.map(e=>times(c(k),e)),addVec=(a,b)=>a.map((x,i)=>add(x,b[i])),other=vec.map((_,i)=>v(i+8));
 const subst=(es,x)=>es.map(e=>{function f(e){return e.v!==undefined?x[e.v]:e.c!==undefined?e:{op:e.op,a:f(e.a),b:f(e.b)}}return f(e)});
 const expr=(e,sol=false)=>e.v!==undefined?"abcdefghijklmnop"[e.v]:e.c!==undefined?(sol?`con ${z(e.c)}`:z(e.c)):`(${expr(e.a,sol)} ${sol?":"+e.op:e.op} ${expr(e.b,sol)})`;
 const names=n=>"abcdefghijklmnop".slice(0,n).split("").join(" ");
 const vproof=(name,stmt,left,right,n)=>left.map((e,i)=>`${name}${i} : ∀ (${names(n)} : ℤ) → ${expr(e)} ≡ ${expr(right[i])}\n${name}${i} ${names(n)} = solve ${n} (λ ${names(n)} → ${expr(e,true)} := ${expr(right[i],true)}) refl ${names(n)}\n`).join("\n")+`${name} : ${stmt}\n${name} (v8 ${names(8)})${n===16?" (v8 i j k l m n o p)":""} = v8Cong\n  ${left.map((_,i)=>`(${name}${i} ${names(n)})`).join("\n  ")}\n`;
 ok(futureSource.includes(mExpr.map(e=>expr(e)).join("\n  ")),"future exact donor");ok(normalizer.includes(tExpr.map(e=>expr(e)).join("\n  ")),"inverse unit exact donor");
 let code=`module DASHI.Cognition.Teleodynamics.T5E8WeylFutureTowerExact where

-- Johl Brown / DASHI: exact all-depth joint future-observer kernel.
-- Reuses original E8/Weyl, directional lattice, Fourier ideal history,
-- normalizer and original mod3 joint decoder; classical linear algebra.
-- No identification with finite field ring multiplication or social physics.
-- Source-written; Agda acceptance separate.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
import Data.Integer.Properties as Z
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H
import DASHI.Cognition.Teleodynamics.T5E8OriginalResidueExact as R
import DASHI.Cognition.Teleodynamics.T5E8NormalizerHistoryExact as N
import DASHI.Cognition.Teleodynamics.T5E8WeylFutureObservationExact as F
import DASHI.Cognition.Teleodynamics.ExceptionalE8Order3SameObjectSymplecticExact as U
open E using (v8; v8Cong; a₀; b₀; c₀; d₀; e₀; f₀; g₀; h₀)

Lattice : Set
Lattice = H.Lattice

zeroL : Lattice
zeroL = v8 (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)

triple : Lattice → Lattice
triple = N.scaleZ (+ 3)

unit : Lattice → Lattice
unit x = N.scaleZ (-[1+ 0 ]) (E.phaseZ x)

unitInverse : Lattice → Lattice
unitInverse = N.twistZ

`;
 code+=vproof("unitLeft","(x : Lattice) → unit (unitInverse x) ≡ x",subst(unitExpr,tExpr),vec,8);
 code+=vproof("unitRight","(x : Lattice) → unitInverse (unit x) ≡ x",app(T,unitExpr),vec,8);
 code+=vproof("refineDouble","(x : Lattice) → E.refineZ (E.refineZ x) ≡ triple (unit x)",subst(dExpr,dExpr),scale(unitExpr,3),8);
 code+=vproof("unitTriple","(x : Lattice) → unit (triple x) ≡ triple (unit x)",subst(unitExpr,scale(vec,3)),scale(unitExpr,3),8);
 code+=vproof("refineTriple","(x : Lattice) → E.refineZ (triple x) ≡ triple (E.refineZ x)",subst(dExpr,scale(vec,3)),scale(dExpr,3),8);
 code+=vproof("futureTriple","(x : Lattice) → F.future (triple x) ≡ triple (F.future x)",app(M,scale(vec,3)),scale(mExpr,3),8);
 code+=vproof("futureAdd","(x y : Lattice) → F.future (H.addZ x y) ≡ H.addZ (F.future x) (F.future y)",app(M,addVec(vec,other)),addVec(mExpr,app(M,other)),16);
 code+=`
triplePower : Nat → Lattice → Lattice
triplePower zero x = x
triplePower (suc k) x = triple (triplePower k x)

unitPower : Nat → Lattice → Lattice
unitPower zero x = x
unitPower (suc k) x = unit (unitPower k x)

inversePower : Nat → Lattice → Lattice
inversePower zero x = x
inversePower (suc k) x = inversePower k (unitInverse x)

unitCancel : (k : Nat) (x : Lattice) → unitPower k (inversePower k x) ≡ x
unitCancel zero x = refl
unitCancel (suc k) x = trans (cong unit (unitCancel k (unitInverse x))) (unitLeft x)

evenDepth : Nat → Nat
evenDepth zero = zero
evenDepth (suc k) = suc (suc (evenDepth k))

commuteTriple : (f : Lattice → Lattice) →
  ((x : Lattice) → f (triple x) ≡ triple (f x)) →
  (k : Nat) (x : Lattice) → f (triplePower k x) ≡ triplePower k (f x)
commuteTriple f comm zero x = refl
commuteTriple f comm (suc k) x = trans (comm (triplePower k x))
  (cong triple (commuteTriple f comm k x))

evenFactor : (k : Nat) (x : Lattice) →
  H.powerD (evenDepth k) x ≡ triplePower k (unitPower k x)
evenFactor zero x = refl
evenFactor (suc k) x = trans (refineDouble (H.powerD (evenDepth k) x))
  (trans (cong (λ q → triple (unit q)) (evenFactor k x))
    (cong triple (commuteTriple unit unitTriple k (unitPower k x))))

evenLift : (k : Nat) (x : Lattice) →
  H.powerD (evenDepth k) (inversePower k x) ≡ triplePower k x
evenLift k x = trans (evenFactor k (inversePower k x))
  (cong (triplePower k) (unitCancel k x))

oddFactor : (k : Nat) (x : Lattice) →
  H.powerD (suc (evenDepth k)) x ≡ triplePower k (E.refineZ (unitPower k x))
oddFactor k x = trans (cong E.refineZ (evenFactor k x))
  (commuteTriple E.refineZ refineTriple k (unitPower k x))

oddLift : (k : Nat) (x : Lattice) →
  H.powerD (suc (evenDepth k)) (inversePower k x) ≡ triplePower k (E.refineZ x)
oddLift k x = trans (oddFactor k (inversePower k x))
  (cong (λ q → triplePower k (E.refineZ q)) (unitCancel k x))

tripleStep : (k : Nat) (x : Lattice) →
  triplePower k (triple x) ≡ triplePower (suc k) x
tripleStep zero x = refl
tripleStep (suc k) x = cong triple (tripleStep k x)

oddTripleLift : (k : Nat) (x : Lattice) →
  H.powerD (suc (evenDepth k)) (inversePower k (E.refineZ (unitInverse x))) ≡
    triplePower (suc k) x
oddTripleLift k x = trans (oddLift k (E.refineZ (unitInverse x)))
  (trans (cong (triplePower k) (refineDouble (unitInverse x)))
    (trans (cong (λ q → triplePower k (triple q)) (unitLeft x)) (tripleStep k x)))

cancelAdd : ∀ a b c → a + b ≡ a + c → b ≡ c
cancelAdd a b c eq =
  trans (sym (solve 2 (λ a b → con (-[1+ 0 ]) :* a :+ (a :+ b) := b) refl a b))
    (trans (cong (λ q → (-[1+ 0 ]) * a + q) eq)
      (solve 2 (λ a c → con (-[1+ 0 ]) :* a :+ (a :+ c) := c) refl a c))

addLeftCancel : (x y z : Lattice) → H.addZ x y ≡ H.addZ x z → y ≡ z
addLeftCancel (v8 a b c d e f g h) (v8 i j k l m n o p) (v8 q r s t u v w x) eq =
  v8Cong
    ${Array.from({length:8},(_,i)=>`(cancelAdd ${"abcdefgh"[i]} ${"ijklmnop"[i]} ${"qrstuvwx"[i]} (cong ${"abcdefgh"[i]}₀ eq))`).join("\n    ")}

-- Stdlib integer cancellation at the literal positive multiplier 3.
cancel3 : ∀ x y → (+ 3) * x ≡ (+ 3) * y → x ≡ y
cancel3 x y p = Z.*-cancelʳ-≡ x y (+ 3)
  (trans (Z.*-comm x (+ 3)) (trans p (Z.*-comm (+ 3) y)))

tripleInjective : (x y : Lattice) → triple x ≡ triple y → x ≡ y
tripleInjective (v8 a b c d e f g h) (v8 i j k l m n o p) eq =
  v8Cong
    ${Array.from({length:8},(_,i)=>`(cancel3 ${"abcdefgh"[i]} ${"ijklmnop"[i]} (cong ${"abcdefgh"[i]}₀ eq))`).join("\n    ")}

powerInjective : (k : Nat) (x y : Lattice) → triplePower k x ≡ triplePower k y → x ≡ y
powerInjective zero x y p = p
powerInjective (suc k) x y p = powerInjective k x y
  (tripleInjective (triplePower k x) (triplePower k y) p)

addZero : (x : Lattice) → H.addZ zeroL x ≡ x
addZero (v8 a b c d e f g h) = v8Cong
  ${[...vs].map(x=>`(Z.+-identityˡ ${x})`).join("\n  ")}

typeWitness : Nat → Lattice → Lattice → Set
typeWitness k x y = Σ Lattice (λ z → H.addZ x (triplePower k z) ≡ y)

Joint : Nat → Lattice → Lattice → Set
Joint n x y = (H.digits4 n x ≡ H.digits4 n y) ×
  (H.digits4 n (F.future x) ≡ H.digits4 n (F.future y))

evenWitness : (k : Nat) (x y : Lattice) →
  H.digits4 (evenDepth k) x ≡ H.digits4 (evenDepth k) y → typeWitness k x y
evenWitness k x y p = unitPower k z ,
  trans (cong (H.addZ x) (sym (evenFactor k z))) (H.originalIdealWitness (evenDepth k) x y p)
  where
  z = H.fromPairs (H.tailWitness (evenDepth k) x y)

evenInvariant : (k : Nat) (x y : Lattice) → typeWitness k x y → Joint (evenDepth k) x y
evenInvariant k x y (z , p) =
  sym (trans (cong (H.digits4 (evenDepth k)) (sym p))
    (trans (cong (λ q → H.digits4 (evenDepth k) (H.addZ x q)) (sym (evenLift k z)))
      (H.originalIdealInvariant (evenDepth k) x (inversePower k z)))) ,
  sym (trans (cong (λ q → H.digits4 (evenDepth k) (F.future q)) (sym p))
    (trans (cong (H.digits4 (evenDepth k)) (futureAdd x (triplePower k z)))
      (trans (cong (λ q → H.digits4 (evenDepth k) (H.addZ (F.future x) q))
        (trans (commuteTriple F.future futureTriple k z) (sym (evenLift k (F.future z)))))
        (H.originalIdealInvariant (evenDepth k) (F.future x) (inversePower k (F.future z))))))

quotientZero : (z : Lattice) →
  R.originalQuotient (E.refineZ z) ≡ R.originalQuotient zeroL
quotientZero z = trans
  (cong R.originalQuotient (sym (addZero (E.refineZ z))))
  (R.originalKernelInvariant zeroL z)

oddWitness : (k : Nat) (x y : Lattice) →
  Joint (suc (evenDepth k)) x y → typeWitness (suc k) x y
oddWitness k x y (p , q) with F.jointWitness zeroL r observed
... | v , eq = v ,
  trans (cong (H.addZ x) (sym (tripleStep k v)))
    (trans (cong (λ t → H.addZ x (triplePower k t))
      (trans (sym (addZero (triple v))) eq)) eq1)
  where
  n = suc (evenDepth k)
  z1 = H.fromPairs (H.tailWitness n x y)
  z2 = H.fromPairs (H.tailWitness n (F.future x) (F.future y))
  r = E.refineZ (unitPower k z1)
  s = E.refineZ (unitPower k z2)
  eq1 : H.addZ x (triplePower k r) ≡ y
  eq1 = trans (cong (H.addZ x) (sym (oddFactor k z1))) (H.originalIdealWitness n x y p)
  eq2 : H.addZ (F.future x) (triplePower k s) ≡ F.future y
  eq2 = trans (cong (H.addZ (F.future x)) (sym (oddFactor k z2)))
    (H.originalIdealWitness n (F.future x) (F.future y) q)
  equalScaled : triplePower k (F.future r) ≡ triplePower k s
  equalScaled = addLeftCancel (F.future x) _ _
    (trans (cong (H.addZ (F.future x)) (sym (commuteTriple F.future futureTriple k r)))
      (trans (sym (futureAdd x (triplePower k r)))
        (trans (cong F.future eq1) (sym eq2))))
  fine : F.future r ≡ s
  fine = powerInjective k (F.future r) s equalScaled
  observed : F.observe zeroL ≡ F.observe r
  observed = cong₂ _,_ (sym (quotientZero (unitPower k z1)))
    (trans (sym (quotientZero (unitPower k z2))) (cong R.originalQuotient (sym fine)))

oddInvariant : (k : Nat) (x y : Lattice) → typeWitness (suc k) x y →
  Joint (suc (evenDepth k)) x y
oddInvariant k x y (z , p) =
  sym (trans (cong (H.digits4 n) (sym p))
    (trans (cong (λ q → H.digits4 n (H.addZ x q)) (sym (oddTripleLift k z)))
      (H.originalIdealInvariant n x (lift z)))) ,
  sym (trans (cong (λ q → H.digits4 n (F.future q)) (sym p))
    (trans (cong (H.digits4 n) (futureAdd x (triplePower (suc k) z)))
      (trans (cong (λ q → H.digits4 n (H.addZ (F.future x) q))
        (trans (commuteTriple F.future futureTriple (suc k) z) (sym (oddTripleLift k (F.future z)))))
        (H.originalIdealInvariant n (F.future x) (lift (F.future z))))))
  where
  n = suc (evenDepth k)
  lift : Lattice → Lattice
  lift z = inversePower k (E.refineZ (unitInverse z))

-- Exact whole-tower quotient: at depth 2k, one observation suffices;
-- at depth 2k+1 the two original Weyl observations give 3^(k+1)L.
evenEquivalence : (k : Nat) (x y : Lattice) →
  (Joint (evenDepth k) x y → typeWitness k x y) ×
  (typeWitness k x y → Joint (evenDepth k) x y)
evenEquivalence k x y = (λ { (p , q) → evenWitness k x y p }) , evenInvariant k x y

oddEquivalence : (k : Nat) (x y : Lattice) →
  (Joint (suc (evenDepth k)) x y → typeWitness (suc k) x y) ×
  (typeWitness (suc k) x y → Joint (suc (evenDepth k)) x y)
oddEquivalence k x y = oddWitness k x y , oddInvariant k x y
`;
 // Avoid scope issue with with-expression and local definitions: factor oddWitness through ordinary let/proof helper.
 const start=code.indexOf("oddWitness :"),end=code.indexOf("\noddInvariant :",start);
 const section=code.slice(start,end);
 const sig=section.slice(0,section.indexOf("\noddWitness k"));
 const loc=section.slice(section.indexOf("  where\n")+8);
 const body=`\noddWitness k x y (p , q) = finish (F.jointWitness zeroL r observed)\n  where\n${loc}\n  finish : Σ Lattice (λ z → H.addZ zeroL (triple z) ≡ r) → typeWitness (suc k) x y\n  finish (v , eq) = v ,\n    trans (cong (H.addZ x) (sym (tripleStep k v)))\n      (trans (cong (λ t → H.addZ x (triplePower k t))\n        (trans (sym (addZero (triple v))) eq)) eq1)\n`;
 code=code.slice(0,start)+sig+body+code.slice(end);
 let bal=0;for(const c of code){if(c==="(")bal++;if(c===")")bal--;}ok(bal===0,"balance "+bal);
 return {code,proofRows:7*8};
}
const root=path.join(__dirname,'..'),read=p=>fs.readFileSync(path.join(root,p),'utf8');
const r=generate(read('scripts/exceptional_e8_centralizer_transport.py'),read('DASHI/Cognition/Teleodynamics/T5E8DirectionalLatticeExact.agda'),read('DASHI/Cognition/Teleodynamics/T5E8WeylFutureObservationExact.agda'),read('DASHI/Cognition/Teleodynamics/T5E8NormalizerHistoryExact.agda'));
if(process.argv.includes('--check')){if(read('DASHI/Cognition/Teleodynamics/T5E8WeylFutureTowerExact.agda')!==r.code)throw Error('source drift');console.log(JSON.stringify({proofRows:r.proofRows}));}else process.stdout.write(r.code);

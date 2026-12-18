module DASHI.Cognition.Teleodynamics.T5E8NativeBishopCoxeterReadExact where

-- Johl Brown / DASHI: original integral companion -> actual Bishop
-- primitive eigenmode evaluation, using the existing chart and its
-- exact cyclotomic polynomial. No numerical eigenvectors.
-- Source-written, exact-head Agda acceptance outstanding.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer using (ℤ; +_; -[1+_])
import Data.Integer as Z
import Data.Integer.Properties as ZP
import Real
import RealProperties
import Data.Rational.Base as Q
import Data.Rational.Properties as QP
import Data.Rational.Unnormalised as U
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopMachinFiniteCompositionPolynomialExact as P
import DASHI.Analysis.BishopRationalPolynomialEvaluationExact as A
import DASHI.Analysis.BishopMachinPositiveCompositionCoefficientsExact as Normalize
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Cognition.Teleodynamics.T5E8CoxeterCyclotomicChartExact as Chart
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopCyclotomicModesExact as Modes
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as QComplex
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11
open C using (BishopComplex; _≈C_; _+C_; _*C_; zeroC; oneC; powC; ≈C-refl; ≈C-sym; ≈C-trans; mulCongruent; addCongruent)
open E using (v8)

qZ : ℤ → Q.ℚ
qZ x = Q.fromℚᵘ (U._/_ x 1)

qZAdd : ∀ a b → qZ (Z._+_ a b) ≡ Q._+_ (qZ a) (qZ b)
qZAdd a b =
  trans (QP.fromℚᵘ-cong (U.*≡*
    (trans (ZP.*-identityʳ (Z._+_ a b))
      (sym (trans (ZP.*-identityʳ (Z._+_ (Z._*_ a (+ 1)) (Z._*_ b (+ 1))))
        (cong₂ Z._+_ (ZP.*-identityʳ a) (ZP.*-identityʳ b)))))))
    (Normalize.normAdd (U._/_ a 1) (U._/_ b 1))

qZMul : ∀ a b → qZ (Z._*_ a b) ≡ Q._*_ (qZ a) (qZ b)
qZMul a b = Normalize.normMul (U._/_ a 1) (U._/_ b 1)

polyQ : Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → P.Poly
polyQ a b c d e f g h =
  P.real a ∷ P.real b ∷ P.real c ∷ P.real d ∷ P.real e ∷ P.real f ∷ P.real g ∷ P.real h ∷ []

polyZ : Chart.Lattice → P.Poly
polyZ (v8 a b c d e f g h) = polyQ (qZ a) (qZ b) (qZ c) (qZ d) (qZ e) (qZ f) (qZ g) (qZ h)

reducedQ : Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → P.Poly
reducedQ a b c d e f g h =
  polyQ (Q._*_ (qZ (-[1+ 0 ])) h)
    (Q._+_ a (Q._*_ (qZ (-[1+ 0 ])) h)) b (Q._+_ c h)
    (Q._+_ d h) (Q._+_ e h) f (Q._+_ g (Q._*_ (qZ (-[1+ 0 ])) h))

chartReduced : ∀ a b c d e f g h →
  polyZ (Chart.zetaStep (v8 a b c d e f g h)) ≡ reducedQ (qZ a) (qZ b) (qZ c) (qZ d) (qZ e) (qZ f) (qZ g) (qZ h)
chartReduced a b c d e f g h
  rewrite qZMul (-[1+ 0 ]) h
        | qZAdd a (Z._*_ (-[1+ 0 ]) h)
        | qZAdd c h | qZAdd d h | qZAdd e h
        | qZAdd g (Z._*_ (-[1+ 0 ]) h)
        | qZMul (-[1+ 0 ]) h = refl

-- Finite coefficient identity X p = p_reduced + h Phi30.
-- Every coefficient is proved over arbitrary rational a,...,h.
shiftIdentity : ∀ a b c d e f g h →
  QComplex.zeroC ∷ polyQ a b c d e f g h
  ≡ P.addP (reducedQ a b c d e f g h) (P.scaleP (P.real h) Modes.phi30)
shiftIdentity a b c d e f g h =
  cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (refl)))))))))

read : BishopComplex → Chart.Lattice → BishopComplex
read z x = A.eval (polyZ x) z

companionRead : ∀ z → A.eval Modes.phi30 z ≈C zeroC →
  ∀ x → read z (Chart.zetaStep x) ≈C z *C read z x
companionRead z root (v8 a b c d e f g h) =
  let
    p = polyZ (v8 a b c d e f g h)
    r = reducedQ (qZ a) (qZ b) (qZ c) (qZ d) (qZ e) (qZ f) (qZ g) (qZ h)
    scaled = P.scaleP (P.real (qZ h)) Modes.phi30
    eq = shiftIdentity (qZ a) (qZ b) (qZ c) (qZ d) (qZ e) (qZ f) (qZ g) (qZ h)
    scaledZero = ≈C-trans (A.evalScale (P.real (qZ h)) Modes.phi30 z)
      (≈C-trans (mulCongruent (≈C-refl _) root) (A.mulZeroR _))
    reduced = ≈C-trans (A.evalAdd r scaled z)
      (≈C-trans (addCongruent (≈C-refl (A.eval r z)) scaledZero) (A.addZeroR (A.eval r z)))
  in ≈C-trans (Modes.evalCong z (chartReduced a b c d e f g h))
    (≈C-trans (≈C-sym reduced)
      (≈C-trans (Modes.evalCong z (sym eq)) (A.addZeroL (z *C A.eval p z))))

readPower : ∀ z → A.eval Modes.phi30 z ≈C zeroC →
  ∀ n x → read z (Chart.stepPower n x) ≈C powC z n *C read z x
readPower z root zero x = ≈C-sym (A.mulOneL (read z x))
readPower z root (suc n) x =
  ≈C-trans (companionRead z root (Chart.stepPower n x))
    (≈C-trans (mulCongruent (≈C-refl z) (readPower z root n x))
      (≈C-sym (A.mulAssoc z (powC z n) (read z x))))

readOriginal : BishopComplex → Chart.Lattice → BishopComplex
readOriginal z x = read z (Chart.fromLattice x)

coxeterRead : ∀ z → A.eval Modes.phi30 z ≈C zeroC →
  ∀ x → readOriginal z (Chart.coxeter x) ≈C z *C readOriginal z x
coxeterRead z root x =
  ≈C-trans
    (Modes.evalCong z (cong (λ y → polyZ (Chart.fromLattice (Chart.coxeter y))) (sym (Chart.chartRight x))))
    (≈C-trans
      (Modes.evalCong z (cong (λ y → polyZ (Chart.fromLattice y)) (Chart.coxeterWeld (Chart.fromLattice x))))
      (≈C-trans (Modes.evalCong z (cong polyZ (Chart.chartLeft (Chart.zetaStep (Chart.fromLattice x)))))
        (companionRead z root (Chart.fromLattice x))))

module Native (inputs : Round11.BishopCutset) where
  module M = Modes.Native inputs

  modeRead : Modes.Mode → Chart.Lattice → BishopComplex
  modeRead m = readOriginal (M.mode m)

  actualCoxeterEigenmode : ∀ m x → modeRead m (Chart.coxeter x) ≈C M.mode m *C modeRead m x
  actualCoxeterEigenmode m = coxeterRead (M.mode m) (M.allModePhi30 m)

-- Actual original inflation is the sum of identity and two Coxeter powers.
module IS where
  open import Data.Integer.Solver using (module +-*-Solver)
  open +-*-Solver public using (solve; con; _:+_; _:*_; _:=_)

addV : Chart.Lattice → Chart.Lattice → Chart.Lattice
addV (v8 a b c d e f g h) (v8 i j k l m n o p) =
  v8 (Z._+_ a i) (Z._+_ b j) (Z._+_ c k) (Z._+_ d l)
    (Z._+_ e m) (Z._+_ f n) (Z._+_ g o) (Z._+_ h p)

polyAdd : ∀ x y → polyZ (addV x y) ≡ P.addP (polyZ x) (polyZ y)
polyAdd (v8 a b c d e f g h) (v8 i j k l m n o p)
  rewrite qZAdd a i | qZAdd b j | qZAdd c k | qZAdd d l
        | qZAdd e m | qZAdd f n | qZAdd g o | qZAdd h p = refl

readAdd : ∀ z x y → read z (addV x y) ≈C read z x +C read z y
readAdd z x y = ≈C-trans (Modes.evalCong z (polyAdd x y)) (A.evalAdd (polyZ x) (polyZ y) z)

goldenClosed : ∀ x → Chart.goldenPolynomial x ≡ addV (addV x (Chart.zetaPower6 x)) (Chart.zetaPower24 x)
goldenClosed (v8 a b c d e f g h) =
  let open IS renaming (solve to solveZ) in E.v8Cong
    (solveZ 8 (λ a b c d e f g h → (((((b :+ ((con (-[1+ 0 ])) :* c)) :+ d) :+ ((con (-[1+ 0 ])) :* f)) :+ g) :+ ((con (-[1+ 0 ])) :* h)) := ((a :+ (((((con (-[1+ 0 ])) :* c) :+ d) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* h))) :+ ((((((con (-[1+ 0 ])) :* a) :+ b) :+ e) :+ ((con (-[1+ 0 ])) :* f)) :+ g))) refl a b c d e f g h)
    (solveZ 8 (λ a b c d e f g h → ((b :+ e) :+ ((con (-[1+ 0 ])) :* f)) := ((b :+ ((((con (-[1+ 0 ])) :* c) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 0 ])) :* h))) :+ ((c :+ e) :+ h))) refl a b c d e f g h)
    (solveZ 8 (λ a b c d e f g h → (((a :+ c) :+ f) :+ ((con (-[1+ 0 ])) :* g)) := ((c :+ (((con (-[1+ 0 ])) :* d) :+ ((con (-[1+ 0 ])) :* g))) :+ ((a :+ d) :+ f))) refl a b c d e f g h)
    (solveZ 8 (λ a b c d e f g h → ((a :+ c) :+ f) := ((d :+ (c :+ ((con (-[1+ 0 ])) :* d))) :+ (a :+ f))) refl a b c d e f g h)
    (solveZ 8 (λ a b c d e f g h → ((c :+ f) :+ h) := ((e :+ (c :+ h)) :+ (((con (-[1+ 0 ])) :* e) :+ f))) refl a b c d e f g h)
    (solveZ 8 (λ a b c d e f g h → (((((con (-[1+ 0 ])) :* b) :+ c) :+ f) :+ h) := ((f :+ ((c :+ e) :+ h)) :+ (((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* e)))) refl a b c d e f g h)
    (solveZ 8 (λ a b c d e f g h → ((((con (-[1+ 0 ])) :* c) :+ d) :+ g) := ((g :+ ((a :+ d) :+ f)) :+ ((((con (-[1+ 0 ])) :* a) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* f)))) refl a b c d e f g h)
    (solveZ 8 (λ a b c d e f g h → (((((((con (-[1+ 0 ])) :* a) :+ b) :+ ((con (-[1+ 0 ])) :* c)) :+ e) :+ ((con (-[1+ 0 ])) :* f)) :+ g) := ((h :+ ((((b :+ ((con (-[1+ 0 ])) :* c)) :+ d) :+ g) :+ ((con (-[1+ 0 ])) :* h))) :+ (((((con (-[1+ 0 ])) :* a) :+ ((con (-[1+ 0 ])) :* d)) :+ e) :+ ((con (-[1+ 0 ])) :* f)))) refl a b c d e f g h)

closed2 : ∀ x → Chart.stepPower 2 x ≡ Chart.zetaPower2 x
closed2 = Chart.stepPower2
closed3 : ∀ x → Chart.stepPower 3 x ≡ Chart.zetaPower3 x
closed3 x = trans (cong Chart.zetaStep (closed2 x)) (Chart.stepPower3 x)
closed4 : ∀ x → Chart.stepPower 4 x ≡ Chart.zetaPower4 x
closed4 x = trans (cong Chart.zetaStep (closed3 x)) (Chart.stepPower4 x)
closed5 : ∀ x → Chart.stepPower 5 x ≡ Chart.zetaPower5 x
closed5 x = trans (cong Chart.zetaStep (closed4 x)) (Chart.stepPower5 x)
closed6 : ∀ x → Chart.stepPower 6 x ≡ Chart.zetaPower6 x
closed6 x = trans (cong Chart.zetaStep (closed5 x)) (Chart.stepPower6 x)
closed7 : ∀ x → Chart.stepPower 7 x ≡ Chart.zetaPower7 x
closed7 x = trans (cong Chart.zetaStep (closed6 x)) (Chart.stepPower7 x)
closed8 : ∀ x → Chart.stepPower 8 x ≡ Chart.zetaPower8 x
closed8 x = trans (cong Chart.zetaStep (closed7 x)) (Chart.stepPower8 x)
closed9 : ∀ x → Chart.stepPower 9 x ≡ Chart.zetaPower9 x
closed9 x = trans (cong Chart.zetaStep (closed8 x)) (Chart.stepPower9 x)
closed10 : ∀ x → Chart.stepPower 10 x ≡ Chart.zetaPower10 x
closed10 x = trans (cong Chart.zetaStep (closed9 x)) (Chart.stepPower10 x)
closed11 : ∀ x → Chart.stepPower 11 x ≡ Chart.zetaPower11 x
closed11 x = trans (cong Chart.zetaStep (closed10 x)) (Chart.stepPower11 x)
closed12 : ∀ x → Chart.stepPower 12 x ≡ Chart.zetaPower12 x
closed12 x = trans (cong Chart.zetaStep (closed11 x)) (Chart.stepPower12 x)
closed13 : ∀ x → Chart.stepPower 13 x ≡ Chart.zetaPower13 x
closed13 x = trans (cong Chart.zetaStep (closed12 x)) (Chart.stepPower13 x)
closed14 : ∀ x → Chart.stepPower 14 x ≡ Chart.zetaPower14 x
closed14 x = trans (cong Chart.zetaStep (closed13 x)) (Chart.stepPower14 x)
closed15 : ∀ x → Chart.stepPower 15 x ≡ Chart.zetaPower15 x
closed15 x = trans (cong Chart.zetaStep (closed14 x)) (Chart.stepPower15 x)
closed16 : ∀ x → Chart.stepPower 16 x ≡ Chart.zetaPower16 x
closed16 x = trans (cong Chart.zetaStep (closed15 x)) (Chart.stepPower16 x)
closed17 : ∀ x → Chart.stepPower 17 x ≡ Chart.zetaPower17 x
closed17 x = trans (cong Chart.zetaStep (closed16 x)) (Chart.stepPower17 x)
closed18 : ∀ x → Chart.stepPower 18 x ≡ Chart.zetaPower18 x
closed18 x = trans (cong Chart.zetaStep (closed17 x)) (Chart.stepPower18 x)
closed19 : ∀ x → Chart.stepPower 19 x ≡ Chart.zetaPower19 x
closed19 x = trans (cong Chart.zetaStep (closed18 x)) (Chart.stepPower19 x)
closed20 : ∀ x → Chart.stepPower 20 x ≡ Chart.zetaPower20 x
closed20 x = trans (cong Chart.zetaStep (closed19 x)) (Chart.stepPower20 x)
closed21 : ∀ x → Chart.stepPower 21 x ≡ Chart.zetaPower21 x
closed21 x = trans (cong Chart.zetaStep (closed20 x)) (Chart.stepPower21 x)
closed22 : ∀ x → Chart.stepPower 22 x ≡ Chart.zetaPower22 x
closed22 x = trans (cong Chart.zetaStep (closed21 x)) (Chart.stepPower22 x)
closed23 : ∀ x → Chart.stepPower 23 x ≡ Chart.zetaPower23 x
closed23 x = trans (cong Chart.zetaStep (closed22 x)) (Chart.stepPower23 x)
closed24 : ∀ x → Chart.stepPower 24 x ≡ Chart.zetaPower24 x
closed24 x = trans (cong Chart.zetaStep (closed23 x)) (Chart.stepPower24 x)

goldenLinear : ∀ u v x → (x +C u *C x) +C v *C x ≈C ((oneC +C u) +C v) *C x
goldenLinear (C.complex a b) (C.complex c d) (C.complex e f) =
  let open RealProperties.ℝ-Solver in C.complex-equivalent
    (solve 6 (λ a b c d e f →
      (e ⊕ ((a ⊗ e) ⊖ (b ⊗ f))) ⊕ ((c ⊗ e) ⊖ (d ⊗ f))
      ⊜ (((Κ U.1ℚᵘ ⊕ a) ⊕ c) ⊗ e) ⊖ (((Κ U.0ℚᵘ ⊕ b) ⊕ d) ⊗ f))
      RealProperties.≃-refl a b c d e f)
    (solve 6 (λ a b c d e f →
      (f ⊕ ((a ⊗ f) ⊕ (b ⊗ e))) ⊕ ((c ⊗ f) ⊕ (d ⊗ e))
      ⊜ (((Κ U.1ℚᵘ ⊕ a) ⊕ c) ⊗ f) ⊕ (((Κ U.0ℚᵘ ⊕ b) ⊕ d) ⊗ e))
      RealProperties.≃-refl a b c d e f)

goldenRead : ∀ z → A.eval Modes.phi30 z ≈C zeroC →
  ∀ x → read z (Chart.goldenPolynomial x) ≈C ((oneC +C powC z 6) +C powC z 24) *C read z x
goldenRead z root x =
  ≈C-trans (Modes.evalCong z (cong polyZ (goldenClosed x)))
    (≈C-trans (readAdd z (addV x (Chart.zetaPower6 x)) (Chart.zetaPower24 x))
      (≈C-trans (addCongruent (readAdd z x (Chart.zetaPower6 x))
          (≈C-trans (Modes.evalCong z (cong polyZ (sym (closed24 x)))) (readPower z root 24 x)))
        (≈C-trans (addCongruent (addCongruent (≈C-refl (read z x))
            (≈C-trans (Modes.evalCong z (cong polyZ (sym (closed6 x)))) (readPower z root 6 x)))
            (≈C-refl (powC z 24 *C read z x)))
          (goldenLinear (powC z 6) (powC z 24) (read z x)))))

goldenReadOriginal : ∀ z → A.eval Modes.phi30 z ≈C zeroC →
  ∀ x → readOriginal z (E.inflateZ x) ≈C ((oneC +C powC z 6) +C powC z 24) *C readOriginal z x
goldenReadOriginal z root x =
  ≈C-trans
    (Modes.evalCong z (cong (λ y → polyZ (Chart.fromLattice (E.inflateZ y))) (sym (Chart.chartRight x))))
    (≈C-trans
      (Modes.evalCong z (cong (λ y → polyZ (Chart.fromLattice y)) (Chart.goldenWeld (Chart.fromLattice x))))
      (≈C-trans (Modes.evalCong z (cong polyZ (Chart.chartLeft (Chart.goldenPolynomial (Chart.fromLattice x)))))
        (goldenRead z root (Chart.fromLattice x))))

module NativeInflation (inputs : Round11.BishopCutset) where
  module N = Native inputs
  module M = N.M

  actualGoldenEigenmode : ∀ m x →
    N.modeRead m (E.inflateZ x) ≈C C.complex (M.goldenEigenvalue m) Real.0ℝ *C N.modeRead m x
  actualGoldenEigenmode m x =
    ≈C-trans (goldenReadOriginal (M.mode m) (M.allModePhi30 m) x)
      (mulCongruent (M.allGoldenEigenvalues m) (≈C-refl (N.modeRead m x)))

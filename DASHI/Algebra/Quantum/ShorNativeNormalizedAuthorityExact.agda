module DASHI.Algebra.Quantum.ShorNativeNormalizedAuthorityExact where

-- The ORIGINAL normalized Fourier receiver, instantiated on the actual
-- order-4N reduced list. Finite admissions supply genuine checked matrix
-- equalities; their uniform success and faithful positive norm remain
-- separate. No quadratic extension or extra coefficient representation.
open import DASHI.Core.Prelude
open import Data.List.Base using (length)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Base as Rat
import Data.Rational.Properties as RP
open import Relation.Nullary using (Dec; yes; no)
import Data.Fin.Base as Fin
open import Data.Maybe.Base using (Maybe; just; nothing)
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicEvaluationExact
open import DASHI.Algebra.Quantum.ShorNativeBinomialApartExact using (natQ; natQPositive)
open import DASHI.Algebra.Quantum.ShorNativeAllOrderCarrierExact using (Enlarged)
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as A
import DASHI.Algebra.Quantum.ShorNormalizedCharacterMatrixExact as M
import DASHI.Algebra.Quantum.ShorCyclicCharacterResolutionExact as R
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as V
import DASHI.Algebra.Quantum.ShorNativeColumnGramExact as Gram
import DASHI.Algebra.Quantum.ShorCyclicCharacterCancellationExact as CC
import DASHI.Physics.Closure.R2P227729BilinearCyclotomicPadCutExact as B
import DASHI.Crypto.ShorFiniteVectorBornWeightsExact as W
import DASHI.Crypto.ShorNativeOracleMassExact as OM

-- Proof fields of a Reduced list contain no additional coordinates.
-- Ordinary Agda equality (K) and inductive natural order suffice.
eqProof : ∀ {T : Set} {x y : T} (a b : x ≡ y) → a ≡ b
eqProof refl refl = refl

leProof : ∀ {a b : Nat} (p q : a ≤ b) → p ≡ q
leProof z≤n z≤n = refl
leProof (s≤s p) (s≤s q) = cong s≤s (leProof p q)

polyDec : ∀ (a b : Poly) → Dec (a ≡ b)
polyDec [] [] = yes refl
polyDec [] (_ ∷ _) = no (λ ())
polyDec (_ ∷ _) [] = no (λ ())
polyDec (a ∷ as) (b ∷ bs) with RP._≟_ a b | polyDec as bs
... | yes refl | yes refl = yes refl
... | no ne | _ = no (λ { refl → ne refl })
... | yes _ | no ne = no (λ { refl → ne refl })

allDec : ∀ {n} {F : Fin.Fin n → Set} →
  (∀ i → Dec (F i)) → Dec (∀ i → F i)
allDec {zero} dec = yes (λ ())
allDec {suc n} dec with dec Fin.zero | allDec (λ i → dec (Fin.suc i))
... | yes z | yes rest = yes (λ { Fin.zero → z ; (Fin.suc i) → rest i })
... | no nz | _ = no (λ h → nz (h Fin.zero))
... | yes _ | no nr = no (λ h → nr (λ i → h (Fin.suc i)))

module Dimension (n : Nat) where
  module E = Enlarged n
  module C = E.C
  module P = E.P
  module O = E.O
  module Q = O.Q

  ext : ∀ {a b : C.Reduced} → C.coefficients a ≡ C.coefficients b → a ≡ b
  ext {C.reduced a ca ba} {C.reduced .a cb bb} refl
    rewrite eqProof ca cb | leProof ba bb = refl

  reflect : ∀ {a b : C.Reduced} → Q._≋_ a b → a ≡ b
  reflect {a} {b} h = ext (O.R.unique a b h)

  decReduced : ∀ a b → Dec (a ≡ b)
  decReduced a b with polyDec (C.coefficients a) (C.coefficients b)
  ... | yes h = yes (ext h)
  ... | no h = no (λ e → h (cong C.coefficients e))

  addAssoc : ∀ a b c → C.addR (C.addR a b) c ≡ C.addR a (C.addR b c)
  addAssoc a b c = reflect (Q.addAssoc a b c)
  addComm : ∀ a b → C.addR a b ≡ C.addR b a
  addComm a b = reflect (Q.addComm a b)
  addRight : ∀ a → C.addR a C.zeroR ≡ a
  addRight a = reflect (Q.addZero a)
  addLeft : ∀ a → C.addR C.zeroR a ≡ a
  addLeft a = trans (addComm C.zeroR a) (addRight a)

  mulAssoc : ∀ a b c → C.mulR (C.mulR a b) c ≡ C.mulR a (C.mulR b c)
  mulAssoc a b c = reflect (Q.mulAssoc a b c)
  mulComm : ∀ a b → C.mulR a b ≡ C.mulR b a
  mulComm a b = reflect (Q.mulComm a b)
  mulRight : ∀ a → C.mulR a C.oneR ≡ a
  mulRight a = reflect (Q.mulOne a)
  mulLeft : ∀ a → C.mulR C.oneR a ≡ a
  mulLeft a = trans (mulComm C.oneR a) (mulRight a)
  distribL : ∀ a b c → C.mulR a (C.addR b c) ≡ C.addR (C.mulR a b) (C.mulR a c)
  distribL a b c = reflect (Q.distrib a b c)
  distribR : ∀ a b c → C.mulR (C.addR a b) c ≡ C.addR (C.mulR a c) (C.mulR b c)
  distribR a b c = trans (mulComm (C.addR a b) c)
    (trans (distribL c a b) (cong₂ C.addR (mulComm c a) (mulComm c b)))
  zeroRight : ∀ a → C.mulR a C.zeroR ≡ C.zeroR
  zeroRight a = reflect (Q.equationalTransfer (Q.mulE (Q.atom a) Q.zeroE) Q.zeroE
    (λ x → trans (evalMul x (C.coefficients a) []) (RP.*-zeroʳ _)))
  zeroLeft : ∀ a → C.mulR C.zeroR a ≡ C.zeroR
  zeroLeft a = trans (mulComm C.zeroR a) (zeroRight a)

  negative : C.Reduced → C.Reduced
  negative a = C.reduce (neg (C.coefficients a))
  negativeLeft : ∀ a → C.addR (negative a) a ≡ C.zeroR
  negativeLeft a = trans (addComm (negative a) a) (reflect (Q.addInverse a))
  cancel : ∀ a b c → C.addR a b ≡ C.addR a c → b ≡ c
  cancel a b c h = trans (sym (undo b)) (trans (cong (C.addR (negative a)) h) (undo c))
    where
      undo : ∀ x → C.addR (negative a) (C.addR a x) ≡ x
      undo x = trans (sym (addAssoc (negative a) a x))
        (trans (cong (λ t → C.addR t x) (negativeLeft a)) (addLeft x))

  -- Forward and inverse character on the original finite coordinates.
  -- Inverse uses x*(N-k), i.e. the negative phase modulo the N-cycle.
  authority : A.CyclicPhaseCoefficientAuthority C.Reduced (suc n)
  authority = A.cyclicPhaseCoefficientAuthority C.zeroR C.oneR C.addR C.mulR
    E.alphaR
    (λ k x → E.forwardPhase (Fin.toℕ k) (Fin.toℕ x))
    (λ x k → E.forwardPhase (Fin.toℕ x) (suc n ∸ Fin.toℕ k))

  laws : B.FiniteSumAlgebra (M.ops authority)
  laws = record
    { sumAddAssoc = addAssoc ; sumAddComm = addComm ; sumAddZeroLeft = addLeft
    ; sumMulDistributesLeft = distribL ; sumMulDistributesRight = distribR
    ; sumMulZeroLeft = zeroLeft ; sumMulAssociative = mulAssoc
    ; sumMulCommutative = mulComm ; sumMulZeroRight = zeroRight
    }

  module K = M.Algebra authority laws mulLeft

  module Characters = CC.Algebra authority laws mulLeft cancel

  powerStride : ∀ k t → Characters.power (P.rootPowerR k) t ≡ P.rootPowerR (t * k)
  powerStride k zero = refl
  powerStride k (suc t) = trans (cong (C.mulR (P.rootPowerR k)) (powerStride k t))
    (sym (ext (O.rootPowerAdd k (t * k))))

  fullOrder : Nat
  fullOrder = suc (fourIndex n)

  fullOrderExact : fullOrder ≡ 4 * suc n
  fullOrderExact = sym (*-suc 4 n)

  rootMultiple : ∀ t → P.rootPowerR (t * fullOrder) ≡ C.oneR
  rootMultiple zero = refl
  rootMultiple (suc t) = trans (ext (O.rootPowerAdd fullOrder (t * fullOrder)))
    (trans (cong₂ C.mulR (ext O.rootCycle) (rootMultiple t)) (mulLeft C.oneR))

  smallerStride : ∀ d → suc d ≤ n → suc (fourIndex d) ≤ fourIndex n
  smallerStride d le = ≤-trans
    (subst (_≤ (4 * n)) (sym (*-suc 4 d)) (*-monoʳ-≤ 4 le))
    (m≤n+m (4 * n) 3)

  strideMultiple : ∀ d → (suc n) * suc (fourIndex d) ≡ suc d * fullOrder
  strideMultiple d = trans (cong (suc n *_) (sym (*-suc 4 d)))
    (trans (sym (*-assoc (suc n) 4 (suc d)))
      (trans (cong (_* suc d) (*-comm (suc n) 4))
        (trans (*-comm (4 * suc n) (suc d))
          (cong (suc d *_) (sym fullOrderExact)))))
  -- Uniform algebraic cancellation for every nonzero phase stride
  -- d+1 < N, on the actual enlarged order-4N carrier.
  strideCloses : ∀ d → Characters.power (P.rootPowerR (suc (fourIndex d))) (suc n) ≡ C.oneR
  strideCloses d = trans (powerStride (suc (fourIndex d)) (suc n))
    (trans (cong P.rootPowerR (strideMultiple d)) (rootMultiple (suc d)))

  characterZero : ∀ d → suc d ≤ n →
    Characters.prefix (suc n) (λ k → P.rootPowerR (k * suc (fourIndex d))) ≡ C.zeroR
  characterZero d le with O.differenceInverse (fourIndex d) (smallerStride d le)
  ... | w , h = trans
    (Characters.K.sumCong Characters.K.indices _ _
      (λ k → sym (powerStride (suc (fourIndex d)) (Fin.toℕ k))))
    (Characters.cycleZero (suc n) (P.rootPowerR (suc (fourIndex d))) w
      (strideCloses d) (ext h))


  -- Actual substitution X -> X^(4N-1) on reduced coefficients.
  -- The arbitrary-input homomorphism law is not a finite matrix test.
  reciprocal : C.Reduced
  reciprocal = P.rootPowerR (fourIndex n)

  starList : Poly → C.Reduced
  starList [] = C.zeroR
  starList (a ∷ as) = C.addR
    (C.mulR (C.reduce (a ∷ [])) (P.powerR reciprocal (length as)))
    (starList as)

  star : C.Reduced → C.Reduced
  star a = starList (C.coefficients a)

  nNonzero : ¬ (natQ (suc n) ≡ 0ℚ)
  nNonzero h = RP.<⇒≢ (natQPositive n) (sym h)

  beta : C.Reduced
  beta = C.reduce ((Rat.1/_ (natQ (suc n)) {{Rat.≢-nonZero nNonzero}}) ∷ [])

  -- A finite checker actually constructs the proof consumed by the
  -- original scalar-to-vector receiver, not a Boolean status assertion.
  record Admission : Set where
    field
      nontrivial : ¬ (C.oneR ≡ C.zeroR)
      alphaSquare : C.mulR E.alphaR E.alphaR ≡ beta
      alphaReal : star E.alphaR ≡ E.alphaR
      left : ∀ i j → K.product K.inverse K.forward i j ≡ K.select i j C.oneR
      right : ∀ i j → K.product K.forward K.inverse i j ≡ K.select i j C.oneR
      adjoint : ∀ i k → star (K.forward k i) ≡ K.inverse i k

  admit : Maybe Admission
  admit with decReduced C.oneR C.zeroR
  ... | yes _ = nothing
  ... | no nz with decReduced (C.mulR E.alphaR E.alphaR) beta |
    decReduced (star E.alphaR) E.alphaR
  ...   | yes sq | yes real with
    allDec (λ i → allDec (λ j → decReduced (K.product K.inverse K.forward i j) (K.select i j C.oneR))) |
    allDec (λ i → allDec (λ j → decReduced (K.product K.forward K.inverse i j) (K.select i j C.oneR))) |
    allDec (λ i → allDec (λ k → decReduced (star (K.forward k i)) (K.inverse i k)))
  ...     | yes l | yes r | yes a = just (record
      { nontrivial = nz ; alphaSquare = sq ; alphaReal = real
      ; left = l ; right = r ; adjoint = a })
  ...     | _ | _ | _ = nothing
  admit | no nz | _ | _ = nothing

  resolution : Admission → R.CyclicCharacterResolutionAuthority authority
  resolution h = K.resolution (Admission.left h) (Admission.right h)

  inversion : Admission → V.VectorCyclicPhaseInversionAuthority authority
  inversion h = R.vectorInversionFromCharacterResolution authority (resolution h)

  -- Actual same-carrier Born weights, not independent supplied masses.
  weights : W.CoefficientBornWeightAuthority authority C.Reduced
  weights = record
    { zeroWeight = C.zeroR
    ; addWeight = C.addR
    ; normSquared = λ c → C.mulR (star c) c
    ; zeroCoefficientWeight = zeroRight (star C.zeroR)
    }

  module Mass = OM.Mass authority weights addAssoc addComm addLeft

  -- The original Gram and oracle owners now consume this exact carrier.
  -- General star homomorphism is explicitly required; finite adjoint
  -- checks alone do not prove it. No positivity or division authority
  -- is asserted by using algebraic masses as their own readout.
  module WithStar (h : Admission)
    (starZero : star C.zeroR ≡ C.zeroR)
    (starAdd : ∀ a b → star (C.addR a b) ≡ C.addR (star a) (star b))
    (starMul : ∀ a b → star (C.mulR a b) ≡ C.mulR (star a) (star b)) where
    module G = Gram.Gram authority laws mulLeft (resolution h)
      star starZero starAdd starMul
    module Adj = G.Adjoint (Admission.adjoint h)
    module Born = Adj.Born weights (λ a → a) refl (λ a b → refl) (λ c → refl)

-- The finite admission does not establish uniform success, physical
-- positivity, or a native exact sampler. Those are separate R2/R3 debts.

module DASHI.Analysis.BishopMachinPositiveCompositionOrderExact where

-- Johl Brown / DASHI: positive coefficient order for every finite inner
-- and outer cutoff, using the finite derivative/stabilization proof.
-- The phase substitution Z=iX avoids signed absolute rearrangements.
-- The remaining source weld is the finite list coefficient readback and
-- evaluated geometric tail; no analytic limit assumed here.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; nonNegative; fromℚᵘ)
import Data.Rational.Properties as QP
import Data.Rational.Unnormalised as U
import Data.Rational.Unnormalised.Properties as UP
import Data.Nat.Base as N
import Data.Nat.Properties as NP
open import Relation.Nullary using (yes; no)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)
open import Data.Rational.Tactic.RingSolver using (solve)
import DASHI.Analysis.RationalFiniteDegreeCauchyDerivativeExact as F
import DASHI.Analysis.BishopMachinPositiveCompositionCoefficientsExact as C
import DASHI.Foundations.BishopExponentialSeriesConvergenceExact as Exp
import DASHI.Foundations.BishopNatRealReciprocalSquareBaselExact as Rec
open F using (Series; shift; sum; scale; zeroS; unitS; conv; pow)
open C using (fact; expCut; positiveAtan; canonical)

NN : Series → Set
NN f = ∀ n → 0ℚ ≤ f n

Le : Series → Series → Set
Le f g = ∀ n → f n ≤ g n

mulNN : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
mulNN {a} {b} p q =
  let instance aNN = nonNegative p
               bNN = nonNegative q
               abNN = QP.nonNeg*nonNeg⇒nonNeg a b
  in QP.nonNegative⁻¹ (a * b)

addNN : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
addNN {a} {b} p q =
  let instance aNN = nonNegative p
               bNN = nonNegative q
               abNN = QP.nonNeg+nonNeg⇒nonNeg a b
  in QP.nonNegative⁻¹ (a + b)

mulMono : ∀ {a b c d} → 0ℚ ≤ b → 0ℚ ≤ c → a ≤ c → b ≤ d → a * b ≤ c * d
mulMono {a} {b} {c} {d} bNN cNN p q =
  let instance bn = nonNegative b
               cn = nonNegative c
  in QP.≤-trans (QP.*-monoʳ-≤-nonNeg b p) (QP.*-monoˡ-≤-nonNeg c q)

rawNN : ∀ r → U.0ℚᵘ U.≤ r → 0ℚ ≤ fromℚᵘ r
rawNN r p = QP.toℚᵘ-cancel-≤
  (UP.≤-respʳ-≃ (UP.≃-sym (QP.toℚᵘ-fromℚᵘ r)) p)

factNN : ∀ n → 0ℚ ≤ fact n
factNN n = rawNN (Exp.inverseFactorial n) (UP.nonNegative⁻¹ (Exp.inverseFactorial n))

recipNN : ∀ n → 0ℚ ≤ C.recip n
recipNN n = rawNN (Rec.reciprocalNatRational n) (UP.nonNegative⁻¹ (Rec.reciprocalNatRational n))

twoNN : 0ℚ ≤ C.two
twoNN = QP.nonNegative⁻¹ C.two

atanNN : NN positiveAtan
atanNN zero = QP.≤-refl
atanNN (suc n) with C.even n
... | true = mulNN twoNN (recipNN n)
... | false = QP.≤-refl

unitNN : NN unitS
unitNN zero = QP.nonNegative⁻¹ 1ℚ
unitNN (suc n) = QP.≤-refl

convNN : ∀ f g → NN f → NN g → NN (conv f g)
convNN f g p q zero = mulNN (p zero) (q zero)
convNN f g p q (suc n) =
  addNN (mulNN (p zero) (q (suc n)))
    (convNN (shift f) g (λ k → p (suc k)) q n)

convMono : ∀ f f' g g' → NN f' → NN g → Le f f' → Le g g' →
  Le (conv f g) (conv f' g')
convMono f f' g g' p q a b zero = mulMono (q zero) (p zero) (a zero) (b zero)
convMono f f' g g' p q a b (suc n) =
  QP.+-mono-≤ (mulMono (q (suc n)) (p zero) (a zero) (b (suc n)))
    (convMono (shift f) (shift f') g g' (λ k → p (suc k)) q
      (λ k → a (suc k)) b n)

powNN : ∀ f → NN f → ∀ m → NN (pow f m)
powNN f p zero = unitNN
powNN f p (suc m) = convNN f (pow f m) p (powNN f p m)

powMono : ∀ f g → NN f → NN g → Le f g → ∀ m → Le (pow f m) (pow g m)
powMono f g p q le zero n = QP.≤-refl
powMono f g p q le (suc m) =
  convMono f g (pow f m) (pow g m) q (powNN f p m) le (powMono f g p q le m)

expNN : ∀ f → NN f → ∀ m → NN (expCut f m)
expNN f p zero n = QP.≤-refl
expNN f p (suc m) n = addNN (expNN f p m n) (mulNN (factNN m) (powNN f p m n))

expMono : ∀ f g → NN f → NN g → Le f g → ∀ m → Le (expCut f m) (expCut g m)
expMono f g p q le zero n = QP.≤-refl
expMono f g p q le (suc m) n =
  QP.+-mono-≤ (expMono f g p q le m n)
    (let instance factorNN = nonNegative (factNN m)
     in QP.*-monoˡ-≤-nonNeg (fact m) (powMono f g p q le m n))

cutMonoStep : ∀ f → NN f → ∀ m → Le (expCut f m) (expCut f (suc m))
cutMonoStep f nn m n =
  subst (λ x → x ≤ expCut f (suc m) n) (let a = expCut f m n in solve (a ∷ []))
    (QP.+-mono-≤ (QP.≤-refl {expCut f m n}) (mulNN (factNN m) (powNN f nn m n)))

cutMono : ∀ f → NN f → ∀ {a b} → a N.≤′ b → Le (expCut f a) (expCut f b)
cutMono f nn (N.≤′-reflexive refl) n = QP.≤-refl
cutMono f nn (N.≤′-step {n = b} p) n =
  QP.≤-trans (cutMono f nn p n) (cutMonoStep f nn b n)

truncate : Nat → Series → Series
truncate count f n with n NP.<? count
... | yes p = f n
... | no p = 0ℚ

truncateNN : ∀ count f → NN f → NN (truncate count f)
truncateNN count f p n with n NP.<? count
... | yes q = p n
... | no q = QP.≤-refl

truncateLe : ∀ count f → NN f → Le (truncate count f) f
truncateLe count f p n with n NP.<? count
... | yes q = QP.≤-refl
... | no q = p n

truncateRead : ∀ count f n → n N.< count → truncate count f n ≡ f n
truncateRead count f n p with n NP.<? count
... | yes q = refl
... | no q = ⊥-elim (q p)

powAgreeBelow : ∀ f g m n → (∀ k → k N.≤ n → f k ≡ g k) →
  pow f m n ≡ pow g m n
powAgreeBelow f g zero n p = refl
powAgreeBelow f g (suc m) n p =
  C.convCongBelow f g (pow f m) (pow g m) n p
    (λ k k≤n → powAgreeBelow f g m k (λ j j≤k → p j (NP.≤-trans j≤k k≤n)))

expAgreeBelow : ∀ f g m n → (∀ k → k N.≤ n → f k ≡ g k) →
  expCut f m n ≡ expCut g m n
expAgreeBelow f g zero n p = refl
expAgreeBelow f g (suc m) n p =
  cong₂ _+_ (expAgreeBelow f g m n p)
    (cong (fact m *_) (powAgreeBelow f g m n p))

-- All finite inner/outer cutoffs are bounded by the same canonical
-- positive coefficient, even ABOVE the stabilized low-degree region.
outerUpper : ∀ m k → expCut positiveAtan m k ≤ canonical k
outerUpper m k with NP.≤-total m (suc k)
... | inj₁ p =
  subst (λ q → expCut positiveAtan m k ≤ q) (C.allCoefficients k)
    (cutMono positiveAtan atanNN (NP.≤⇒≤′ p) k)
... | inj₂ p = QP.≤-reflexive (C.allCutoffCoefficients k p)

finitePositive : Nat → Nat → Series
finitePositive inner outer = expCut (truncate inner positiveAtan) outer

finiteNonnegative : ∀ inner outer → NN (finitePositive inner outer)
finiteNonnegative inner outer = expNN (truncate inner positiveAtan)
  (truncateNN inner positiveAtan atanNN) outer

finiteUpper : ∀ inner outer k → finitePositive inner outer k ≤ canonical k
finiteUpper inner outer k =
  QP.≤-trans
    (expMono (truncate inner positiveAtan) positiveAtan
      (truncateNN inner positiveAtan atanNN) atanNN
      (truncateLe inner positiveAtan atanNN) outer k)
    (outerUpper outer k)

finiteLowExact : ∀ inner outer k → k N.< inner → k N.< outer →
  finitePositive inner outer k ≡ canonical k
finiteLowExact inner outer k p q =
  trans (expAgreeBelow (truncate inner positiveAtan) positiveAtan outer k
    (λ j j≤k → truncateRead inner positiveAtan j (NP.≤-trans (N.s≤s j≤k) p)))
    (C.allCutoffCoefficients k q)

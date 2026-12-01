module DASHI.ComputerScience.HyperfabricFreshPrimeAtlasExact where

-- Euclid's argument with a constructive factorisation of n!+1.
-- Reuses the standard-library factorise/Prime machinery already used by
-- AristotleHeckeGeneralPrimePowerDecompositionExact and
-- BishopMachinSSP15PrimeDictionarySplitExact. No bounded SSP promotion.
-- Classical number theory, Agda stdlib authors, DASHI application weld.

open import DASHI.Core.Prelude
open import Data.Nat.Base using (NonZero; ≢-nonZero; >-nonZero⁻¹)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Data.Nat.Divisibility using (_∣_; divides; ∣-refl; ∣-trans; ∣1⇒≡1; ∣m+n∣m⇒∣n; m∣m*n; n∣m*n)
import Data.Nat.Primality as P
import Data.Nat.Primality.Factorisation as Fact
import Data.Nat.ListAction as Prod
import Data.List.Relation.Unary.All as All
import DASHI.ComputerScience.HyperfabricBalancedCounterExact as B
import DASHI.ComputerScience.HyperfabricFractranCompilerExact as F

factorial : Nat → Nat
factorial zero = 1
factorial (suc n) = suc n * factorial n

factorialNonzero : (n : Nat) → factorial n ≡ zero → ⊥
factorialNonzero zero ()
factorialNonzero (suc n) eq with m*n≡0⇒m≡0∨n≡0 (suc n) eq
... | inj₁ ()
... | inj₂ bad = factorialNonzero n bad

factorialDivides : (d n : Nat) → 0 < d → d ≤ n → d ∣ factorial n
factorialDivides zero zero () below
factorialDivides (suc d) zero positive ()
factorialDivides d (suc n) positive below with m≤n⇒m<n∨m≡n below
... | inj₁ (s≤s small) = ∣-trans (factorialDivides d n positive small) (n∣m*n (suc n))
... | inj₂ refl = m∣m*n (factorial n)

primeNonzero : ∀ {p} → P.Prime p → p ≡ zero → ⊥
primeNonzero pr refl = P.¬prime[0] pr

primeNotOne : ∀ {p} → P.Prime p → p ≡ 1 → ⊥
primeNotOne pr refl = P.¬prime[1] pr

primePositive : ∀ {p} → P.Prime p → 0 < p
primePositive {zero} pr = ⊥-elim (P.¬prime[0] pr)
primePositive {suc p} pr = s≤s z≤n

primeFactor : (n : Nat) → 1 < n → Σ Nat (λ p → P.Prime p × p ∣ n)
primeFactor zero ()
primeFactor (suc zero) ()
primeFactor n@(suc (suc k)) large =
  choose (Fact.PrimeFactorisation.factors fac)
    (Fact.PrimeFactorisation.isFactorisation fac)
    (Fact.PrimeFactorisation.factorsPrime fac)
  where
  fac : Fact.PrimeFactorisation n
  fac = Fact.factorise n

  choose : (xs : List Nat) → n ≡ Prod.product xs → All.All P.Prime xs →
    Σ Nat (λ p → P.Prime p × p ∣ n)
  choose [] () All.[]
  choose (p ∷ ps) eq (All._∷_ pr prs) =
    p , pr , subst (p ∣_) (sym eq) (m∣m*n (Prod.product ps))

factorialPlusOneLarge : (n : Nat) → 1 < suc (factorial n)
factorialPlusOneLarge n with factorial n in eq
... | zero = ⊥-elim (factorialNonzero n eq)
... | suc k = s≤s (s≤s z≤n)

freshAbove : (n : Nat) → Σ Nat (λ p → P.Prime p × n < p)
freshAbove n with primeFactor (suc (factorial n)) (factorialPlusOneLarge n)
... | p , pr , dividesNext with n <? p
...   | yes above = p , pr , above
...   | no notAbove = ⊥-elim (primeNotOne pr
    (∣1⇒≡1 (∣m+n∣m⇒∣n
      (subst (p ∣_) (sym (+-comm (factorial n) 1)) dividesNext)
      (factorialDivides p n (primePositive pr) (≮⇒≥ notAbove)))))

-- Every successor is a proved strictly larger prime. No unbounded
-- unverified primality search, no finite dictionary limit.
atlas : Nat → Σ Nat P.Prime
atlas zero = proj₁ (freshAbove 3) , proj₁ (proj₂ (freshAbove 3))
atlas (suc n) =
  proj₁ (freshAbove (proj₁ (atlas n))) ,
  proj₁ (proj₂ (freshAbove (proj₁ (atlas n))))

primeAt : Nat → Nat
primeAt n = proj₁ (atlas n)

primeAtPrime : (n : Nat) → P.Prime (primeAt n)
primeAtPrime n = proj₂ (atlas n)

primeAtStep : (n : Nat) → primeAt n < primeAt (suc n)
primeAtStep n = proj₂ (proj₂ (freshAbove (primeAt n)))

primeAtMonotone : (n : Nat) → ∀ {m} → m ≤ n → primeAt m ≤ primeAt n
primeAtMonotone zero z≤n = ≤-refl
primeAtMonotone (suc n) below with m≤n⇒m<n∨m≡n below
... | inj₂ refl = ≤-refl
... | inj₁ (s≤s smaller) = ≤-trans (primeAtMonotone n smaller) (<⇒≤ (primeAtStep n))

primeAtStrict : ∀ {m n} → m < n → primeAt m < primeAt n
primeAtStrict {m} {suc n} (s≤s below) =
  ≤-<-trans (primeAtMonotone n below) (primeAtStep n)

primeAtInjective : (m n : Nat) → primeAt m ≡ primeAt n → m ≡ n
primeAtInjective m n eq with ≤-total m n
... | inj₁ le with m≤n⇒m<n∨m≡n le
...   | inj₁ lt = ⊥-elim (<⇒≢ (primeAtStrict lt) eq)
...   | inj₂ same = same
primeAtInjective m n eq | inj₂ ge with m≤n⇒m<n∨m≡n ge
... | inj₁ lt = ⊥-elim (<⇒≢ (primeAtStrict lt) (sym eq))
... | inj₂ same = sym same

primeAtAboveThree : (n : Nat) → 3 < primeAt n
primeAtAboveThree zero = proj₂ (proj₂ (freshAbove 3))
primeAtAboveThree (suc n) = <-trans (primeAtAboveThree n) (primeAtStep n)

phaseIndex : F.Phase → Nat
phaseIndex F.boundary = zero
phaseIndex F.first = 1
phaseIndex F.second = 2

index : Nat → F.Phase → Nat
index q ph = phaseIndex ph + B.triple q

indexInjective : (q k : Nat) (ph kh : F.Phase) →
  index q ph ≡ index k kh → (q ≡ k) × (ph ≡ kh)
indexInjective zero zero F.boundary F.boundary eq = refl , refl
indexInjective zero zero F.boundary F.first ()
indexInjective zero zero F.boundary F.second ()
indexInjective zero zero F.first F.boundary ()
indexInjective zero zero F.first F.first eq = refl , refl
indexInjective zero zero F.first F.second ()
indexInjective zero zero F.second F.boundary ()
indexInjective zero zero F.second F.first ()
indexInjective zero zero F.second F.second eq = refl , refl
indexInjective zero (suc k) F.boundary F.boundary ()
indexInjective (suc q) zero F.boundary F.boundary ()
indexInjective zero (suc k) F.boundary F.first ()
indexInjective (suc q) zero F.boundary F.first ()
indexInjective zero (suc k) F.boundary F.second ()
indexInjective (suc q) zero F.boundary F.second ()
indexInjective zero (suc k) F.first F.boundary ()
indexInjective (suc q) zero F.first F.boundary ()
indexInjective zero (suc k) F.first F.first ()
indexInjective (suc q) zero F.first F.first ()
indexInjective zero (suc k) F.first F.second ()
indexInjective (suc q) zero F.first F.second ()
indexInjective zero (suc k) F.second F.boundary ()
indexInjective (suc q) zero F.second F.boundary ()
indexInjective zero (suc k) F.second F.first ()
indexInjective (suc q) zero F.second F.first ()
indexInjective zero (suc k) F.second F.second ()
indexInjective (suc q) zero F.second F.second ()
indexInjective (suc q) (suc k) F.boundary F.boundary eq with indexInjective q k F.boundary F.boundary (suc-injective (suc-injective (suc-injective eq)))
... | same , phase = cong suc same , phase
indexInjective (suc q) (suc k) F.boundary F.first eq with indexInjective q k F.boundary F.first (suc-injective (suc-injective (suc-injective eq)))
... | same , phase = cong suc same , phase
indexInjective (suc q) (suc k) F.boundary F.second eq with indexInjective q k F.boundary F.second (suc-injective (suc-injective (suc-injective eq)))
... | same , phase = cong suc same , phase
indexInjective (suc q) (suc k) F.first F.boundary eq with indexInjective q k F.first F.boundary (suc-injective (suc-injective (suc-injective eq)))
... | same , phase = cong suc same , phase
indexInjective (suc q) (suc k) F.first F.first eq with indexInjective q k F.first F.first (suc-injective (suc-injective (suc-injective eq)))
... | same , phase = cong suc same , phase
indexInjective (suc q) (suc k) F.first F.second eq with indexInjective q k F.first F.second (suc-injective (suc-injective (suc-injective eq)))
... | same , phase = cong suc same , phase
indexInjective (suc q) (suc k) F.second F.boundary eq with indexInjective q k F.second F.boundary (suc-injective (suc-injective (suc-injective eq)))
... | same , phase = cong suc same , phase
indexInjective (suc q) (suc k) F.second F.first eq with indexInjective q k F.second F.first (suc-injective (suc-injective (suc-injective eq)))
... | same , phase = cong suc same , phase
indexInjective (suc q) (suc k) F.second F.second eq with indexInjective q k F.second F.second (suc-injective (suc-injective (suc-injective eq)))
... | same , phase = cong suc same , phase

controlPrime : Nat → F.Phase → Nat
controlPrime q ph = primeAt (index q ph)

controlIsPrime : (q : Nat) (ph : F.Phase) → P.Prime (controlPrime q ph)
controlIsPrime q ph = primeAtPrime (index q ph)

controlAboveThree : (q : Nat) (ph : F.Phase) → 3 < controlPrime q ph
controlAboveThree q ph = primeAtAboveThree (index q ph)

controlInjective : (q k : Nat) (ph kh : F.Phase) →
  controlPrime q ph ≡ controlPrime k kh → (q ≡ k) × (ph ≡ kh)
controlInjective q k ph kh eq =
  indexInjective q k ph kh (primeAtInjective (index q ph) (index k kh) eq)


-- Runtime implementations may use ANY certified distinct-prime atlas.
-- The slow Euclid/factorial algorithm is the constructive existence
-- inhabitant, not a compulsory numerical choice for production.
record CertifiedControlAtlas : Set₁ where
  field
    controlPrime : Nat → F.Phase → Nat
    controlIsPrime : (q : Nat) (ph : F.Phase) → P.Prime (controlPrime q ph)
    controlAboveThree : (q : Nat) (ph : F.Phase) → 3 < controlPrime q ph
    controlInjective : (q k : Nat) (ph kh : F.Phase) →
      controlPrime q ph ≡ controlPrime k kh → (q ≡ k) × (ph ≡ kh)

canonicalControlAtlas : CertifiedControlAtlas
canonicalControlAtlas = record
  { controlPrime = controlPrime ; controlIsPrime = controlIsPrime
  ; controlAboveThree = controlAboveThree ; controlInjective = controlInjective }

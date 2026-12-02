module DASHI.ComputerScience.HyperfabricFinitePeelingExact where

-- Classical finite fixed point and natural rank argument; DASHI application
-- weld, Johl Brown research direction; JMD attribution remains separate.
-- Source-written, no Agda kernel receipt or universal linear-space claim.
open import DASHI.Core.Prelude
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
import Data.Vec.Base as V
open import Relation.Nullary using (Dec; yes; no)
open import DASHI.Core.FutureObservationLanguageQuotientExact using
  (LogicalIff; logicalIff)
open import DASHI.Biology.SpectralReachabilityComplexityExact using
  (ReachIn; reachZero; reachStep)
import DASHI.ComputerScience.HyperfabricBoundedMidpointReachabilityExact as B
import DASHI.ComputerScience.HyperfabricObservationPeelingExact as P
import DASHI.Core.FiniteRankedRefinementStabilizationExact as R

module Bits where
  Code : Nat → Set
  Code k = V.Vec Bool k

  tabulate : ∀ {k} → (Fin k → Bool) → Code k
  tabulate {zero} f = V.[]
  tabulate {suc k} f = f fzero V.∷ tabulate (λ i → f (fsuc i))

  atTabulate : ∀ {k} (f : Fin k → Bool) (i : Fin k) →
    V.lookup (tabulate f) i ≡ f i
  atTabulate f fzero = refl
  atTabulate f (fsuc i) = atTabulate (λ j → f (fsuc j)) i

  order : ∀ {k} → Code k → Code k → Set
  order a b = ∀ i → V.lookup a i ≡ true → V.lookup b i ≡ true

  tailOrder : ∀ {k u v} {a b : Code k} →
    order (u V.∷ a) (v V.∷ b) → order a b
  tailOrder p i = p (fsuc i)

  count : ∀ {k} → Code k → Nat
  count V.[] = zero
  count (false V.∷ xs) = count xs
  count (true V.∷ xs) = suc (count xs)

  countBound : ∀ {k} (a : Code k) → count a ≤ k
  countBound V.[] = z≤n
  countBound (false V.∷ a) = ≤-step (countBound a)
  countBound (true V.∷ a) = s≤s (countBound a)

  falseTrue : false ≡ true → ⊥
  falseTrue ()

  countMono : ∀ {k} (a b : Code k) → order a b → count a ≤ count b
  countMono V.[] V.[] p = z≤n
  countMono (false V.∷ a) (false V.∷ b) p = countMono a b (tailOrder p)
  countMono (false V.∷ a) (true V.∷ b) p = ≤-step (countMono a b (tailOrder p))
  countMono (true V.∷ a) (false V.∷ b) p = ⊥-elim (falseTrue (p fzero refl))
  countMono (true V.∷ a) (true V.∷ b) p = s≤s (countMono a b (tailOrder p))

  countStrict : ∀ {k} (a b : Code k) → order a b →
    (a ≡ b → ⊥) → count a < count b
  countStrict V.[] V.[] p ne = ⊥-elim (ne refl)
  countStrict (false V.∷ a) (false V.∷ b) p ne =
    countStrict a b (tailOrder p) (λ e → ne (cong (false V.∷_) e))
  countStrict (false V.∷ a) (true V.∷ b) p ne = s≤s (countMono a b (tailOrder p))
  countStrict (true V.∷ a) (false V.∷ b) p ne = ⊥-elim (falseTrue (p fzero refl))
  countStrict (true V.∷ a) (true V.∷ b) p ne =
    s≤s (countStrict a b (tailOrder p) (λ e → ne (cong (true V.∷_) e)))

  eqBool : (x y : Bool) → Dec (x ≡ y)
  eqBool false false = yes refl
  eqBool true true = yes refl
  eqBool false true = no (λ ())
  eqBool true false = no (λ ())

  eqCode : ∀ {k} (a b : Code k) → Dec (a ≡ b)
  eqCode V.[] V.[] = yes refl
  eqCode (x V.∷ a) (y V.∷ b) with eqBool x y
  ... | no ne = no (λ e → ne (cong (λ z → V.lookup z fzero) e))
  ... | yes refl with eqCode a b
  ...   | yes refl = yes refl
  ...   | no ne = no (λ e → ne (cong V.tail e))

  process : ∀ {k} (step : Code k → Code k) →
    ((a : Code k) → order a (step a)) → R.RankedRefinementProcess
  process {k} step mono = record
    { Code = Code k ; advance = step
    ; stable? = λ a → eqCode a (step a)
    ; rank = count ; rankBound = k ; rankBounded = countBound
    ; unstableRaisesRank = λ a ne → countStrict a (step a) (mono a) ne }

-- Existing finite enumeration proof carrier, not a claim that a List S
-- is physically affordable. Runtime must implement bounded streaming scans.
allScan : ∀ {S : Set} (F : S → Set) →
  ((x : S) → Dec (F x)) → (xs : List S) →
  Dec ((x : S) → B.Occurs x xs → F x)
allScan F dec [] = yes (λ x ())
allScan F dec (x ∷ xs) with dec x
... | no np = no (λ f → np (f x B.here))
... | yes p with allScan F dec xs
...   | no nf = no (λ f → nf (λ y iy → f y (B.there iy)))
...   | yes f = yes λ { .x B.here → p ; y (B.there iy) → f y iy }

finEq : ∀ {k} (x y : Fin k) → Dec (x ≡ y)
finEq fzero fzero = yes refl
finEq fzero (fsuc y) = no (λ ())
finEq (fsuc x) fzero = no (λ ())
finEq (fsuc x) (fsuc y) with finEq x y
... | yes refl = yes refl
... | no ne = no λ { refl → ne refl }

module Finite (S : Set) (k : Nat) (E : S → S → Set)
  (G : S → Set) (key : S → Fin k)
  (universe : List S) (complete : (x : S) → B.Occurs x universe)
  (edge? : (x y : S) → Dec (E x y))
  (goal? : (x : S) → Dec (G x)) where

  module L = P.Peel S (Fin k) E G key
  Code = Bits.Code k
  Mark : Code → Fin k → Set
  Mark a i = V.lookup a i ≡ true

  mark? : (a : Code) (i : Fin k) → Dec (Mark a i)
  mark? a i = Bits.eqBool (V.lookup a i) true

  edgeMark? : (a : Code) (x y : S) → Dec (E x y × Mark a (key y))
  edgeMark? a x y with edge? x y
  ... | no ne = no (λ p → ne (fst p))
  ... | yes e with mark? a (key y)
  ...   | yes m = yes (e , m)
  ...   | no nm = no (λ p → nm (snd p))

  good? : (a : Code) (i : Fin k) (x : S) →
    Dec (key x ≡ i → G x ⊎ (Σ S λ y → E x y × Mark a (key y)))
  good? a i x with finEq (key x) i
  ... | no ne = yes (λ eq → ⊥-elim (ne eq))
  ... | yes eq with goal? x
  ...   | yes g = yes (λ _ → inj₁ g)
  ...   | no ng with B.scan (λ y → E x y × Mark a (key y))
        (edgeMark? a x) universe
  ...     | yes (y , (mem , p)) = yes (λ _ → inj₂ (y , p))
  ...     | no np = no λ f → deny np (f eq)
    where
      deny : (Σ S (λ y → B.Occurs y universe ×
                (E x y × Mark a (key y))) → ⊥) →
             G x ⊎ (Σ S λ y → E x y × Mark a (key y)) → ⊥
      deny fail (inj₁ g) = ng g
      deny fail (inj₂ (y , p)) = fail (y , (complete y , p))

  progress? : (a : Code) (i : Fin k) → Dec (L.Progress (Mark a) i)
  progress? a i with allScan (λ x → key x ≡ i →
      G x ⊎ (Σ S λ y → E x y × Mark a (key y))) (good? a i) universe
  ... | yes p = yes (λ x eq → p x (complete x) eq)
  ... | no np = no (λ p → np (λ x _ → p x))

  entry? : (a : Code) (i : Fin k) →
    Dec (Mark a i ⊎ L.Progress (Mark a) i)
  entry? a i with mark? a i
  ... | yes p = yes (inj₁ p)
  ... | no np with progress? a i
  ...   | yes p = yes (inj₂ p)
  ...   | no nq = no λ { (inj₁ p) → np p ; (inj₂ p) → nq p }

  readDec : ∀ {A : Set} → Dec A → Bool
  readDec (yes p) = true
  readDec (no np) = false

  readExact : ∀ {A : Set} (d : Dec A) →
    LogicalIff (readDec d ≡ true) A
  readExact (yes p) = logicalIff (λ _ → p) (λ _ → refl)
  readExact (no np) = logicalIff (λ ()) (λ p → ⊥-elim (np p))

  step : Code → Code
  step a = Bits.tabulate (λ i → readDec (entry? a i))

  stepExact : (a : Code) (i : Fin k) →
    LogicalIff (Mark (step a) i) (Mark a i ⊎ L.Progress (Mark a) i)
  stepExact a i = logicalIff
    (λ p → LogicalIff.forward (readExact (entry? a i))
      (trans (sym (Bits.atTabulate (λ j → readDec (entry? a j)) i)) p))
    (λ p → trans (Bits.atTabulate (λ j → readDec (entry? a j)) i)
      (LogicalIff.backward (readExact (entry? a i)) p))

  mono : (a : Code) → Bits.order a (step a)
  mono a i p = LogicalIff.backward (stepExact a i) (inj₁ p)

  initial : Code
  initial = Bits.tabulate (λ _ → false)

  process : R.RankedRefinementProcess
  process = Bits.process step mono

  stable : R.StabilizationWitness process initial
  stable = R.rankedRefinementStabilizes process initial

  -- Synchronous Boolean update computes exactly the source layer.
  Reflect : Nat → Code → Set
  Reflect n a = (i : Fin k) → LogicalIff (Mark a i) (L.Layer n i)

  initialReflect : Reflect zero initial
  initialReflect i = logicalIff
    (λ p → Bits.falseTrue (trans (sym (Bits.atTabulate (λ _ → false) i)) p))
    (λ ())

  nextReflect : ∀ {n a} → Reflect n a → Reflect (suc n) (step a)
  nextReflect {n = n} {a = a} reflect i = logicalIff f b
    where
      f : Mark (step a) i → L.Layer (suc n) i
      f p with LogicalIff.forward (stepExact a i) p
      ... | inj₁ m = inj₁ (LogicalIff.forward (reflect i) m)
      ... | inj₂ progress = inj₂ λ x eq → lift (progress x eq)
        where
          lift : ∀ {x} → G x ⊎ (Σ S λ y → E x y × Mark a (key y)) →
                 G x ⊎ (Σ S λ y → E x y × L.Layer n (key y))
          lift (inj₁ g) = inj₁ g
          lift (inj₂ (y , (e , m))) =
            inj₂ (y , (e , LogicalIff.forward (reflect (key y)) m))
      b : L.Layer (suc n) i → Mark (step a) i
      b (inj₁ l) = LogicalIff.backward (stepExact a i)
        (inj₁ (LogicalIff.backward (reflect i) l))
      b (inj₂ progress) = LogicalIff.backward (stepExact a i)
        (inj₂ λ x eq → lower (progress x eq))
        where
          lower : ∀ {x} → G x ⊎ (Σ S λ y → E x y × L.Layer n (key y)) →
                  G x ⊎ (Σ S λ y → E x y × Mark a (key y))
          lower (inj₁ g) = inj₁ g
          lower (inj₂ (y , (e , l))) =
            inj₂ (y , (e , LogicalIff.backward (reflect (key y)) l))

  -- Tail-iteration owner is reused; commute the last step for layer indexing.
  iterateLast : (n : Nat) (a : Code) →
    R.iterate process (suc n) a ≡ step (R.iterate process n a)
  iterateLast zero a = refl
  iterateLast (suc n) a = iterateLast n (step a)

  reflectIterate : (n : Nat) → Reflect n (R.iterate process n initial)
  reflectIterate zero = initialReflect
  reflectIterate (suc n) = subst (Reflect (suc n))
    (sym (iterateLast n initial)) (nextReflect (reflectIterate n))

  stableCode : Code
  stableCode = R.iterate process (R.depth stable) initial

  -- Closure is a separate obligation, not manufactured by stabilization.
  admit : (∀ {x} → G x → Mark stableCode (key x)) →
    (∀ {x y} → V.lookup stableCode (key x) ≡ false →
       E x y → V.lookup stableCode (key y) ≡ false) →
    L.AdmittedLayer (R.depth stable)
  admit goals closed = record
    { mark = V.lookup stableCode ; reflects = reflectIterate (R.depth stable)
    ; goalIncluded = goals ; negativeClosed = closed }

-- The geometric height obstruction and a sufficient bounded class rank.
module Height (S K : Set) (E : S → S → Set) (G : S → Set)
  (key : S → K) where
  module L = P.Peel S K E G key

  -- A class admitted by layer n has an original accepting path of length < n.
  layerBound : (n : Nat) (x : S) → L.Layer n (key x) →
    Σ Nat λ d → (d < n) × (Σ S λ y → ReachIn E d x y × G y)
  layerBound zero x ()
  layerBound (suc n) x (inj₁ p) with layerBound n x p
  ... | d , (le , witness) = d , (≤-step le , witness)
  layerBound (suc n) x (inj₂ p) with p x refl
  ... | inj₁ g = zero , (s≤s z≤n , (x , (reachZero , g)))
  ... | inj₂ (y , (e , earlier)) with layerBound n y earlier
  ...   | d , (le , (z , (r , g))) =
    suc d , (s≤s le , (z , (reachStep e r , g)))

  -- A class-level decreasing rank with a uniform H bound suffices for
  -- H+1 synchronous rounds; the rank need not be stored by the evaluator.
  module Sufficient (mark : K → Bool) (rho : K → Nat)
    (progress : (x : S) → mark (key x) ≡ true →
      G x ⊎ (Σ S λ y → E x y ×
        (mark (key y) ≡ true × (rho (key y) < rho (key x))))) where

    rankedLayer : (fuel : Nat) (k : K) →
      rho k ≤ fuel → mark k ≡ true → L.Layer (suc fuel) k
    rankedLayer zero k bound positive = inj₂ λ x eq → go x eq
      where
        go : (x : S) → key x ≡ k →
          G x ⊎ (Σ S λ y → E x y × L.Layer zero (key y))
        go x eq with progress x (trans (cong mark eq) positive)
        ... | inj₁ g = inj₁ g
        ... | inj₂ (y , (e , (m , lt))) =
          ⊥-elim (R.sucNotLeSelf zero
            (≤-trans (s≤s z≤n)
              (≤-trans lt (≤-trans (≤-reflexive (cong rho eq)) bound))))
    rankedLayer (suc fuel) k bound positive = inj₂ λ x eq → go x eq
      where
        go : (x : S) → key x ≡ k →
          G x ⊎ (Σ S λ y → E x y × L.Layer (suc fuel) (key y))
        go x eq with progress x (trans (cong mark eq) positive)
        ... | inj₁ g = inj₁ g
        ... | inj₂ (y , (e , (m , lt))) =
          inj₂ (y , (e , rankedLayer fuel (key y)
            (≤-pred (≤-trans lt
              (≤-trans (≤-reflexive (cong rho eq)) bound))) m))

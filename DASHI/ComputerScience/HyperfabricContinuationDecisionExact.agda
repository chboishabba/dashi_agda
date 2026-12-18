module DASHI.ComputerScience.HyperfabricContinuationDecisionExact where

-- Classical subset construction (Rabin–Scott), reachability invariants,
-- well-founded ranking, Savitch and Kuroda are prior art.
-- DASHI application weld under Johl Brown's geometry-first direction;
-- existing JMD/meta-introspector source attribution remains separate.
-- Source-written only. No universal certificate acquisition or space theorem.
open import DASHI.Core.Prelude
open import DASHI.Biology.SpectralReachabilityComplexityExact using
  (ReachIn; reachZero; reachStep)
open import DASHI.Core.FutureObservationLanguageQuotientExact using (LogicalIff; logicalIff)
import DASHI.ComputerScience.HyperfabricBoundedMidpointReachabilityExact as M

-- The regular-language endpoint that motivated the programme.
-- Deterministic subset state is a predicate on the original NFA states.
-- This is the semantic weld, not a claim that predicates have free storage.
module Subset (S A : Set) (E : A → S → S → Set) where
  Run : List A → S → S → Set
  Run [] s t = s ≡ t
  Run (a ∷ w) s t = Σ S λ m → E a s m × Run w m t

  advance : (S → Set) → A → S → Set
  advance P a t = Σ S λ s → P s × E a s t

  iterate : (S → Set) → List A → S → Set
  iterate P [] = P
  iterate P (a ∷ w) = iterate (advance P a) w

  SourceRun : (S → Set) → List A → S → Set
  SourceRun P w t = Σ S λ s → P s × Run w s t

  forward : (P : S → Set) (w : List A) (t : S) →
    iterate P w t → SourceRun P w t
  forward P [] t p = t , (p , refl)
  forward P (a ∷ w) t p with forward (advance P a) w t p
  ... | m , ((s , (ps , e)) , run) = s , (ps , (m , (e , run)))

  backward : (P : S → Set) (w : List A) (t : S) →
    SourceRun P w t → iterate P w t
  backward P [] t (s , (ps , refl)) = ps
  backward P (a ∷ w) t (s , (ps , (m , (e , run)))) =
    backward (advance P a) w t (m , ((s , (ps , e)) , run))

  accepts : (S → Set) → (S → Set) → List A → Set
  accepts P G w = Σ S λ t → SourceRun P w t × G t

  subsetAccepts : (S → Set) → (S → Set) → List A → Set
  subsetAccepts P G w = Σ S λ t → iterate P w t × G t

  sameLanguage : (P G : S → Set) (w : List A) →
    LogicalIff (accepts P G w) (subsetAccepts P G w)
  sameLanguage P G w = logicalIff
    (λ { (t , (run , g)) → t , (backward P w t run , g) })
    (λ { (t , (p , g)) → t , (forward P w t p , g) })

-- Relational counterpart to the deterministic quotient owner. The
-- backward edge lift is required for EACH fine source in the fibre.
-- Unlike equality of complete histories, the target is factored.
module BranchingQuotient {S K : Set} (E : S → S → Set)
  (F : K → K → Set) (q : S → K) (G : K → Set)
  (projectEdge : ∀ {x y} → E x y → F (q x) (q y))
  (liftEdge : ∀ {x k} → F (q x) k →
    Σ S λ y → E x y × (q y ≡ k)) where

  projectPath : ∀ {n x y} → ReachIn E n x y → ReachIn F n (q x) (q y)
  projectPath reachZero = reachZero
  projectPath (reachStep e p) = reachStep (projectEdge e) (projectPath p)

  liftPath : ∀ {n x k z} → q x ≡ k → ReachIn F n k z →
    Σ S λ y → ReachIn E n x y × (q y ≡ z)
  liftPath {x = x} refl reachZero = x , (reachZero , refl)
  liftPath {x = x} refl (reachStep e p) with liftEdge {x = x} e
  ... | y , (f , eq) with liftPath {x = y} eq p
  ...   | z , (r , end) = z , (reachStep f r , end)

  FineAt : Nat → S → Set
  FineAt n x = Σ S λ y → ReachIn E n x y × G (q y)

  CoarseAt : Nat → K → Set
  CoarseAt n k = Σ K λ z → ReachIn F n k z × G z

  forwardAt : ∀ {n x} → FineAt n x → CoarseAt n (q x)
  forwardAt (y , (p , g)) = q y , (projectPath p , g)

  backwardAt : ∀ {n x} → CoarseAt n (q x) → FineAt n x
  backwardAt {x = x} (z , (p , g)) with liftPath {x = x} refl p
  ... | y , (r , eq) = y , (r , subst G (sym eq) g)

  sameKey : ∀ {n x y} → q x ≡ q y →
    LogicalIff (FineAt n x) (FineAt n y)
  sameKey {n = n} eq = logicalIff
    (λ p → backwardAt (subst (CoarseAt n) eq (forwardAt p)))
    (λ p → backwardAt (subst (CoarseAt n) (sym eq) (forwardAt p)))

  -- Existential terminal observation, not a stored path or full history.
  FineReach : S → Set
  FineReach x = Σ Nat λ n → FineAt n x

  CoarseReach : K → Set
  CoarseReach k = Σ Nat λ n → CoarseAt n k

  exactTarget : (x : S) → LogicalIff (FineReach x) (CoarseReach (q x))
  exactTarget x = logicalIff
    (λ { (n , p) → n , forwardAt p })
    (λ { (n , p) → n , backwardAt p })

-- Weaker than a quotient preserving all transition incidences:
-- positive states require ONE descending enabled witness; negative states
-- require ALL successors negative. Proof of eventual acceptance, not
-- preservation of arbitrary path, count, shortest length or other consumers.
module Terminal (S : Set) (E : S → S → Set) (Goal : S → Set) where
  Reaches : S → Set
  Reaches x = Σ Nat λ n → Σ S λ y → ReachIn E n x y × Goal y

  record RankedDecision : Set where
    field
      mark : S → Bool
      rank : S → Nat
      goalMarked : ∀ {x} → Goal x → mark x ≡ true
      negativeClosed : ∀ {x y} → mark x ≡ false → E x y → mark y ≡ false
      positiveProgress : (x : S) → mark x ≡ true →
        Goal x ⊎ (Σ S λ y → E x y × (mark y ≡ true × (rank y < rank x)))
  open RankedDecision public

  falseNotTrue : false ≡ true → ⊥
  falseNotTrue ()

  negativePath : (c : RankedDecision) → ∀ {n x y} →
    mark c x ≡ false → ReachIn E n x y → mark c y ≡ false
  negativePath c p reachZero = p
  negativePath c p (reachStep e r) =
    negativePath c (negativeClosed c p e) r

  excludes : (c : RankedDecision) → ∀ {x} →
    mark c x ≡ false → Reaches x → ⊥
  excludes c p (n , (y , (r , g))) =
    falseNotTrue (trans (sym (negativePath c p r)) (goalMarked c g))

  extend : ∀ {x y} → E x y → Reaches y → Reaches x
  extend e (n , (z , (r , g))) = suc n , (z , (reachStep e r , g))

  dropSuc : ∀ {a b} → suc a ≤ suc b → a ≤ b
  dropSuc (s≤s p) = p

  noSmallerZero : ∀ {a} → suc a ≤ zero → ⊥
  noSmallerZero ()

  -- Structural fuel, bounded by the supplied natural rank. No search oracle.
  -- Proof extraction may retain a full path; runtime verdict need not do so.
  positive : (c : RankedDecision) (fuel : Nat) (x : S) →
    rank c x ≤ fuel → mark c x ≡ true → Reaches x
  positive c zero x bound p with positiveProgress c x p
  ... | inj₁ g = zero , (x , (reachZero , g))
  ... | inj₂ (y , (e , (m , lt))) = ⊥-elim (noSmallerZero (≤-trans lt bound))
  positive c (suc fuel) x bound p with positiveProgress c x p
  ... | inj₁ g = zero , (x , (reachZero , g))
  ... | inj₂ (y , (e , (m , lt))) =
    extend e (positive c fuel y (dropSuc (≤-trans lt bound)) m)

  accepted : (c : RankedDecision) (x : S) → mark c x ≡ true → Reaches x
  accepted c x = positive c (rank c x) x ≤-refl

  complete : (c : RankedDecision) (x : S) → Reaches x → mark c x ≡ true
  complete c x r with mark c x in eq
  ... | true = refl
  ... | false = ⊥-elim (excludes c eq r)

  exact : (c : RankedDecision) (x : S) →
    LogicalIff (mark c x ≡ true) (Reaches x)
  exact c x = logicalIff (accepted c x) (complete c x)

-- No universal producer of RankedDecision is asserted. A supplied mark
-- equal to reachability is not acquisition. The bounded diagnostic checks
-- local conditions by streaming finite configurations, then decides without
-- materialising a path. This file inherits the bounded midpoint owner but
-- deliberately makes no claim that its proof terms have small space.

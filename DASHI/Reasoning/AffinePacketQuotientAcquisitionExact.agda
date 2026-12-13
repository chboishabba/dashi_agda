module DASHI.Reasoning.AffinePacketQuotientAcquisitionExact where

-- Reuse F3Subspace and the original syndrome vectors. Johl Brown / DASHI,
-- ChatGPT-assisted, 2026-12-14. See the controlling nongin roadmap.
-- Classical kernel/image and finite-dimensional descending-chain algebra;
-- native packet-acquisition weld, not a new general complexity theorem.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)
import DASHI.Foundations.FiniteLinear.F3Subspace as L
import DASHI.Foundations.Base369TriTruthField as F
import DASHI.Mathematics.Complexity.PNPF3SyndromeBoundaryExact as V
import DASHI.Reasoning.CoherentUniversalInhabitationExact as U
import DASHI.Reasoning.CoherentRetainedPacketExact as P

-- Image of a restricted subspace, with actual preimage retained.
restrictedImage : ∀ {A B : L.F3Space} →
  L.F3LinearMap A B → L.F3Subspace A → L.F3Subspace B
restrictedImage {A} {B} f K = record
  { Member = λ y → Σ (L.Carrier A) (λ x → L.Member K x × (L.apply f x ≡ y))
  ; zeroMember = L.zero A , (L.zeroMember K , L.preservesZero f)
  ; addMember = λ { (x , (hx , ex)) (y , (hy , ey)) →
      L.add A x y , (L.addMember K hx hy ,
      trans (L.preservesAdd f x y) (cong₂ (L.add B) ex ey)) }
  ; scaleMember = λ a → λ { (x , (hx , ex)) →
      L.scale A a x , (L.scaleMember K a hx ,
      trans (L.preservesScale f a x) (cong (L.scale B a) ex)) } }

module Kernels {Context : Set} {Arrow : Context → Context → Set}
    (space : Context → L.F3Space)
    (linear : ∀ {c d} → Arrow c d → L.F3LinearMap (space c) (space d)) where

  Family : Set₁
  Family = (c : Context) → L.F3Subspace (space c)

  Included : Family → Family → Set
  Included X Y = (c : Context) → L._⊆_ (X c) (Y c)

  -- This is the simultaneous descending step on *subspaces*, not the
  -- earlier enumeration of inhabitants. Membership has both actual
  -- image witnesses and forward kernel preservation.
  refine : Family → Family
  refine X c = record
    { Member = λ x → L.Member (X c) x ×
        ((∀ {b} (a : Arrow b c) → L.Member (restrictedImage (linear a) (X b)) x) ×
         (∀ {d} (a : Arrow c d) → L.Member (X d) (L.apply (linear a) x)))
    ; zeroMember = L.zeroMember (X c) ,
        ((λ a → L.zeroMember (restrictedImage (linear a) (X _))) ,
         (λ {d} a → subst (L.Member (X d)) (sym (L.preservesZero (linear a)))
           (L.zeroMember (X d))))
    ; addMember = λ {x} {y} (hx , (ix , ox)) (hy , (iy , oy)) →
        L.addMember (X c) hx hy ,
        ((λ a → L.addMember (restrictedImage (linear a) (X _)) (ix a) (iy a)) ,
         (λ {d} a → subst (L.Member (X d)) (sym (L.preservesAdd (linear a) x y))
           (L.addMember (X d) (ox a) (oy a))))
    ; scaleMember = λ a {x} (hx , (ix , ox)) →
        L.scaleMember (X c) a hx ,
        ((λ e → L.scaleMember (restrictedImage (linear e) (X _)) a (ix e)) ,
         (λ {d} e → subst (L.Member (X d)) (sym (L.preservesScale (linear e) a x))
           (L.scaleMember (X d) a (ox e)))) }

  record ExactFamily (K : Family) : Set where
    field
      forward : ∀ {c d} (a : Arrow c d) → L._⊆_ (restrictedImage (linear a) (K c)) (K d)
      backward : ∀ {c d} (a : Arrow c d) → L._⊆_ (K d) (restrictedImage (linear a) (K c))

  survives : (K X : Family) → ExactFamily K → Included K X → Included K (refine X)
  survives K X law incl c {x} hx =
    incl c hx ,
      ((λ {b} a → liftIn b a) ,
       (λ {d} a → incl d (ExactFamily.forward law a (x , (hx , refl)))))
    where
      liftIn : (b : Context) (a : Arrow b c) →
        L.Member (restrictedImage (linear a) (X b)) x
      liftIn b a with ExactFamily.backward law a hx
      ... | y , (hy , eq) = y , (incl b hy , eq)

  stableExact : (X : Family) → Included X (refine X) → ExactFamily X
  stableExact X stable = record
    { forward = λ {c} {d} a {y} → λ { (x , (hx , refl)) →
        proj₂ (proj₂ (stable c hx)) a }
    ; backward = λ {c} {d} a hy → proj₁ (proj₂ (stable d hy)) a }

  rounds : Nat → Family → Family
  rounds zero X = X
  rounds (suc n) X = refine (rounds n X)

  allRounds : (n : Nat) (K X : Family) → ExactFamily K →
    Included K X → Included K (rounds n X)
  allRounds zero K X law incl = incl
  allRounds (suc n) K X law incl =
    survives K (rounds n X) law (allRounds n K X law incl)

  contained : (n : Nat) (X : Family) → Included (rounds n X) X
  contained zero X c hx = hx
  contained (suc n) X c hx = contained n X c (proj₁ hx)

  -- Any stable round is the largest compatible hidden subspace family.
  -- Rank stabilization for explicit matrices is established analytically
  -- and implemented by the reference RREF solver, not assumed by this type.
  greatest : (n : Nat) (X : Family) →
    Included (rounds n X) (refine (rounds n X)) →
    (K : Family) → ExactFamily K → Included K X → Included K (rounds n X)
  greatest n X stable K law incl = allRounds n K X law incl

-- Work with the already-owned exact finite vectors.
addAssoc : ∀ {n} (x y z : V.V n) →
  V.addV (V.addV x y) z ≡ V.addV x (V.addV y z)
addAssoc [] [] [] = refl
addAssoc (x ∷ xs) (y ∷ ys) (z ∷ zs) =
  cong₂ _∷_ (F.triAdd-assoc x y z) (addAssoc xs ys zs)

addRightZero : ∀ {n} (x : V.V n) → V.addV x (V.zeroV n) ≡ x
addRightZero [] = refl
addRightZero (x ∷ xs) = cong₂ _∷_ (F.triAdd-identityʳ x) (addRightZero xs)

addLeftZero : ∀ {n} (x : V.V n) → V.addV (V.zeroV n) x ≡ x
addLeftZero [] = refl
addLeftZero (x ∷ xs) = cong₂ _∷_ (F.triAdd-identityˡ x) (addLeftZero xs)

selfMinus : ∀ {n} (x : V.V n) → V.minusV x x ≡ V.zeroV n
selfMinus [] = refl
selfMinus (x ∷ xs) = cong₂ _∷_ (F.triAdd-inverseˡ x) (selfMinus xs)

linearMinus : ∀ {n m} (q : L.F3LinearMap (V.syndromeSpace n) (V.syndromeSpace m))
  (x y : V.V n) → L.apply q (V.minusV y x) ≡ V.minusV (L.apply q y) (L.apply q x)
linearMinus q x y = V.uniqueRight
  (trans (sym (L.preservesAdd q x (V.minusV y x))) (cong (L.apply q) (V.restoreV x y)))

sameCodeDifference : ∀ {n m} (q : L.F3LinearMap (V.syndromeSpace n) (V.syndromeSpace m))
  (x y : V.V n) → L.apply q x ≡ L.apply q y →
  L.Member (L.kernel q) (V.minusV y x)
sameCodeDifference q x y eq =
  trans (linearMinus q x y)
    (trans (cong (λ z → V.minusV z (L.apply q x)) (sym eq)) (selfMinus (L.apply q x)))

module Affine {Context : Set} {Arrow : Context → Context → Set}
    (dim outDim : Context → Nat)
    (linear : ∀ {c d} → Arrow c d →
      L.F3LinearMap (V.syndromeSpace (dim c)) (V.syndromeSpace (dim d)))
    (offset : ∀ {c d} → Arrow c d → V.V (dim d))
    (obs : (c : Context) → L.F3LinearMap (V.syndromeSpace (dim c)) (V.syndromeSpace (outDim c)))
    (cover : (c : Context) (z : V.V (outDim c)) →
      Σ (V.V (dim c)) (λ x → L.apply (obs c) x ≡ z))
    (exact : Kernels.ExactFamily (λ c → V.syndromeSpace (dim c)) linear
      (λ c → L.kernel (obs c))) where

  module K = Kernels (λ c → V.syndromeSpace (dim c)) linear

  map : ∀ {c d} → Arrow c d → V.V (dim c) → V.V (dim d)
  map a x = V.addV (offset a) (L.apply (linear a) x)

  fine : U.ContextDiagram Context Arrow (λ c → V.V (dim c))
  fine = record { transport = map }

  translate : ∀ {c d} (a : Arrow c d) (x u : V.V (dim c)) →
    map a (V.addV x u) ≡ V.addV (map a x) (L.apply (linear a) u)
  translate a x u = trans (cong (V.addV (offset a)) (L.preservesAdd (linear a) x u))
    (sym (addAssoc (offset a) (L.apply (linear a) x) (L.apply (linear a) u)))

  hiddenAdd : ∀ {c} (x u : V.V (dim c)) → L.Member (L.kernel (obs c)) u →
    L.apply (obs c) (V.addV x u) ≡ L.apply (obs c) x
  hiddenAdd {c} x u h = trans (L.preservesAdd (obs c) x u)
    (trans (cong (V.addV (L.apply (obs c) x)) h) (addRightZero (L.apply (obs c) x)))

  -- Forward descent is CONSTRUCTED from the image inclusion.
  safe : ∀ {c d} (a : Arrow c d) (x y : V.V (dim c)) →
    L.apply (obs c) x ≡ L.apply (obs c) y →
    L.apply (obs d) (map a x) ≡ L.apply (obs d) (map a y)
  safe {c} {d} a x y eq = sym
    (trans (cong (λ t → L.apply (obs d) (map a t)) (sym (V.restoreV x y)))
      (trans (cong (L.apply (obs d)) (translate a x (V.minusV y x)))
        (hiddenAdd (map a x) (L.apply (linear a) (V.minusV y x))
          (K.ExactFamily.forward exact a
            (V.minusV y x , (sameCodeDifference (obs c) x y eq , refl))))))

  representative : (c : Context) → V.V (outDim c) → V.V (dim c)
  representative c z = proj₁ (cover c z)

  coarse : U.ContextDiagram Context Arrow (λ c → V.V (outDim c))
  coarse = record { transport = λ {c} {d} a z →
    L.apply (obs d) (map a (representative c z)) }

  commute : ∀ {c d} (a : Arrow c d) (x : V.V (dim c)) →
    U.transport coarse a (L.apply (obs c) x) ≡ L.apply (obs d) (map a x)
  commute {c} a x = safe a (representative c (L.apply (obs c) x)) x
    (proj₂ (cover c (L.apply (obs c) x)))

  -- Reverse lift is an exact affine correction on the original vector.
  lift : ∀ {c d} (a : Arrow c d) (z : V.V (outDim c)) (y : V.V (dim d)) →
    U.transport coarse a z ≡ L.apply (obs d) y →
    Σ (V.V (dim c)) (λ x → (L.apply (obs c) x ≡ z) × (map a x ≡ y))
  lift {c} {d} a z y eq with K.ExactFamily.backward exact a
    (sameCodeDifference (obs d) (map a (representative c z)) y eq)
  ... | u , (hu , tu) =
    V.addV (representative c z) u ,
      (trans (hiddenAdd (representative c z) u hu) (proj₂ (cover c z)) ,
       trans (translate a (representative c z) u)
         (trans (cong (V.addV (map a (representative c z))) tu)
           (V.restoreV (map a (representative c z)) y)))

  module Acquisition = P.FibreCompleteImage fine coarse
    (λ c → L.apply (obs c)) commute cover lift


------------------------------------------------------------------------
-- Direct affine allowed-set pruning: a nonempty affine candidate is
-- represented by a linear observation equation and one actual point.
-- Exact incoming support is an image-subspace membership problem,
-- not an enumeration of the candidate's points.
------------------------------------------------------------------------
module AffineAllowed {Context : Set} {Arrow : Context → Context → Set}
    (dim eqDim : Context → Nat)
    (linear : ∀ {c d} → Arrow c d →
      L.F3LinearMap (V.syndromeSpace (dim c)) (V.syndromeSpace (dim d)))
    (offset : ∀ {c d} → Arrow c d → V.V (dim d))
    (equation : (c : Context) →
      L.F3LinearMap (V.syndromeSpace (dim c)) (V.syndromeSpace (eqDim c)))
    (rhs : (c : Context) → V.V (eqDim c))
    (point : (c : Context) → V.V (dim c))
    (pointValid : (c : Context) → L.apply (equation c) (point c) ≡ rhs c) where

  map : ∀ {c d} → Arrow c d → V.V (dim c) → V.V (dim d)
  map a x = V.addV (offset a) (L.apply (linear a) x)

  fine : U.ContextDiagram Context Arrow (λ c → V.V (dim c))
  fine = record { transport = map }

  module Packet = P.PacketTheory fine

  allowed : Packet.SubsetFamily
  allowed c x = L.apply (equation c) x ≡ rhs c

  translate : ∀ {c d} (a : Arrow c d) (x u : V.V (dim c)) →
    map a (V.addV x u) ≡ V.addV (map a x) (L.apply (linear a) u)
  translate a x u = trans (cong (V.addV (offset a)) (L.preservesAdd (linear a) x u))
    (sym (addAssoc (offset a) (L.apply (linear a) x) (L.apply (linear a) u)))

  Incoming : ∀ {c d} → Arrow c d → V.V (dim d) → Set
  Incoming {c} a y = L.Member (restrictedImage (linear a) (L.kernel (equation c)))
    (V.minusV y (map a (point c)))

  toIncoming : ∀ {c d} (a : Arrow c d) (y : V.V (dim d)) →
    Σ (V.V (dim c)) (λ x → allowed c x × (map a x ≡ y)) →
    Incoming a y
  toIncoming {c} a y (x , (hx , eq)) =
    V.minusV x (point c) ,
      (sameCodeDifference (equation c) (point c) x (trans (pointValid c) (sym hx)) ,
       V.uniqueRight
         (trans (sym (translate a (point c) (V.minusV x (point c))))
           (trans (cong (map a) (V.restoreV (point c) x)) eq)))

  fromIncoming : ∀ {c d} (a : Arrow c d) (y : V.V (dim d)) →
    Incoming a y →
    Σ (V.V (dim c)) (λ x → allowed c x × (map a x ≡ y))
  fromIncoming {c} a y (u , (hu , eq)) =
    V.addV (point c) u ,
      (trans (L.preservesAdd (equation c) (point c) u)
        (trans (cong (V.addV (L.apply (equation c) (point c))) hu)
          (trans (addRightZero (L.apply (equation c) (point c))) (pointValid c))) ,
       trans (translate a (point c) u)
         (trans (cong (V.addV (map a (point c))) eq)
           (V.restoreV (map a (point c)) y)))

  -- Existing Prune, expressed by linear equations and image membership.
  Equations : Packet.SubsetFamily
  Equations c x = allowed c x ×
    ((∀ {b} (a : Arrow b c) → Incoming a x) ×
     (∀ {d} (a : Arrow c d) → allowed d (map a x)))

  pruneToEquations : (c : Context) (x : V.V (dim c)) →
    Packet.Prune allowed c x → Equations c x
  pruneToEquations c x (hx , (ins , outs)) =
    hx , ((λ a → toIncoming a x (ins a)) , outs)

  equationsToPrune : (c : Context) (x : V.V (dim c)) →
    Equations c x → Packet.Prune allowed c x
  equationsToPrune c x (hx , (ins , outs)) =
    hx , ((λ a → fromIncoming a x (ins a)) , outs)

-- A matrix receiver realizes these image predicates by annihilator
-- equations and uses RREF to intersect the constraints. Empty affine
-- candidates are terminal infeasibility certificates for nonempty
-- packets. The rank bound and finite computation are separate from
-- these constructive membership equivalences.

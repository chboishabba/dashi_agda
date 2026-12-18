module DASHI.Reasoning.AffinePacketQuotientAcquisitionExact where

-- Reuse F3Subspace and the original syndrome vectors. Johl Brown / DASHI,
-- ChatGPT-assisted, 2026-12-14. See the controlling nongin roadmap.
-- Classical kernel/image and finite-dimensional descending-chain algebra;
-- native packet-acquisition weld, not a new general complexity theorem.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using ([]; _∷_)
open import Agda.Builtin.List using (List) renaming ([] to nil; _∷_ to _::_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)
import DASHI.Foundations.FiniteLinear.F3Subspace as L
import DASHI.Foundations.Base369TriTruthField as F
import DASHI.Mathematics.Complexity.PNPF3SyndromeBoundaryExact as V
import DASHI.Reasoning.CoherentUniversalInhabitationExact as U
import DASHI.Reasoning.CoherentRetainedPacketExact as P
open import Data.Empty using (⊥)
open import Data.Sum using (_⊎_; inj₁; inj₂)
import DASHI.Core.ConsumerGuidedReopenableRefinementExact as Guide
import DASHI.Core.ConsumerIndexedResidualRefinementExact as Residual
import DASHI.Core.AffectedDependencyClosureExact as Dependency
import Base369 as Base
import DASHI.Foundations.RecursiveRadixHypervoxel as Hyper
import DASHI.Geometry.SSP369Ultrametric as Cylinder
import DASHI.Geometry.SSP369CylinderPathChartExact as Chart
import DASHI.Core.TwinPickoverHypervoxelAdmissibleJoinExact as Join
open import Agda.Builtin.Unit using (⊤; tt)
import DASHI.Topology.TernaryCylinderPantsGeometryExact as CylinderJoin
import DASHI.Foundations.TernaryHypervoxelPermutationTransportExact as Axis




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
  cong₂ _∷_ (sym (F.triAdd-assoc x y z)) (addAssoc xs ys zs)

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


------------------------------------------------------------------------
-- Least affine completion versus actual least packet.
-- Affine hull is closure under x+y-z over F3, NOT transport reachability.
-- Karr, Affine Relationships Among Variables of a Program (1976),
-- DOI 10.1007/BF00268497: classical affine reachability calibration.
------------------------------------------------------------------------

mix : ∀ {n} → V.V n → V.V n → V.V n → V.V n
mix x y z = V.addV x (V.minusV y z)

module AffineHull {Context : Set} {Arrow : Context → Context → Set}
    (dim : Context → Nat)
    (linear : ∀ {c d} → Arrow c d →
      L.F3LinearMap (V.syndromeSpace (dim c)) (V.syndromeSpace (dim d)))
    (offset : ∀ {c d} → Arrow c d → V.V (dim d)) where

  map : ∀ {c d} → Arrow c d → V.V (dim c) → V.V (dim d)
  map a x = V.addV (offset a) (L.apply (linear a) x)

  fine : U.ContextDiagram Context Arrow (λ c → V.V (dim c))
  fine = record { transport = map }

  module Packet = P.PacketTheory fine

  translate : ∀ {c d} (a : Arrow c d) (x u : V.V (dim c)) →
    map a (V.addV x u) ≡ V.addV (map a x) (L.apply (linear a) u)
  translate a x u =
    trans (cong (V.addV (offset a)) (L.preservesAdd (linear a) x u))
      (sym (addAssoc (offset a) (L.apply (linear a) x) (L.apply (linear a) u)))

  difference : ∀ {c d} (a : Arrow c d) (y z : V.V (dim c)) →
    L.apply (linear a) (V.minusV y z) ≡ V.minusV (map a y) (map a z)
  difference a y z = V.uniqueRight
    (trans (sym (translate a z (V.minusV y z)))
      (cong (map a) (V.restoreV z y)))

  mapMix : ∀ {c d} (a : Arrow c d) (x y z : V.V (dim c)) →
    map a (mix x y z) ≡ mix (map a x) (map a y) (map a z)
  mapMix a x y z = trans (translate a x (V.minusV y z))
    (cong (V.addV (map a x)) (difference a y z))

  module Closure (Q : Packet.CoherentPacket) where

    data Hull (c : Context) : V.V (dim c) → Set where
      original : ∀ {x} → Packet.Member Q c x → Hull c x
      affineMix : ∀ {x y z} → Hull c x → Hull c y → Hull c z →
        Hull c (mix x y z)

    forwardHull : ∀ {c d} (a : Arrow c d) {x} → Hull c x → Hull d (map a x)
    forwardHull a (original {x} h) = original (Packet.forward Q a x h)
    forwardHull {d = d} a (affineMix {x} {y} {z} h j k) =
      subst (Hull d) (sym (mapMix a x y z))
        (affineMix (forwardHull a h) (forwardHull a j) (forwardHull a k))

    backwardHull : ∀ {c d} (a : Arrow c d) {y} → Hull d y →
      Σ (V.V (dim c)) (λ x → Hull c x × (map a x ≡ y))
    backwardHull a (original {x} h) with Packet.backward Q a x h
    ... | u , (hu , eq) = u , (original hu , eq)
    backwardHull a (affineMix h j k)
      with backwardHull a h | backwardHull a j | backwardHull a k
    ... | x , (hx , ex) | y , (hy , ey) | z , (hz , ez) =
      mix x y z , (affineMix hx hy hz ,
        trans (mapMix a x y z)
          (cong₂ V.addV ex (cong₂ V.minusV ey ez)))

    hullPacket : Packet.CoherentPacket
    hullPacket = record
      { Member = Hull
      ; inhabited = λ c → proj₁ (Packet.inhabited Q c) ,
          original (proj₂ (Packet.inhabited Q c))
      ; forward = λ a x h → forwardHull a h
      ; backward = λ a y h → backwardHull a h }

    -- No stronger claim that these mixed points have transport paths.
    -- This is the least affine-closed packet containing Q.
    leastHull : (R : Packet.CoherentPacket) →
      ((c : Context) {x y z : V.V (dim c)} →
        Packet.Member R c x → Packet.Member R c y → Packet.Member R c z →
        Packet.Member R c (mix x y z)) →
      ((c : Context) {x : V.V (dim c)} →
        Packet.Member Q c x → Packet.Member R c x) →
      (c : Context) {x : V.V (dim c)} → Hull c x → Packet.Member R c x
    leastHull R closed included c (original h) = included c h
    leastHull R closed included c (affineMix h j k) =
      closed c (leastHull R closed included c h)
        (leastHull R closed included c j) (leastHull R closed included c k)

------------------------------------------------------------------------
-- Actual root-loop translation certificate. A spanning word provides
-- actual directed paths, rather than promoting affine combinations to
-- generated states. The matrix receiver supplies coefficients in F3;
-- coefficient 2 is two occurrences of the relevant generator.
------------------------------------------------------------------------

module TranslationWords {Context : Set} {Arrow : Context → Context → Set}
    (dim : Context → Nat)
    (D : U.ContextDiagram Context Arrow (λ c → V.V (dim c)))
    (root : Context) (seed : V.V (dim root))
    (W : L.F3Subspace (V.syndromeSpace (dim root)))
    (Gen : Set)
    (loop : Gen → U.TransportPath Arrow root root)
    (delta : Gen → V.V (dim root))
    (deltaMember : (g : Gen) → L.Member W (delta g))
    (shift : (g : Gen) (v : V.V (dim root)) → L.Member W v →
      U.pathMap D (loop g) (V.addV seed v) ≡ V.addV seed (V.addV v (delta g))) where

  displacement : List Gen → V.V (dim root)
  displacement nil = V.zeroV (dim root)
  displacement (g :: gs) = V.addV (delta g) (displacement gs)

  pathFor : List Gen → U.TransportPath Arrow root root
  pathFor nil = U.stay
  pathFor (g :: gs) = U.appendPath (loop g) (pathFor gs)

  runWords : (gs : List Gen) (v : V.V (dim root)) → L.Member W v →
    U.pathMap D (pathFor gs) (V.addV seed v) ≡
      V.addV seed (V.addV v (displacement gs))
  runWords nil v hv = cong (V.addV seed) (sym (addRightZero v))
  runWords (g :: gs) v hv =
    trans (U.appendPathLaw D (loop g) (pathFor gs) (V.addV seed v))
      (trans (cong (U.pathMap D (pathFor gs)) (shift g v hv))
        (trans (runWords gs (V.addV v (delta g)) (L.addMember W hv (deltaMember g)))
          (cong (V.addV seed) (addAssoc v (delta g) (displacement gs)))))

  seedWord : (gs : List Gen) →
    U.pathMap D (pathFor gs) seed ≡ V.addV seed (displacement gs)
  seedWord gs =
    trans (cong (U.pathMap D (pathFor gs)) (sym (addRightZero seed)))
      (trans (runWords gs (V.zeroV (dim root)) (L.zeroMember W))
        (cong (V.addV seed) (addLeftZero (displacement gs))))

  -- A spanning receiver need not enumerate any points. It supplies a
  -- word for the given difference by basis solving. This proof turns
  -- that word into an actual generating path.
  module Spanning
      (cover : (v : V.V (dim root)) → L.Member W v →
        Σ (List Gen) (λ gs → displacement gs ≡ v)) where

    actualPath : (v : V.V (dim root)) → L.Member W v →
      Σ (U.TransportPath Arrow root root)
        (λ p → U.pathMap D p seed ≡ V.addV seed v)
    actualPath v hv with cover v hv
    ... | gs , eq = pathFor gs ,
      trans (seedWord gs) (cong (V.addV seed) eq)


------------------------------------------------------------------------
-- Translation recovery from actual root loops. The algebraic kernel
-- traversal is the classical Schreier/transversal construction; here
-- certify its path endpoint in the existing transport owner.
-- Signed matrix words must be realized by paths on the admitted
-- reversible carrier before using these lemmas.
------------------------------------------------------------------------
module CollisionPaths {Context : Set} {Arrow : Context → Context → Set}
    (dim : Context → Nat)
    (D : U.ContextDiagram Context Arrow (λ c → V.V (dim c)))
    (root : Context) where

  Loop : Set
  Loop = U.TransportPath Arrow root root

  act : Loop → V.V (dim root) → V.V (dim root)
  act = U.pathMap D

  -- Two transports of the same linear part differ by a translation.
  -- The inverse of h is an actual admitted return, not an assumed map.
  collisionShift : (g h inverseH : Loop) (delta : V.V (dim root)) →
    ((x : V.V (dim root)) → act h (act inverseH x) ≡ x) →
    ((x : V.V (dim root)) → act g x ≡ V.addV (act h x) delta) →
    (x : V.V (dim root)) →
    act (U.appendPath inverseH g) x ≡ V.addV x delta
  collisionShift g h inverseH delta undoH diff x =
    trans (U.appendPathLaw D inverseH g x)
      (trans (diff (act inverseH x))
        (cong (λ y → V.addV y delta) (undoH x)))

  -- Left-multiplication traversal places translations on the left of
  -- each representative. Their span must be closed under conjugation.
  conjugateShift : (g inverseG translation : Loop)
    (A : L.F3LinearMap (V.syndromeSpace (dim root)) (V.syndromeSpace (dim root)))
    (delta : V.V (dim root)) →
    ((x : V.V (dim root)) → act g (act inverseG x) ≡ x) →
    ((x : V.V (dim root)) → act translation x ≡ V.addV x delta) →
    ((x v : V.V (dim root)) → act g (V.addV x v) ≡
      V.addV (act g x) (L.apply A v)) →
    (x : V.V (dim root)) →
    act (U.appendPath inverseG (U.appendPath translation g)) x ≡
      V.addV x (L.apply A delta)
  conjugateShift g inverseG translation A delta undoG shift covariance x =
    trans (U.appendPathLaw D inverseG (U.appendPath translation g) x)
      (trans (U.appendPathLaw D translation g (act inverseG x))
        (trans (cong (act g) (shift (act inverseG x)))
          (trans (covariance (act inverseG x) delta)
            (cong (λ y → V.addV y (L.apply A delta)) (undoG x)))))

------------------------------------------------------------------------
-- Exact orbit as a family of translation cosets. The representatives
-- and shifts are actual source paths; the forward certificate ensures
-- no reachable state falls outside the retained cosets. This is not a
-- claim that an arbitrary linear-image search is affordable.
------------------------------------------------------------------------
module CosetOrbit {Context : Set} {Arrow : Context → Context → Set}
    (dim : Context → Nat)
    (D : U.ContextDiagram Context Arrow (λ c → V.V (dim c)))
    (root : Context) (seed : V.V (dim root))
    (linear : ∀ {c d} → Arrow c d →
      L.F3LinearMap (V.syndromeSpace (dim c)) (V.syndromeSpace (dim d)))
    (W : (c : Context) → L.F3Subspace (V.syndromeSpace (dim c)))
    (Index : Context → Set)
    (base : (c : Context) → Index c → V.V (dim c))
    (seedIndex : Index root)
    (seedExact : base root seedIndex ≡ seed)
    (next : ∀ {c d} → Arrow c d → Index c → Index d)
    (residual : ∀ {c d} (a : Arrow c d) (i : Index c) →
      Σ (V.V (dim d)) (λ u → L.Member (W d) u ×
        (U.transport D a (base c i) ≡ V.addV (base d (next a i)) u)))
    (normal : ∀ {c d} (a : Arrow c d) {v : V.V (dim c)} →
      L.Member (W c) v → L.Member (W d) (L.apply (linear a) v))
    (covariance : ∀ {c d} (a : Arrow c d) (x v : V.V (dim c)) →
      U.transport D a (V.addV x v) ≡
        V.addV (U.transport D a x) (L.apply (linear a) v))
    (representative : (c : Context) (i : Index c) →
      Σ (U.TransportPath Arrow root c)
        (λ p → U.pathMap D p seed ≡ base c i))
    (translation : (c : Context) (v : V.V (dim c)) → L.Member (W c) v →
      Σ (U.TransportPath Arrow c c)
        (λ p → (x : V.V (dim c)) → U.pathMap D p x ≡ V.addV x v)) where

  Member : (c : Context) → V.V (dim c) → Set
  Member c x = Σ (Index c) (λ i → Σ (V.V (dim c))
    (λ v → L.Member (W c) v × (V.addV (base c i) v ≡ x)))

  Reach : (c : Context) → V.V (dim c) → Set
  Reach c x = Σ (U.TransportPath Arrow root c)
    (λ p → U.pathMap D p seed ≡ x)

  seedMember : Member root seed
  seedMember = seedIndex , (V.zeroV (dim root) ,
    (L.zeroMember (W root) , trans (addRightZero (base root seedIndex)) seedExact))

  forward : ∀ {c d} (a : Arrow c d) {x} →
    Member c x → Member d (U.transport D a x)
  forward {c} {d} a {x} (i , (v , (hv , eq))) with residual a i
  ... | u , (hu , e) =
    next a i , (V.addV u (L.apply (linear a) v) ,
      (L.addMember (W d) hu (normal a hv) ,
       trans (sym (addAssoc (base d (next a i)) u (L.apply (linear a) v)))
         (trans (cong (λ b → V.addV b (L.apply (linear a) v)) (sym e))
           (trans (sym (covariance a (base c i) v))
             (cong (U.transport D a) eq)))))

  along : ∀ {c d} (p : U.TransportPath Arrow c d) {x} →
    Member c x → Member d (U.pathMap D p x)
  along U.stay h = h
  along (U.step a p) h = along p (forward a h)

  -- Sound upper bound, even before a representative has been reopened.
  reachToCosets : (c : Context) (x : V.V (dim c)) → Reach c x → Member c x
  reachToCosets c x (p , eq) = subst (Member c) eq (along p seedMember)

  -- Constructive lower bound: first the representative, then the
  -- translation. No point is promoted merely by lying in a span.
  cosetsToReach : (c : Context) (x : V.V (dim c)) → Member c x → Reach c x
  cosetsToReach c x (i , (v , (hv , eq)))
    with representative c i | translation c v hv
  ... | p , ep | q , shift =
    U.appendPath p q ,
      trans (U.appendPathLaw D p q seed)
        (trans (cong (U.pathMap D q) ep) (trans (shift (base c i)) eq))


------------------------------------------------------------------------
-- TOE specialization: acquire one necessary distinguishing row from
-- a forward or incoming-support defect. No second refinement ontology.
-- Reuse the original consumer-guided strict refinement and residual
-- repair owners. The matrix receiver discovers v and the separating
-- row by elimination; these proofs do not assume fine enumeration.
------------------------------------------------------------------------
module GuidedKernels {Context : Set} {Arrow : Context → Context → Set}
    (space code : Context → L.F3Space)
    (linear : ∀ {c d} → Arrow c d → L.F3LinearMap (space c) (space d))
    (obs : (c : Context) → L.F3LinearMap (space c) (code c)) where

  module K = Kernels space linear

  old : K.Family
  old c = L.kernel (obs c)

  -- An acquired consumer row is a residual, not a new fine object.
  -- The joint observer keeps the entire previous code unchanged.
  guidedRow : (c : Context) {Outcome : Set}
    (consume : L.Carrier (space c) → Outcome)
    (v : L.Carrier (space c)) →
    L.Member (old c) v →
    (consume v ≡ consume (L.zero (space c)) → ⊥) →
    Guide.ConsumerGuidedRefinement (L.apply (obs c))
      (λ x → L.apply (obs c) x , consume x) consume
  guidedRow c consume v hidden different =
    Guide.consumerGuidedRefinement
      (Guide.strictProjectionRefinement proj₁ (λ _ → refl)
        v (L.zero (space c))
        (trans hidden (sym (L.preservesZero (obs c))))
        (λ eq → different (cong proj₂ eq)))
      different

  rowRepair : (c : Context) {Outcome : Set}
    (consume : L.Carrier (space c) → Outcome) →
    Residual.ResidualRepair (L.apply (obs c)) consume consume
  rowRepair c consume = record { jointSufficient = λ x y eq → cong proj₂ eq }

  -- Outgoing row: observing the target after transport is a declared
  -- consumer. Every exact refinement contained in old must retain it.
  forwardForced : (J : K.Family) → K.ExactFamily J → K.Included J old →
    ∀ {c d} (a : Arrow c d) {v : L.Carrier (space c)} →
    L.Member (J c) v → L.apply (obs d) (L.apply (linear a) v) ≡ L.zero (code d)
  forwardForced J exact incl {c} {d} a {v} hv =
    incl d (K.ExactFamily.forward exact a (v , (hv , refl)))

  forwardWitness : ∀ {c d} (a : Arrow c d) (v : L.Carrier (space c)) →
    L.Member (old c) v →
    (L.apply (obs d) (L.apply (linear a) v) ≡ L.zero (code d) → ⊥) →
    Guide.ConsumerGuidedRefinement (L.apply (obs c))
      (λ x → L.apply (obs c) x , L.apply (obs d) (L.apply (linear a) x))
      (λ x → L.apply (obs d) (L.apply (linear a) x))
  forwardWitness {c} {d} a v hv nz =
    guidedRow c (λ x → L.apply (obs d) (L.apply (linear a) x)) v hv
      (λ eq → nz (trans eq
        (trans (cong (L.apply (obs d)) (L.preservesZero (linear a)))
          (L.preservesZero (obs d)))))

  -- Incoming row: an annihilator of the ACTUAL restricted image is
  -- a separator for the support obligation. Every exact refinement
  -- contained in old is forced to keep its target kernel in that row.
  backwardForced : (J : K.Family) → K.ExactFamily J → K.Included J old →
    ∀ {c d} (a : Arrow c d) {Output : L.F3Space}
    (row : L.F3LinearMap (space d) Output) →
    ((x : L.Carrier (space c)) → L.Member (old c) x →
      L.apply row (L.apply (linear a) x) ≡ L.zero Output) →
    {v : L.Carrier (space d)} → L.Member (J d) v →
    L.apply row v ≡ L.zero Output
  backwardForced J exact incl {c} a row annihilates hv
    with K.ExactFamily.backward exact a hv
  ... | x , (hx , eq) =
    trans (cong (L.apply row) (sym eq)) (annihilates x (incl c hx))

  noIncomingSupport : ∀ {c d} (a : Arrow c d) {Output : L.F3Space}
    (row : L.F3LinearMap (space d) Output) →
    ((x : L.Carrier (space c)) → L.Member (old c) x →
      L.apply row (L.apply (linear a) x) ≡ L.zero Output) →
    (v : L.Carrier (space d)) →
    (L.apply row v ≡ L.zero Output → ⊥) →
    L.Member (restrictedImage (linear a) (old c)) v → ⊥
  noIncomingSupport a row annihilates v nz (x , (hx , eq)) =
    nz (trans (cong (L.apply row) (sym eq)) (annihilates x hx))

  backwardWitness : ∀ {c d} (a : Arrow c d) {Output : L.F3Space}
    (row : L.F3LinearMap (space d) Output) →
    ((x : L.Carrier (space c)) → L.Member (old c) x →
      L.apply row (L.apply (linear a) x) ≡ L.zero Output) →
    (v : L.Carrier (space d)) → L.Member (old d) v →
    (L.apply row v ≡ L.zero Output → ⊥) →
    Guide.ConsumerGuidedRefinement (L.apply (obs d))
      (λ x → L.apply (obs d) x , L.apply row x) (L.apply row)
  backwardWitness {d = d} a row annihilates v hv nz =
    guidedRow d (L.apply row) v hv
      (λ eq → nz (trans eq (L.preservesZero row)))

  -- Every local equality constraint reads both endpoint kernels.
  -- A changed endpoint has a real dependency path to its neighbor.
  -- This instantiates the existing affected-closure owner; it does
  -- not claim every vertex in the closure actually needs new rows.
  data Depends : Context → Context → Set where
    sourceToTarget : ∀ {c d} → Arrow c d → Depends c d
    targetToSource : ∀ {c d} → Arrow c d → Depends d c

  forwardReopen : ∀ {c d} (a : Arrow c d) →
    Dependency.ReopeningObligation Depends c d
  forwardReopen a =
    Dependency.oneEdgeCreatesReopeningObligation (sourceToTarget a)

  backwardReopen : ∀ {c d} (a : Arrow c d) →
    Dependency.ReopeningObligation Depends d c
  backwardReopen a =
    Dependency.oneEdgeCreatesReopeningObligation (targetToSource a)


------------------------------------------------------------------------
-- Original hypervoxel address instantiation, not a replacement tree.
-- This uses rank one, arbitrary finite depth. The field convention is
-- tri-low=0, tri-mid=1, tri-high=2, not signed SSP zero/antipode.
------------------------------------------------------------------------
module NativeAddress where

  digit : Base.TriTruth → Cylinder.Digit369
  digit Base.tri-low = Cylinder.digit3
  digit Base.tri-mid = Cylinder.digit6
  digit Base.tri-high = Cylinder.digit9

  trit : Cylinder.Digit369 → Base.TriTruth
  trit Cylinder.digit3 = Base.tri-low
  trit Cylinder.digit6 = Base.tri-mid
  trit Cylinder.digit9 = Base.tri-high

  digitBack : (x : Base.TriTruth) → trit (digit x) ≡ x
  digitBack Base.tri-low = refl
  digitBack Base.tri-mid = refl
  digitBack Base.tri-high = refl

  tritBack : (d : Cylinder.Digit369) → digit (trit d) ≡ d
  tritBack Cylinder.digit3 = refl
  tritBack Cylinder.digit6 = refl
  tritBack Cylinder.digit9 = refl

  digits : ∀ {n} → V.V n → Cylinder.Address n
  digits [] = []
  digits (x ∷ xs) = digit x ∷ digits xs

  trits : ∀ {n} → Cylinder.Address n → V.V n
  trits [] = []
  trits (d ∷ ds) = trit d ∷ trits ds

  digitsBack : ∀ {n} (x : V.V n) → trits (digits x) ≡ x
  digitsBack [] = refl
  digitsBack (x ∷ xs) = cong₂ _∷_ (digitBack x) (digitsBack xs)

  tritsBack : ∀ {n} (d : Cylinder.Address n) → digits (trits d) ≡ d
  tritsBack [] = refl
  tritsBack (d ∷ ds) = cong₂ _∷_ (tritBack d) (tritsBack ds)

  encode : ∀ {n} → V.V n → Hyper.TernaryAddress 1 n
  encode x = Chart.toRadix (digits x)

  decode : ∀ {n} → Hyper.TernaryAddress 1 n → V.V n
  decode x = trits (Chart.fromRadix x)

  decodeEncode : ∀ {n} (x : V.V n) → decode (encode x) ≡ x
  decodeEncode x =
    trans (cong trits (Chart.addressRoundTrip (digits x))) (digitsBack x)

  encodeDecode : ∀ {n} (x : Hyper.TernaryAddress 1 n) → encode (decode x) ≡ x
  encodeDecode x =
    trans (cong Chart.toRadix (tritsBack (Chart.fromRadix x)))
      (Chart.radixRoundTrip x)

  -- Exact split/rejoin for the ORIGINAL native snoc address.
  -- Rank-general; the F3 receiver above chooses rank one.
  prefix : ∀ {rank coarse} (fine : Nat) →
    Hyper.TernaryAddress rank (Hyper._⊕_ coarse fine) →
    Hyper.TernaryAddress rank coarse
  prefix zero a = a
  prefix (suc fine) (Hyper.address-refine a b) = prefix fine a

  suffix : ∀ {rank coarse} (fine : Nat) →
    Hyper.TernaryAddress rank (Hyper._⊕_ coarse fine) →
    Hyper.AddressSuffix rank fine
  suffix zero a = Hyper.suffix-root
  suffix (suc fine) (Hyper.address-refine a b) =
    Hyper.suffix-refine (suffix fine a) b

  joinSplit : ∀ {rank coarse} (fine : Nat)
    (a : Hyper.TernaryAddress rank (Hyper._⊕_ coarse fine)) →
    Hyper.joinAddress (prefix fine a) (suffix fine a) ≡ a
  joinSplit zero a = refl
  joinSplit (suc fine) (Hyper.address-refine a b) =
    cong (λ p → Hyper.address-refine p b) (joinSplit fine a)

  prefixJoin : ∀ {rank coarse fine}
    (p : Hyper.TernaryAddress rank coarse) (s : Hyper.AddressSuffix rank fine) →
    prefix fine (Hyper.joinAddress p s) ≡ p
  prefixJoin p Hyper.suffix-root = refl
  prefixJoin p (Hyper.suffix-refine s b) = prefixJoin p s

  suffixJoin : ∀ {rank coarse fine}
    (p : Hyper.TernaryAddress rank coarse) (s : Hyper.AddressSuffix rank fine) →
    suffix {coarse = coarse} fine (Hyper.joinAddress p s) ≡ s
  suffixJoin p Hyper.suffix-root = refl
  suffixJoin p (Hyper.suffix-refine s b) =
    cong (λ q → Hyper.suffix-refine q b) (suffixJoin p s)

  splitVoxel : ∀ {rank coarse} (fine : Nat)
    (a : Hyper.TernaryAddress rank (Hyper._⊕_ coarse fine)) →
    Hyper.SubSuperVoxel rank coarse fine
  splitVoxel fine a = Hyper.sub-super-voxel (prefix fine a) (suffix fine a)
    a (sym (joinSplit fine a))

  -- This is the actual admissible-join consumer owner, not a second
  -- residual definition. Full prefix+suffix recovers any fine query.
  joinedRepair : ∀ {rank coarse fine} {Outcome : Set}
    (query : Hyper.TernaryAddress rank (Hyper._⊕_ coarse fine) → Outcome) →
    Residual.ResidualRepair (prefix {rank} {coarse} fine)
      (suffix {rank} {coarse} fine) query
  joinedRepair {rank} {coarse} {fine} query =
    Join.canonicalResidualRepair
      {rank = rank} {coarseDepth = coarse} {fineDepth = fine}
      (record
        { decodeFine = query
        ; factorLaw = λ a → cong query (sym (joinSplit fine a)) })


  -- The numerical receiver appends a coordinate on the right.
  -- Confirm this is exactly the native address-refine operation.
  snoc : ∀ {n} → V.V n → Base.TriTruth → V.V (suc n)
  snoc [] x = x ∷ []
  snoc (y ∷ ys) x = y ∷ snoc ys x

  digitsSnoc : ∀ {n} (xs : V.V n) (x : Base.TriTruth) →
    digits (snoc xs x) ≡ CylinderJoin.appendDigit (digits xs) (digit x)
  digitsSnoc [] x = refl
  digitsSnoc (y ∷ ys) x = cong (digit y ∷_) (digitsSnoc ys x)

  digitAxisAgrees : (x : Base.TriTruth) →
    Chart.digitAxis (digit x) ≡ Axis.triToAxis x
  digitAxisAgrees Base.tri-low = refl
  digitAxisAgrees Base.tri-mid = refl
  digitAxisAgrees Base.tri-high = refl

  encodeSnoc : ∀ {n} (xs : V.V n) (x : Base.TriTruth) →
    encode (snoc xs x) ≡ Hyper.address-refine (encode xs)
      (Chart.oneBlock (Axis.triToAxis x))
  encodeSnoc xs x =
    trans (cong Chart.toRadix (digitsSnoc xs x))
      (trans (Chart.toAppend (digits xs) (digit x))
        (cong (λ a → Hyper.address-refine (encode xs) (Chart.oneBlock a))
          (digitAxisAgrees x)))

  extend : ∀ {coarse fine} → V.V coarse → Hyper.AddressSuffix 1 fine →
    V.V (Hyper._⊕_ coarse fine)
  extend xs Hyper.suffix-root = xs
  extend xs (Hyper.suffix-refine s (Hyper.block-cons a Hyper.block-root)) =
    snoc (extend xs s) (Axis.axisToTri a)

  encodeExtend : ∀ {coarse fine} (xs : V.V coarse)
    (s : Hyper.AddressSuffix 1 fine) →
    encode (extend xs s) ≡ Hyper.joinAddress (encode xs) s
  encodeExtend xs Hyper.suffix-root = refl
  encodeExtend xs (Hyper.suffix-refine s (Hyper.block-cons a Hyper.block-root)) =
    trans (encodeSnoc (extend xs s) (Axis.axisToTri a))
      (cong₂ Hyper.address-refine (encodeExtend xs s)
        (cong Chart.oneBlock (Axis.axisRoundTrip a)))

  prefixExtend : ∀ {coarse fine} (xs : V.V coarse)
    (s : Hyper.AddressSuffix 1 fine) →
    prefix fine (encode (extend xs s)) ≡ encode xs
  prefixExtend {fine = fine} xs s =
    trans (cong (prefix fine) (encodeExtend xs s)) (prefixJoin (encode xs) s)

  -- Conversely every native fine address with a prefix admits exactly
  -- the original vector encoded by its actual suffix.
  extendSplit : ∀ {coarse} (fine : Nat)
    (a : Hyper.TernaryAddress 1 (Hyper._⊕_ coarse fine)) →
    extend (decode (prefix fine a)) (suffix fine a) ≡ decode a
  extendSplit fine a =
    trans (sym (decodeEncode (extend (decode (prefix fine a)) (suffix fine a))))
      (cong decode
        (trans (encodeExtend (decode (prefix fine a)) (suffix fine a))
          (trans (cong (λ p → Hyper.joinAddress p (suffix fine a))
            (encodeDecode (prefix fine a))) (joinSplit fine a))))


------------------------------------------------------------------------
-- Transport the actual original packet to the original address owner.
-- Both membership and path witnesses survive the chart exactly.
------------------------------------------------------------------------
module AddressPacket {Context : Set} {Arrow : Context → Context → Set}
    (dim : Context → Nat)
    (D : U.ContextDiagram Context Arrow (λ c → V.V (dim c))) where

  module N = NativeAddress

  native : U.ContextDiagram Context Arrow (λ c → Hyper.TernaryAddress 1 (dim c))
  native = record
    { transport = λ a x → N.encode (U.transport D a (N.decode x)) }

  commute : ∀ {c d} (a : Arrow c d) (x : V.V (dim c)) →
    U.transport native a (N.encode x) ≡ N.encode (U.transport D a x)
  commute a x = cong (λ y → N.encode (U.transport D a y)) (N.decodeEncode x)

  module Image = P.ConsumerImage D native (λ _ → N.encode) commute

  nativePacket : Image.A.CoherentPacket → Image.B.CoherentPacket
  nativePacket = Image.imagePacket

  encodePath : ∀ {c d} (p : U.TransportPath Arrow c d) (x : V.V (dim c)) →
    U.pathMap native p (N.encode x) ≡ N.encode (U.pathMap D p x)
  encodePath U.stay x = refl
  encodePath (U.step a p) x =
    trans (cong (U.pathMap native p) (commute a x))
      (encodePath p (U.transport D a x))

  module Seed (root : Context) (seed : V.V (dim root)) where

    nativeSeed : Hyper.TernaryAddress 1 (dim root)
    nativeSeed = N.encode seed

    Reach : (c : Context) → V.V (dim c) → Set
    Reach c x = Σ (U.TransportPath Arrow root c) (λ p → U.pathMap D p seed ≡ x)

    AddressReach : (c : Context) → Hyper.TernaryAddress 1 (dim c) → Set
    AddressReach c x = Σ (U.TransportPath Arrow root c)
      (λ p → U.pathMap native p nativeSeed ≡ x)

    toAddressReach : (c : Context) (x : V.V (dim c)) →
      Reach c x → AddressReach c (N.encode x)
    toAddressReach c x (p , eq) = p , trans (encodePath p seed) (cong N.encode eq)

    fromAddressReach : (c : Context) (a : Hyper.TernaryAddress 1 (dim c)) →
      AddressReach c a → Reach c (N.decode a)
    fromAddressReach c a (p , eq) = p ,
      trans (sym (N.decodeEncode (U.pathMap D p seed)))
        (cong N.decode (trans (sym (encodePath p seed)) eq))

    -- A demanded prefix has an actual suffix with an actual path.
    -- The depth equality is explicit: address rank/depth are not an
    -- interchangeable claim about arbitrary hyperfabric indices.
    module Demand (c : Context) (coarse fine : Nat)
        (depth : dim c ≡ Hyper._⊕_ coarse fine) where

      chart : V.V (dim c) → Hyper.TernaryAddress 1 (Hyper._⊕_ coarse fine)
      chart x = subst (Hyper.TernaryAddress 1) depth (N.encode x)

      demanded : Hyper.TernaryAddress 1 coarse → Set
      demanded p = Σ (V.V (dim c)) (λ x → Reach c x ×
        (N.prefix fine (chart x) ≡ p))

      reopened : Hyper.TernaryAddress 1 coarse → Set
      reopened p = Σ (Hyper.AddressSuffix 1 fine) (λ s →
        Σ (V.V (dim c)) (λ x → Reach c x ×
          (Hyper.joinAddress p s ≡ chart x)))

      demandToSuffix : (p : Hyper.TernaryAddress 1 coarse) →
        demanded p → reopened p
      demandToSuffix p (x , (h , eq)) =
        N.suffix {coarse = coarse} fine (chart x) , (x , (h ,
          trans (cong (λ q → Hyper.joinAddress q
            (N.suffix {coarse = coarse} fine (chart x))) (sym eq))
            (N.joinSplit fine (chart x))))

      suffixToDemand : (p : Hyper.TernaryAddress 1 coarse) →
        reopened p → demanded p
      suffixToDemand p (s , (x , (h , eq))) = x , (h ,
        trans (cong (N.prefix fine) (sym eq)) (N.prefixJoin p s))


------------------------------------------------------------------------
-- Actual six-point generated native address fixture. Translation of
-- the first coordinate and reflection of the second. The first two
-- children of every depth-one prefix exist; the third never does.
------------------------------------------------------------------------
module TwoCosetAddressFixture where

  data Move : Set where translate reflect : Move

  Arrow : ⊤ → ⊤ → Set
  Arrow _ _ = Move

  point : Base.TriTruth → Base.TriTruth → V.V 2
  point x y = x ∷ y ∷ []

  step : Move → V.V 2 → V.V 2
  step translate (x ∷ y ∷ []) = point (F.triAdd x F.triOne) y
  step reflect (x ∷ y ∷ []) = point x (F.triAdd F.triOne (F.triNeg y))

  diagram : U.ContextDiagram ⊤ Arrow (λ _ → V.V 2)
  diagram = record { transport = step }

  seed : V.V 2
  seed = point Base.tri-low Base.tri-low

  module Address = AddressPacket (λ _ → 2) diagram
  module S = Address.Seed tt seed
  module Demand = S.Demand tt 1 1 refl

  firstPath : Base.TriTruth → U.TransportPath Arrow tt tt
  firstPath Base.tri-low = U.stay
  firstPath Base.tri-mid = U.step translate U.stay
  firstPath Base.tri-high = U.step translate (U.step translate U.stay)

  firstExact : (x : Base.TriTruth) →
    U.pathMap diagram (firstPath x) seed ≡ point x Base.tri-low
  firstExact Base.tri-low = refl
  firstExact Base.tri-mid = refl
  firstExact Base.tri-high = refl

  lower : (x : Base.TriTruth) → S.Reach tt (point x Base.tri-low)
  lower x = firstPath x , firstExact x

  upper : (x : Base.TriTruth) → S.Reach tt (point x Base.tri-mid)
  upper x = U.extendPath (firstPath x) reflect ,
    trans (U.extendPathLaw diagram (firstPath x) reflect seed)
      (cong (step reflect) (firstExact x))

  second : V.V 2 → Base.TriTruth
  second (x ∷ y ∷ []) = y

  allowed : V.V 2 → Set
  allowed x = second x ≡ Base.tri-high → ⊥

  keepsAllowed : (a : Move) (x : V.V 2) → allowed x → allowed (step a x)
  keepsAllowed translate (x ∷ y ∷ []) h = h
  keepsAllowed reflect (x ∷ Base.tri-low ∷ []) h ()
  keepsAllowed reflect (x ∷ Base.tri-mid ∷ []) h ()
  keepsAllowed reflect (x ∷ Base.tri-high ∷ []) h = λ _ → h refl

  alongAllowed : ∀ {c d} (p : U.TransportPath Arrow c d) (x : V.V 2) →
    allowed x → allowed (U.pathMap diagram p x)
  alongAllowed U.stay x h = h
  alongAllowed (U.step a p) x h =
    alongAllowed p (step a x) (keepsAllowed a x h)

  missing : (x : Base.TriTruth) → S.Reach tt (point x Base.tri-high) → ⊥
  missing x (p , eq) =
    alongAllowed p seed (λ ()) (cong second eq)

  nativeLower : (x : Base.TriTruth) →
    S.AddressReach tt (NativeAddress.encode (point x Base.tri-low))
  nativeLower x = S.toAddressReach tt (point x Base.tri-low) (lower x)

  nativeUpper : (x : Base.TriTruth) →
    S.AddressReach tt (NativeAddress.encode (point x Base.tri-mid))
  nativeUpper x = S.toAddressReach tt (point x Base.tri-mid) (upper x)

  nativeMissing : (x : Base.TriTruth) →
    S.AddressReach tt (NativeAddress.encode (point x Base.tri-high)) → ⊥
  nativeMissing x h = missing x (subst (S.Reach tt)
    (NativeAddress.decodeEncode (point x Base.tri-high))
    (S.fromAddressReach tt (NativeAddress.encode (point x Base.tri-high)) h))

  nativeParent : (x : Base.TriTruth) → Hyper.TernaryAddress 1 1
  nativeParent x = NativeAddress.encode (x ∷ [])

  childPrefix : (x y : Base.TriTruth) →
    NativeAddress.prefix 1 (NativeAddress.encode (point x y)) ≡ nativeParent x
  childPrefix x y = cong Hyper.coarsen (NativeAddress.encodeSnoc (x ∷ []) y)

  parentInhabited : (x : Base.TriTruth) → Demand.demanded (nativeParent x)
  parentInhabited x = point x Base.tri-low , (lower x , childPrefix x Base.tri-low)

  -- A live prefix is not a certificate for every fine child.
  parentDoesNotFillThird : (x : Base.TriTruth) →
    Demand.demanded (nativeParent x) ×
      (S.AddressReach tt (NativeAddress.encode (point x Base.tri-high)) → ⊥)
  parentDoesNotFillThird x = parentInhabited x , nativeMissing x


------------------------------------------------------------------------
-- Persistent recursive demand: geometry equality permits reuse of a
-- slice, but a source change still requires a current reach witness.
-- Johl Brown / DASHI, ChatGPT-assisted. Existing TOE dependency owner.
------------------------------------------------------------------------

module PersistentCosetGeometry {n : Nat} where

  Space : L.F3Space
  Space = V.syndromeSpace n

  Coset : V.V n → L.F3Subspace Space → V.V n → Set
  Coset b W x = Σ (V.V n) (λ v → L.Member W v × (V.addV b v ≡ x))

  -- Exact equality of affine geometry, not equality of counts.
  -- The matrix receiver checks canonical row spaces and canonical
  -- representatives. The shift witnesses below are the algebraic
  -- content of that equality.
  transfer : (b d : V.V n) (W J : L.F3Subspace Space) →
    L._⊆_ W J →
    (u : V.V n) → L.Member J u → V.addV d u ≡ b →
    (x : V.V n) → Coset b W x → Coset d J x
  transfer b d W J incl u hu baseEq x (v , (hv , eq)) =
    V.addV u v , (L.addMember J hu (incl hv) ,
      trans (sym (addAssoc d u v))
        (trans (cong (λ t → V.addV t v) baseEq) eq))

  module EqualGeometry (b d : V.V n) (W J : L.F3Subspace Space)
      (forward : L._⊆_ W J) (backward : L._⊆_ J W)
      (u v : V.V n)
      (hu : L.Member J u) (hv : L.Member W v)
      (baseForward : V.addV d u ≡ b)
      (baseBackward : V.addV b v ≡ d) where

    toNew : (x : V.V n) → Coset b W x → Coset d J x
    toNew = transfer b d W J forward u hu baseForward

    toOld : (x : V.V n) → Coset d J x → Coset b W x
    toOld = transfer d b J W backward v hv baseBackward

    -- No new coefficient elimination is needed to transport a cached
    -- geometric member or an empty-slice certificate. Keep the actual
    -- point and the same native address query.
    module Slice {coarse fine : Nat}
        (depth : n ≡ Hyper._⊕_ coarse fine)
        (p : Hyper.TernaryAddress 1 coarse) where

      chart : V.V n → Hyper.TernaryAddress 1 (Hyper._⊕_ coarse fine)
      chart x = subst (Hyper.TernaryAddress 1) depth (NativeAddress.encode x)

      AtPrefix : V.V n → Set
      AtPrefix x = NativeAddress.prefix fine (chart x) ≡ p

      OldSlice : Set
      OldSlice = Σ (V.V n) (λ x → Coset b W x × AtPrefix x)

      NewSlice : Set
      NewSlice = Σ (V.V n) (λ x → Coset d J x × AtPrefix x)

      retain : OldSlice → NewSlice
      retain (x , (member , prefixEq)) = x , (toNew x member , prefixEq)

      restore : NewSlice → OldSlice
      restore (x , (member , prefixEq)) = x , (toOld x member , prefixEq)

      retainEmpty : (OldSlice → ⊥) → NewSlice → ⊥
      retainEmpty absent h = absent (restore h)

-- The current relation inventory is an explicit parameter. Geometry
-- reuse alone gives no authority to replay a path from the old diagram.
-- The existing exact coset-to-reach witness for the CURRENT packet
-- supplies the current path, even when the geometric member is reused.
module CurrentPrefixReopen {Context : Set} {Arrow : Context → Context → Set}
    (dim : Context → Nat)
    (D : U.ContextDiagram Context Arrow (λ c → V.V (dim c)))
    (root : Context) (seed : V.V (dim root))
    (c : Context) (coarse fine : Nat)
    (depth : dim c ≡ Hyper._⊕_ coarse fine)
    (base : V.V (dim c))
    (W : L.F3Subspace (V.syndromeSpace (dim c))) where

  module A = AddressPacket dim D
  module S = A.Seed root seed
  module Q = S.Demand c coarse fine depth
  module G = PersistentCosetGeometry {dim c}

  reopenCurrent :
    ((x : V.V (dim c)) → G.Coset base W x → S.Reach c x) →
    (p : Hyper.TernaryAddress 1 coarse) →
    Σ (V.V (dim c)) (λ x → G.Coset base W x ×
      (NativeAddress.prefix fine (Q.chart x) ≡ p)) →
    Q.reopened p
  reopenCurrent current p (x , (member , prefixEq)) =
    Q.demandToSuffix p (x , (current x member , prefixEq))

------------------------------------------------------------------------
-- Actual reverse-dependency paths through the existing TOE owner.
-- Source inventory changes reopen source witnesses; geometric identity
-- is checked separately before retaining a slice. Membership of a coset
-- in the live inventory is a separate dependency of the total.
------------------------------------------------------------------------
module PrefixDependencies (CosetId Prefix : Set) where

  data Artifact : Set where
    sourceWords liveInventory : Artifact
    geometry : CosetId → Artifact
    slice : CosetId → Prefix → Artifact
    total currentPath : Prefix → Artifact

  data Reads : Artifact → Artifact → Set where
    geometrySlice : (i : CosetId) (p : Prefix) →
      Reads (geometry i) (slice i p)
    sliceTotal : (i : CosetId) (p : Prefix) →
      Reads (slice i p) (total p)
    slicePath : (i : CosetId) (p : Prefix) →
      Reads (slice i p) (currentPath p)
    sourcePath : (p : Prefix) → Reads sourceWords (currentPath p)
    inventoryTotal : (p : Prefix) → Reads liveInventory (total p)
    inventoryPath : (p : Prefix) → Reads liveInventory (currentPath p)

  geometryReopensTotal : (i : CosetId) (p : Prefix) →
    Dependency.ReopeningObligation Reads (geometry i) (total p)
  geometryReopensTotal i p = Dependency.obligationsCompose
    (Dependency.oneEdgeCreatesReopeningObligation (geometrySlice i p))
    (Dependency.oneEdgeCreatesReopeningObligation (sliceTotal i p))

  geometryReopensPath : (i : CosetId) (p : Prefix) →
    Dependency.ReopeningObligation Reads (geometry i) (currentPath p)
  geometryReopensPath i p = Dependency.obligationsCompose
    (Dependency.oneEdgeCreatesReopeningObligation (geometrySlice i p))
    (Dependency.oneEdgeCreatesReopeningObligation (slicePath i p))

  sourceReopensPath : (p : Prefix) →
    Dependency.ReopeningObligation Reads sourceWords (currentPath p)
  sourceReopensPath p = Dependency.oneEdgeCreatesReopeningObligation (sourcePath p)

  liveChangeReopensTotal : (p : Prefix) →
    Dependency.ReopeningObligation Reads liveInventory (total p)
  liveChangeReopensTotal p =
    Dependency.oneEdgeCreatesReopeningObligation (inventoryTotal p)

  liveChangeReopensPath : (p : Prefix) →
    Dependency.ReopeningObligation Reads liveInventory (currentPath p)
  liveChangeReopensPath p =
    Dependency.oneEdgeCreatesReopeningObligation (inventoryPath p)

  -- Only the provenance artifact changed here. A changed geometry
  -- or live inventory must also be marked as such by the receiver.
  sourceOnlyDoesNotInvalidateSlice : (i : CosetId) (p : Prefix) →
    Dependency.AffectedClosure Reads sourceWords (slice i p) → ⊥
  sourceOnlyDoesNotInvalidateSlice i p
    (Dependency.affectedStep (sourcePath q) (Dependency.affectedStep () rest))


------------------------------------------------------------------------
-- Concrete history change on the existing six-point native fixture.
-- Remove reflection, retaining the first-coordinate translation.
-- The same prefix has a current witness, but its formerly reached
-- second child has no current path. Old evidence is not erased.
------------------------------------------------------------------------
module RemovedSeamFixture where
  module Old = TwoCosetAddressFixture

  Arrow : ⊤ → ⊤ → Set
  Arrow _ _ = ⊤

  current : U.ContextDiagram ⊤ Arrow (λ _ → V.V 2)
  current = record { transport = λ _ x → Old.step Old.translate x }

  module Address = AddressPacket (λ _ → 2) current
  module S = Address.Seed tt Old.seed
  module Demand = S.Demand tt 1 1 refl

  firstPath : Base.TriTruth → U.TransportPath Arrow tt tt
  firstPath Base.tri-low = U.stay
  firstPath Base.tri-mid = U.step tt U.stay
  firstPath Base.tri-high = U.step tt (U.step tt U.stay)

  firstExact : (x : Base.TriTruth) →
    U.pathMap current (firstPath x) Old.seed ≡ Old.point x Base.tri-low
  firstExact Base.tri-low = refl
  firstExact Base.tri-mid = refl
  firstExact Base.tri-high = refl

  secondPreserved : ∀ {c d} (p : U.TransportPath Arrow c d) (x : V.V 2) →
    Old.second (U.pathMap current p x) ≡ Old.second x
  secondPreserved U.stay x = refl
  secondPreserved (U.step a p) (x ∷ y ∷ []) =
    secondPreserved p (Old.point (F.triAdd x F.triOne) y)

  currentLower : (x : Base.TriTruth) → S.Reach tt (Old.point x Base.tri-low)
  currentLower x = firstPath x , firstExact x

  currentParent : (x : Base.TriTruth) → Demand.demanded (Old.nativeParent x)
  currentParent x = Old.point x Base.tri-low ,
    (currentLower x , Old.childPrefix x Base.tri-low)

  noCurrentUpper : (x : Base.TriTruth) →
    S.Reach tt (Old.point x Base.tri-mid) → ⊥
  noCurrentUpper x (p , eq)
    with trans (sym (cong Old.second eq)) (secondPreserved p Old.seed)
  ... | ()

  noCurrentNativeUpper : (x : Base.TriTruth) →
    S.AddressReach tt (NativeAddress.encode (Old.point x Base.tri-mid)) → ⊥
  noCurrentNativeUpper x h = noCurrentUpper x
    (subst (S.Reach tt) (NativeAddress.decodeEncode (Old.point x Base.tri-mid))
      (S.fromAddressReach tt (NativeAddress.encode (Old.point x Base.tri-mid)) h))

  -- Same address and original historical witness, but no new witness.
  historyNotCurrentExistence : (x : Base.TriTruth) →
    Old.S.AddressReach tt (NativeAddress.encode (Old.point x Base.tri-mid)) ×
    (S.AddressReach tt (NativeAddress.encode (Old.point x Base.tri-mid)) → ⊥)
  historyNotCurrentExistence x = Old.nativeUpper x , noCurrentNativeUpper x


------------------------------------------------------------------------
-- TOE reopening across exact repartition. A cover is a proof of
-- membership, not equality of totals. The finite matrix receiver
-- establishes coverage using disjoint affine intersections and sizes.
------------------------------------------------------------------------
module CoveredPrefix {n coarse fine : Nat}
    (depth : n ≡ Hyper._⊕_ coarse fine)
    (p : Hyper.TernaryAddress 1 coarse)
    (Index : Set)
    (base : Index → V.V n)
    (spaces : Index → L.F3Subspace (V.syndromeSpace n))
    (newBase : V.V n)
    (newSpace : L.F3Subspace (V.syndromeSpace n)) where

  module G = PersistentCosetGeometry {n}

  Old : Index → V.V n → Set
  Old i = G.Coset (base i) (spaces i)

  New : V.V n → Set
  New = G.Coset newBase newSpace

  AtPrefix : V.V n → Set
  AtPrefix x = NativeAddress.prefix fine
    (subst (Hyper.TernaryAddress 1) depth (NativeAddress.encode x)) ≡ p

  NewSlice : Set
  NewSlice = Σ (V.V n) (λ x → New x × AtPrefix x)

  IntersectionSlices : Set
  IntersectionSlices = Σ Index (λ i → Σ (V.V n)
    (λ x → New x × (Old i x × AtPrefix x)))

  -- No disjointness needed for the membership equivalence. Counting
  -- requires disjoint pieces, as in the executed receiver.
  toIntersections :
    ((x : V.V n) → New x → Σ Index (λ i → Old i x)) →
    NewSlice → IntersectionSlices
  toIntersections covers (x , (new , at)) with covers x new
  ... | i , old = i , (x , (new , (old , at)))

  fromIntersections : IntersectionSlices → NewSlice
  fromIntersections (i , (x , (new , (old , at)))) = x , (new , at)

  emptyCover :
    (covers : (x : V.V n) → New x → Σ Index (λ i → Old i x)) →
    (IntersectionSlices → ⊥) → NewSlice → ⊥
  emptyCover covers absent h = absent (toIntersections covers h)

------------------------------------------------------------------------
-- Monotone source update: original arrows keep their actual transport.
-- Use the same TransportPath owner. Old positive reach survives an
-- addition, but removing an arrow is not the inverse of this proof.
------------------------------------------------------------------------
module AddedArrows {Context : Set}
    {OldArrow AddedArrow : Context → Context → Set}
    {Fibre : Context → Set}
    (old : U.ContextDiagram Context OldArrow Fibre)
    (added : U.ContextDiagram Context AddedArrow Fibre) where

  Arrow : Context → Context → Set
  Arrow c d = OldArrow c d ⊎ AddedArrow c d

  current : U.ContextDiagram Context Arrow Fibre
  current = record
    { transport = λ { (inj₁ a) x → U.transport old a x
                    ; (inj₂ a) x → U.transport added a x } }

  liftPath : ∀ {c d} → U.TransportPath OldArrow c d → U.TransportPath Arrow c d
  liftPath U.stay = U.stay
  liftPath (U.step a q) = U.step (inj₁ a) (liftPath q)

  liftExact : ∀ {c d} (q : U.TransportPath OldArrow c d) (x : Fibre c) →
    U.pathMap current (liftPath q) x ≡ U.pathMap old q x
  liftExact U.stay x = refl
  liftExact (U.step a q) x = liftExact q (U.transport old a x)

  retainReach : ∀ {r c} (seed : Fibre r) (x : Fibre c) →
    Σ (U.TransportPath OldArrow r c) (λ q → U.pathMap old q seed ≡ x) →
    Σ (U.TransportPath Arrow r c) (λ q → U.pathMap current q seed ≡ x)
  retainReach seed x (q , eq) = liftPath q , trans (liftExact q seed) eq

  -- The retained region may be the image of the old orbit under a
  -- newly enlarged translation quotient. Supply its actual old-edge
  -- closure and current witnesses. Only new edges there need testing.
  module Resume (root : Context) (seed : Fibre root)
      (Retained Fresh Live : (c : Context) → Fibre c → Set)
      (retainedInLive : ∀ {c x} → Retained c x → Live c x)
      (classify : ∀ {c x} → Live c x → Retained c x ⊎ Fresh c x)
      (oldClosed : ∀ {c d} (a : OldArrow c d) {x} →
        Retained c x → Retained d (U.transport old a x))
      (freshOldChecked : ∀ {c d} (a : OldArrow c d) {x} →
        Fresh c x → Live d (U.transport old a x))
      (addedChecked : ∀ {c d} (a : AddedArrow c d) {x} →
        Live c x → Live d (U.transport added a x))
      (seedLive : Live root seed)
      (currentWitness : (c : Context) (x : Fibre c) → Live c x →
        Σ (U.TransportPath Arrow root c) (λ q → U.pathMap current q seed ≡ x)) where

    forward : ∀ {c d} (a : Arrow c d) {x} →
      Live c x → Live d (U.transport current a x)
    forward (inj₁ a) h with classify h
    ... | inj₁ oldMember = retainedInLive (oldClosed a oldMember)
    ... | inj₂ newMember = freshOldChecked a newMember
    forward (inj₂ a) h = addedChecked a h

    along : ∀ {c d} (q : U.TransportPath Arrow c d) {x} →
      Live c x → Live d (U.pathMap current q x)
    along U.stay h = h
    along (U.step a q) h = along q (forward a h)

    reachToLive : (c : Context) (x : Fibre c) →
      Σ (U.TransportPath Arrow root c) (λ q → U.pathMap current q seed ≡ x) →
      Live c x
    reachToLive c x (q , eq) = subst (Live c) eq (along q seedLive)

    liveToReach : (c : Context) (x : Fibre c) → Live c x →
      Σ (U.TransportPath Arrow root c) (λ q → U.pathMap current q seed ≡ x)
    liveToReach = currentWitness

-- Exact cached edge evaluation is a property of a map and input,
-- not proof that the input is currently reachable. This lemma can
-- be applied only after obtaining a current path to the source.
module CachedEdge {Context : Set} {Arrow : Context → Context → Set}
    {Fibre : Context → Set}
    (D : U.ContextDiagram Context Arrow Fibre)
    (root : Context) (seed : Fibre root) where

  extendCurrent : ∀ {c d} (a : Arrow c d) (x : Fibre c) (y : Fibre d) →
    U.transport D a x ≡ y →
    Σ (U.TransportPath Arrow root c) (λ p → U.pathMap D p seed ≡ x) →
    Σ (U.TransportPath Arrow root d) (λ p → U.pathMap D p seed ≡ y)
  extendCurrent a x y edgeExact (p , eq) =
    U.extendPath p a ,
      trans (U.extendPathLaw D p a seed)
        (trans (cong (U.transport D a) eq) edgeExact)

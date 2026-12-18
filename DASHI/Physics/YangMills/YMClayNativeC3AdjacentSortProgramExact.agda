module DASHI.Physics.YangMills.YMClayNativeC3AdjacentSortProgramExact where

------------------------------------------------------------------------
-- R443: CONSTRUCT the missing NATIVE adjacent-swap C3 program itself.
--
-- The existing YMClayNativeC3SingleVectorPermutationCertificateExact
-- proved that a single 1024-label equality implies C3 equality for
-- ALL original SUN matrix link vectors and thus the original N-link
-- Haar invariance. It previously left the LinkPermutation program
-- as an externally supplied input.
--
-- Here we construct a concrete deterministic original LinkPermutation
-- by stable bubble-to-front insertion over the exact ORIGINAL positive
-- bond labels and the original selected C3.forwardVector target.
-- Thus there is NO free "program" field in this new candidate.
--
-- The remaining obligation is ONE CLOSED source equality:
--
--  permuteLinks constructedNativeC3Program canonicalLabelVector
--      ≡ C3.forwardVector canonicalLabelVector.
--
-- It should be decidable by reduction of the native finite vectors,
-- but a 1024-vector quadratic normalization is substantial. We DO NOT
-- fill it with a fake "refl" or an unverified axiom. Once the kernel
-- certifies the closed target, the previously-owned universal theorem
-- immediately supplies arbitrary original native SU(N) links.
--
-- The constructed program is not a source of compact Borel Haar,
-- integrable test classes, Gibbs reflection positivity, continuum
-- CMP116 decay or Clay gap. Existing owners remain credited.
-- SOURCE WRITTEN; Agda kernel acceptance PENDING.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
import Data.Vec.Base as Vec
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; subst; trans)
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.BalabanFiniteEnumerationDistinctExact as Unique

import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Product
import DASHI.Physics.YangMills.YMClayNativeSideFourC3VectorWeldExact as C3
import DASHI.Physics.YangMills.YMClayNativeC3SingleVectorPermutationCertificateExact as Single

Bond : Set
Bond = Single.Bond

Count : Nat
Count = Single.Count

-- The original 4D periodic site + axis DecEq, on native bond labels.
originalBondDecide : Torus.DecidableEquality Bond
originalBondDecide =
  Torus.productDecidableEquality
    (Torus.periodicTorus4DecidableEquality Torus.four)
    Torus.cyclicIndexDecidableEquality

-- If desired is in the vector, move its FIRST occurrence to the head.
-- If it is absent, return a harmless permutation; our concrete C3
-- target is a permutation of the original distinct native bonds.
originalBubbleDesired :
  ∀ {n} → Bond → Vec.Vec Bond n → Product.LinkPermutation n
originalBubbleDesired {n = zero} desired Vec.[] =
  Product.identity
originalBubbleDesired {n = suc zero}
    desired (Vec._∷_ first Vec.[]) =
  Product.identity
originalBubbleDesired {n = suc (suc n)}
    desired (Vec._∷_ first (Vec._∷_ second rest))
  with originalBondDecide first desired
... | Torus.yes _ = Product.identity
... | Torus.no _ =
  Product.compose
    Product.swapHead
    (Product.fixHead
      (originalBubbleDesired desired (Vec._∷_ second rest)))

originalTail :
  ∀ {A : Set} {n} → Vec.Vec A (suc n) → Vec.Vec A n
originalTail (Vec._∷_ head tail) = tail

-- This is an actual original LinkPermutation PROGRAM for any target
-- vector. For a genuine target permutation of original distinct labels,
-- it computes a swap sort; its correctness is a separate equality.
originalSortToTarget :
  ∀ {n} →
  Vec.Vec Bond n →
  Vec.Vec Bond n →
  Product.LinkPermutation n
originalSortToTarget {n = zero} Vec.[] Vec.[] =
  Product.identity
originalSortToTarget {n = suc n}
    (Vec._∷_ desired wantedTail) source =
  let
    bubble = originalBubbleDesired desired source
    moved = Product.permuteLinks bubble source
    continuation =
      originalSortToTarget wantedTail (originalTail moved)
  in
  Product.compose (Product.fixHead continuation) bubble

-- Actual computed source code, no caller-supplied LinkPermutation.
constructedNativeC3Program : Product.LinkPermutation Count
constructedNativeC3Program =
  originalSortToTarget
    (C3.forwardVector Single.canonicalLabelVector)
    Single.canonicalLabelVector

-- Precisely ONE kernel-observable closed equality; no unsolved meta.
-- The missing lemma is still a source-level obligation, not marked DONE.
constructedNativeC3CanonicalLabelGoal : Set
constructedNativeC3CanonicalLabelGoal =
  Product.permuteLinks constructedNativeC3Program
    Single.canonicalLabelVector
  ≡ C3.forwardVector Single.canonicalLabelVector

-- When the closed finite equality is actually kernel-accepted,
-- construct the ORIGINAL single-vector certificate and obtain
-- native universal C3 permutation without any additional SU(N) input.
constructedNativeC3Certificate :
  constructedNativeC3CanonicalLabelGoal →
  Single.SingleVectorC3PermutationCertificate
constructedNativeC3Certificate proof = record
  { program = constructedNativeC3Program
  ; onCanonicalLabels = proof
  }

constructedNativeC3AllVectors :
  constructedNativeC3CanonicalLabelGoal →
  ∀ {Value : Set} (values : Vec.Vec Value Count) →
  Product.permuteLinks constructedNativeC3Program values
  ≡ C3.forwardVector values
constructedNativeC3AllVectors proof values =
  Single.singleVectorC3ImpliesAllVectors
    (constructedNativeC3Certificate proof) values

------------------------------------------------------------------------
-- Generic proof-directed extension of the existing adjacent bubble sort.
-- Reuse actual enumeration membership instead of an unproved search.
-- Same fixHead/swapHead language; no additional measure assumption.
-- Original DASHI Haar and codec owners retained.
------------------------------------------------------------------------

labelsOf : ∀ {A : Set} {n} → Vec.Vec A n → List A
labelsOf Vec.[] = []
labelsOf (x Vec.∷ xs) = x ∷ labelsOf xs

labelsOfListValues : ∀ {A : Set} (xs : List A) →
  labelsOf (Codec.listValues xs (λ x → x)) ≡ xs
labelsOfListValues [] = refl
labelsOfListValues (x ∷ xs) = cong (x ∷_) (labelsOfListValues xs)

labelsOfCast : ∀ {A : Set} {n m} (eq : n ≡ m) (xs : Vec.Vec A n) →
  labelsOf (subst (Vec.Vec A) eq xs) ≡ labelsOf xs
labelsOfCast refl xs = refl

pullMember : ∀ {A : Set} {n} {x : A} (source : Vec.Vec A n) →
  x Torus.∈ labelsOf source → Product.LinkPermutation n
pullMember Vec.[] ()
pullMember (h Vec.∷ tail) Torus.here = Product.identity
pullMember (h Vec.∷ Vec.[]) (Torus.there ())
pullMember (h Vec.∷ (j Vec.∷ tail)) (Torus.there member) =
  Product.compose Product.swapHead
    (Product.fixHead (pullMember (j Vec.∷ tail) member))

pullMemberHead : ∀ {A : Set} {n} {x : A}
    (source : Vec.Vec A (suc n)) (member : x Torus.∈ labelsOf source) →
  Vec.head (Product.permuteLinks (pullMember source member) source) ≡ x
pullMemberHead (h Vec.∷ tail) Torus.here = refl
pullMemberHead (h Vec.∷ Vec.[]) (Torus.there ())
pullMemberHead (h Vec.∷ (j Vec.∷ tail)) (Torus.there member)
  with Product.permuteLinks (pullMember (j Vec.∷ tail) member) (j Vec.∷ tail)
     | pullMemberHead (j Vec.∷ tail) member
... | h' Vec.∷ tail' | eq = eq

permuteMemberForward : ∀ {A : Set} {n} {x : A}
    (program : Product.LinkPermutation n) (source : Vec.Vec A n) →
  x Torus.∈ labelsOf source →
  x Torus.∈ labelsOf (Product.permuteLinks program source)
permuteMemberForward Product.identity source member = member
permuteMemberForward (Product.compose p q) source member =
  permuteMemberForward p (Product.permuteLinks q source)
    (permuteMemberForward q source member)
permuteMemberForward (Product.fixHead p) (h Vec.∷ tail) Torus.here = Torus.here
permuteMemberForward (Product.fixHead p) (h Vec.∷ tail) (Torus.there member) =
  Torus.there (permuteMemberForward p tail member)
permuteMemberForward Product.swapHead (h Vec.∷ (j Vec.∷ tail)) Torus.here =
  Torus.there Torus.here
permuteMemberForward Product.swapHead (h Vec.∷ (j Vec.∷ tail)) (Torus.there Torus.here) =
  Torus.here
permuteMemberForward Product.swapHead (h Vec.∷ (j Vec.∷ tail))
    (Torus.there (Torus.there member)) = Torus.there (Torus.there member)

dropDifferentHead : ∀ {A : Set} {n} {x : A} (source : Vec.Vec A (suc n)) →
  (x ≡ Vec.head source → ⊥) → x Torus.∈ labelsOf source →
  x Torus.∈ labelsOf (Vec.tail source)
dropDifferentHead (h Vec.∷ tail) notHead Torus.here = ⊥-elim (notHead refl)
dropDifferentHead (h Vec.∷ tail) notHead (Torus.there member) = member

fixHeadActs : ∀ {A : Set} {n} (p : Product.LinkPermutation n)
    (v : Vec.Vec A (suc n)) →
  Product.permuteLinks (Product.fixHead p) v ≡
    Vec.head v Vec.∷ Product.permuteLinks p (Vec.tail v)
fixHeadActs p (h Vec.∷ tail) = refl

record CertifiedReordering {A : Set} {n}
    (source target : Vec.Vec A n) : Set where
  field
    reorderProgram : Product.LinkPermutation n
    reorderExact : Product.permuteLinks reorderProgram source ≡ target
open CertifiedReordering public

-- Equal lengths, target distinctness, and target membership inclusion
-- suffice. Source distinctness is not an additional premise.
certifiedReorder : ∀ {A : Set} {n}
    (target source : Vec.Vec A n) →
  Unique.DuplicateFree (labelsOf target) →
  (∀ {x} → x Torus.∈ labelsOf target → x Torus.∈ labelsOf source) →
  CertifiedReordering source target
certifiedReorder Vec.[] Vec.[] Unique.[]-free included =
  record { reorderProgram = Product.identity ; reorderExact = refl }
certifiedReorder (desired Vec.∷ wantedTail) source
    (Unique._∷-free_ absent distinctTail) included =
  let
    selected = included Torus.here
    bubble = pullMember source selected
    moved = Product.permuteLinks bubble source
    firstExact = pullMemberHead source selected
    tailIncluded : ∀ {x} → x Torus.∈ labelsOf wantedTail →
      x Torus.∈ labelsOf (Vec.tail moved)
    tailIncluded member = dropDifferentHead moved
      (λ eq → absent (subst (λ z → z Torus.∈ labelsOf wantedTail)
        (trans eq firstExact) member))
      (permuteMemberForward bubble source (included (Torus.there member)))
    continuation = certifiedReorder wantedTail (Vec.tail moved)
      distinctTail tailIncluded
  in record
    { reorderProgram = Product.compose (Product.fixHead (reorderProgram continuation)) bubble
    ; reorderExact = trans (fixHeadActs (reorderProgram continuation) moved)
        (cong₂ Vec._∷_ firstExact (reorderExact continuation))
    }

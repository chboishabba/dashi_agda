module DASHI.Mathematics.NumberTheory.FiniteWeightedReindexExact where

------------------------------------------------------------------------
-- REPO CROSS-POLLINATION
--
-- The Navier--Stokes Galerkin lane already uses proof-relevant list
-- permutations to justify exact finite reindexing before taking a fold; see
-- NSTriadKNPhysicalOutputFiberPermutationRound35Exact and
-- NSTriadKNPhysicalGalerkinIncidencePermutationRound38Exact.
--
-- DASHI CONTRIBUTION
--
-- Extract the arithmetic-neutral core needed by the partition lane.  A finite
-- weighted count is invariant under an exact list permutation, and a mapped
-- enumeration may therefore be replaced by its target enumeration without
-- appealing to quotient cardinality, proof irrelevance, or analytic limits.
--
-- This is deliberately generic: the same kernel can be reused for partition
-- deletion fibres, finite spectral reindexings, incidence sums, and other
-- finite double-counting arguments.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (map; length; _++_)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.AllPairs.Core as AllPairs
import Data.List.Relation.Unary.Unique.Propositional as Unique
import Data.List.Relation.Binary.Permutation.Propositional as Perm
import Data.List.Relation.Binary.Permutation.Propositional.Properties as PermP
open import Data.List.Relation.Unary.Any as Any using ()
import Data.Nat.Properties as NatP
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using
  (_≢_; cong; subst; sym; trans)

------------------------------------------------------------------------
-- Finite natural-valued folds.

foldNat : ∀ {A : Set} → (A → Nat) → List A → Nat
foldNat weight [] = 0
foldNat weight (x ∷ xs) = weight x + foldNat weight xs

foldMap :
  ∀ {A B : Set}
    (weight : B → Nat)
    (reindex : A → B)
    (items : List A) →
  foldNat weight (map reindex items)
  ≡ foldNat (λ item → weight (reindex item)) items
foldMap weight reindex [] = refl
foldMap weight reindex (x ∷ xs) =
  cong (weight (reindex x) +_) (foldMap weight reindex xs)

foldPointwise :
  ∀ {A : Set}
    (left right : A → Nat)
    (items : List A) →
  (∀ item → left item ≡ right item) →
  foldNat left items ≡ foldNat right items
foldPointwise left right [] agreement = refl
foldPointwise left right (x ∷ xs) agreement =
  cong₂ _+_
    (agreement x)
    (foldPointwise left right xs agreement)
  where
    cong₂ : ∀ {A B C : Set} (f : A → B → C)
      {x x' : A} {y y' : B} →
      x ≡ x' → y ≡ y' → f x y ≡ f x' y'
    cong₂ f refl refl = refl

------------------------------------------------------------------------
-- Exact fold invariance under the standard proof-relevant permutation type.

foldPermutationInvariant :
  ∀ {A : Set}
    (weight : A → Nat)
    {left right : List A} →
  left Perm.↭ right →
  foldNat weight left ≡ foldNat weight right
foldPermutationInvariant weight Perm.refl = refl
foldPermutationInvariant weight (Perm.prep x permutation) =
  cong (weight x +_) (foldPermutationInvariant weight permutation)
foldPermutationInvariant weight
    (Perm.swap {ys = ys} x y permutation) =
  trans
    (cong
      (λ tail → weight x + (weight y + tail))
      (foldPermutationInvariant weight permutation))
    (trans
      (sym (NatP.+-assoc (weight x) (weight y) (foldNat weight ys)))
      (trans
        (cong
          (λ pairSum → pairSum + foldNat weight ys)
          (NatP.+-comm (weight x) (weight y)))
        (NatP.+-assoc (weight y) (weight x) (foldNat weight ys))))
foldPermutationInvariant weight (Perm.trans first second) =
  trans
    (foldPermutationInvariant weight first)
    (foldPermutationInvariant weight second)

------------------------------------------------------------------------
-- Mapped reindexing theorem used by fibre-count arguments.

mappedPermutationPreservesFold :
  ∀ {A B : Set}
    (weight : B → Nat)
    (reindex : A → B)
    (source : List A)
    {target : List B} →
  map reindex source Perm.↭ target →
  foldNat (λ item → weight (reindex item)) source
  ≡ foldNat weight target
mappedPermutationPreservesFold weight reindex source permutation =
  trans
    (sym (foldMap weight reindex source))
    (foldPermutationInvariant weight permutation)

weightedMappedPermutationPreservesFold :
  ∀ {A B : Set}
    (sourceWeight : A → Nat)
    (targetWeight : B → Nat)
    (reindex : A → B)
    (source : List A)
    {target : List B} →
  (∀ item → sourceWeight item ≡ targetWeight (reindex item)) →
  map reindex source Perm.↭ target →
  foldNat sourceWeight source ≡ foldNat targetWeight target
weightedMappedPermutationPreservesFold
    sourceWeight targetWeight reindex source weightAgreement permutation =
  trans
    (foldPointwise sourceWeight
      (λ item → targetWeight (reindex item))
      source weightAgreement)
    (mappedPermutationPreservesFold targetWeight reindex source permutation)

------------------------------------------------------------------------
-- Constant-weight specialization: exact permutations preserve finite counts.

listLength : ∀ {A : Set} → List A → Nat
listLength [] = 0
listLength (_ ∷ xs) = 1 + listLength xs

foldOneIsLength :
  ∀ {A : Set} (items : List A) →
  foldNat (λ _ → 1) items ≡ listLength items
foldOneIsLength [] = refl
foldOneIsLength (_ ∷ xs) = cong (1 +_) (foldOneIsLength xs)

permutationPreservesLength :
  ∀ {A : Set} {left right : List A} →
  left Perm.↭ right →
  listLength left ≡ listLength right
permutationPreservesLength {left = left} {right = right} permutation =
  trans
    (sym (foldOneIsLength left))
    (trans
      (foldPermutationInvariant (λ _ → 1) permutation)
      (foldOneIsLength right))

------------------------------------------------------------------------
-- Generic K-free promotion from unique membership equivalence to permutation.
-- This is extracted from the physical-output-fibre closure rather than
-- importing a fluid-specific module into number theory.

removeAt :
  ∀ {A : Set} {x : A} {xs : List A} → x ∈ xs → List A
removeAt {xs = _ ∷ xs} (Any.here refl) = xs
removeAt {xs = y ∷ ys} (Any.there member) = y ∷ removeAt member

removeAtPermutation :
  ∀ {A : Set} {x : A} {xs : List A}
    (selected : x ∈ xs) →
  xs Perm.↭ (x ∷ removeAt selected)
removeAtPermutation (Any.here refl) = Perm.refl
removeAtPermutation {x = x} {xs = y ∷ ys} (Any.there selected) =
  Perm.trans
    (Perm.prep y (removeAtPermutation selected))
    (Perm.swap y x Perm.refl)

removeAtMemberOriginal :
  ∀ {A : Set} {x z : A} {xs : List A}
    (selected : x ∈ xs) →
  z ∈ removeAt selected → z ∈ xs
removeAtMemberOriginal (Any.here refl) member = Any.there member
removeAtMemberOriginal (Any.there selected) (Any.here equality) =
  Any.here equality
removeAtMemberOriginal (Any.there selected) (Any.there member) =
  Any.there (removeAtMemberOriginal selected member)

otherMemberSurvivesRemoval :
  ∀ {A : Set} {x z : A} {xs : List A}
    (selected : x ∈ xs) →
  z ∈ xs → z ≢ x → z ∈ removeAt selected
otherMemberSurvivesRemoval (Any.here refl) (Any.here equality) different =
  ⊥-elim (different equality)
otherMemberSurvivesRemoval (Any.here refl) (Any.there member) different = member
otherMemberSurvivesRemoval
    (Any.there selected) (Any.here equality) different =
  Any.here equality
otherMemberSurvivesRemoval
    (Any.there selected) (Any.there member) different =
  Any.there (otherMemberSurvivesRemoval selected member different)

allRemoveAt :
  ∀ {A : Set} {P : A → Set} {x : A} {xs : List A} →
  All.All P xs →
  (selected : x ∈ xs) →
  All.All P (removeAt selected)
allRemoveAt (All._∷_ px pxs) (Any.here refl) = pxs
allRemoveAt (All._∷_ px pxs) (Any.there selected) =
  All._∷_ px (allRemoveAt pxs selected)

removeAtUnique :
  ∀ {A : Set} {x : A} {xs : List A} →
  Unique.Unique xs →
  (selected : x ∈ xs) →
  Unique.Unique (removeAt selected)
removeAtUnique (AllPairs._∷_ fresh rest) (Any.here refl) = rest
removeAtUnique (AllPairs._∷_ fresh rest) (Any.there selected) =
  AllPairs._∷_
    (allRemoveAt fresh selected)
    (removeAtUnique rest selected)

removedElementFresh :
  ∀ {A : Set} {x : A} {xs : List A} →
  Unique.Unique xs →
  (selected : x ∈ xs) →
  x ∉ removeAt selected
removedElementFresh (AllPairs._∷_ fresh rest) (Any.here refl) member =
  All.lookup fresh member refl
removedElementFresh
    (AllPairs._∷_ fresh rest) (Any.there selected) (Any.here equality) =
  All.lookup fresh selected (sym equality)
removedElementFresh
    (AllPairs._∷_ fresh rest) (Any.there selected) (Any.there member) =
  removedElementFresh rest selected member

remainderMemberDifferent :
  ∀ {A : Set} {x z : A} {xs : List A} →
  Unique.Unique xs →
  (selected : x ∈ xs) →
  z ∈ removeAt selected →
  z ≢ x
remainderMemberDifferent unique selected member equality =
  removedElementFresh unique selected
    (subst (λ chosen → chosen ∈ removeAt selected) equality member)

consMemberToTailWhenDifferent :
  ∀ {A : Set} {x z : A} {xs : List A} →
  z ∈ (x ∷ xs) → z ≢ x → z ∈ xs
consMemberToTailWhenDifferent (Any.here equality) different =
  ⊥-elim (different equality)
consMemberToTailWhenDifferent (Any.there member) different = member

uniqueMembershipEquivalenceToPermutation :
  ∀ {A : Set} {xs ys : List A} →
  Unique.Unique xs →
  Unique.Unique ys →
  (∀ {z} → z ∈ xs → z ∈ ys) →
  (∀ {z} → z ∈ ys → z ∈ xs) →
  xs Perm.↭ ys
uniqueMembershipEquivalenceToPermutation
    {xs = []} {ys = []} sourceUnique targetUnique forward backward =
  Perm.refl
uniqueMembershipEquivalenceToPermutation
    {xs = []} {ys = y ∷ ys} sourceUnique targetUnique forward backward
  with backward (Any.here refl)
... | ()
uniqueMembershipEquivalenceToPermutation
    {xs = x ∷ xs} {ys = []} sourceUnique targetUnique forward backward
  with forward (Any.here refl)
... | ()
uniqueMembershipEquivalenceToPermutation
    {xs = x ∷ xs} {ys = y ∷ ys}
    (AllPairs._∷_ sourceFresh sourceTailUnique)
    targetUnique forward backward =
  let
    selected : x ∈ (y ∷ ys)
    selected = forward (Any.here refl)

    targetRemainderUnique : Unique.Unique (removeAt selected)
    targetRemainderUnique = removeAtUnique targetUnique selected

    forwardTail :
      ∀ {z} → z ∈ xs → z ∈ removeAt selected
    forwardTail member =
      otherMemberSurvivesRemoval
        selected
        (forward (Any.there member))
        (λ equality → All.lookup sourceFresh member (sym equality))

    backwardTail :
      ∀ {z} → z ∈ removeAt selected → z ∈ xs
    backwardTail member =
      consMemberToTailWhenDifferent
        (backward (removeAtMemberOriginal selected member))
        (remainderMemberDifferent targetUnique selected member)

    tailPermutation : xs Perm.↭ removeAt selected
    tailPermutation =
      uniqueMembershipEquivalenceToPermutation
        sourceTailUnique targetRemainderUnique forwardTail backwardTail
  in
  Perm.trans
    (Perm.prep x tailPermutation)
    (Perm.↭-sym (removeAtPermutation selected))


------------------------------------------------------------------------
-- Constructive finite permutation decision.  Uses the same removal
-- operation and proof-relevant permutation as the uniform reindexing
-- theorem above.  The negative branch cancels a selected occurrence,
-- not just its weight or cardinality.

memberDecision :
  ∀ {A : Set} →
  ((x y : A) → Dec (x ≡ y)) →
  (x : A) (xs : List A) → Dec (x ∈ xs)
memberDecision eq? x [] = no (λ ())
memberDecision eq? x (y ∷ ys) with eq? x y
... | yes eq = yes (Any.here eq)
... | no apart with memberDecision eq? x ys
...   | yes member = yes (Any.there member)
...   | no absent = no (λ { (Any.here eq) → apart eq
                           ; (Any.there member) → absent member })

permutationDecision :
  ∀ {A : Set} →
  ((x y : A) → Dec (x ≡ y)) →
  (xs ys : List A) → Dec (xs Perm.↭ ys)
permutationDecision eq? [] [] = yes Perm.refl
permutationDecision eq? [] (y ∷ ys) =
  no (λ p → PermP.¬x∷xs↭[] (Perm.↭-sym p))
permutationDecision eq? (x ∷ xs) ys with memberDecision eq? x ys
... | no absent = no (λ p → absent (PermP.∈-resp-↭ p (Any.here refl)))
... | yes member with permutationDecision eq? xs (removeAt member)
...   | yes tail = yes (Perm.trans (Perm.prep x tail)
                           (Perm.↭-sym (removeAtPermutation member)))
...   | no absent = no (λ p → absent
      (PermP.drop-∷ (Perm.trans p (removeAtPermutation member))))


------------------------------------------------------------------------
-- Constructive finite injection plus equal cardinality yields an exact
-- enumeration permutation. No search or target uniqueness hypothesis.
removeAtLength :
  ∀ {A : Set} {x : A} {xs : List A} (selected : x ∈ xs) →
  length xs ≡ suc (length (removeAt selected))
removeAtLength (Any.here refl) = refl
removeAtLength (Any.there selected) = cong suc (removeAtLength selected)

subsetSameLengthToPermutation :
  ∀ {A : Set} {xs ys : List A} →
  Unique.Unique xs → length xs ≡ length ys →
  (∀ {z} → z ∈ xs → z ∈ ys) →
  xs Perm.↭ ys
subsetSameLengthToPermutation {xs = []} {ys = []} unique count forward =
  Perm.refl
subsetSameLengthToPermutation {xs = []} {ys = y ∷ ys} unique () forward
subsetSameLengthToPermutation {xs = x ∷ xs} {ys = []} unique () forward
subsetSameLengthToPermutation {xs = x ∷ xs} {ys = y ∷ ys}
    (AllPairs._∷_ fresh rest) count forward =
  let
    selected : x ∈ (y ∷ ys)
    selected = forward (Any.here refl)

    tailCount : length xs ≡ length (removeAt selected)
    tailCount = NatP.suc-injective (trans count (removeAtLength selected))

    tailForward : ∀ {z} → z ∈ xs → z ∈ removeAt selected
    tailForward member =
      otherMemberSurvivesRemoval selected (forward (Any.there member))
        (λ equality → All.lookup fresh member (sym equality))
  in
  Perm.trans
    (Perm.prep x (subsetSameLengthToPermutation rest tailCount tailForward))
    (Perm.↭-sym (removeAtPermutation selected))


------------------------------------------------------------------------
-- Multiplicity reflection: the existing weighted fold is also a
-- complete invariant for list permutation when all singleton weights
-- agree. Reuse occurrence removal, including repeated elements.
indicator : ∀ {A : Set} → ((x y : A) → Dec (x ≡ y)) → A → A → Nat
indicator eq? x y with eq? x y
... | yes _ = 1
... | no _ = 0

indicatorSelf : ∀ {A : Set} (eq? : (x y : A) → Dec (x ≡ y)) x →
  indicator eq? x x ≡ 1
indicatorSelf eq? x with eq? x x
... | yes _ = refl
... | no apart = ⊥-elim (apart refl)

countNat : ∀ {A : Set} → ((x y : A) → Dec (x ≡ y)) → A → List A → Nat
countNat eq? x = foldNat (indicator eq? x)

positiveCountMember : ∀ {A : Set} (eq? : (x y : A) → Dec (x ≡ y))
  (x : A) (xs : List A) → countNat eq? x xs ≢ 0 → x ∈ xs
positiveCountMember eq? x [] nonzero = ⊥-elim (nonzero refl)
positiveCountMember eq? x (y ∷ ys) nonzero with eq? x y
... | yes same = Any.here same
... | no _ = Any.there (positiveCountMember eq? x ys nonzero)

countComplete : ∀ {A : Set} (eq? : (x y : A) → Dec (x ≡ y))
  (xs ys : List A) →
  (∀ x → countNat eq? x xs ≡ countNat eq? x ys) →
  xs Perm.↭ ys
countComplete eq? [] [] same = Perm.refl
countComplete eq? [] (y ∷ ys) same =
  ⊥-elim (NatP.1+n≢0
    (trans (sym (cong (_+ countNat eq? y ys) (indicatorSelf eq? y)))
      (sym (same y))))
countComplete eq? (x ∷ xs) ys same =
  Perm.trans (Perm.prep x (countComplete eq? xs (removeAt selected) tailSame))
    (Perm.↭-sym (removeAtPermutation selected))
  where
    selected : x ∈ ys
    selected = positiveCountMember eq? x ys (λ zeroCount →
      NatP.1+n≢0
        (trans (sym (cong (_+ countNat eq? x xs) (indicatorSelf eq? x)))
          (trans (same x) zeroCount)))

    tailSame : ∀ z → countNat eq? z xs ≡ countNat eq? z (removeAt selected)
    tailSame z = NatP.+-cancelˡ-≡ (indicator eq? z x)
      (trans (same z)
        (foldPermutationInvariant (indicator eq? z) (removeAtPermutation selected)))


-- Append and occurrence-level separation, used by pointed orbit charts.
foldAppend : ∀ {A : Set} (f : A → Nat) (xs ys : List A) →
  foldNat f (xs ++ ys) ≡ foldNat f xs + foldNat f ys
foldAppend f [] ys = refl
foldAppend f (x ∷ xs) ys =
  trans (cong (f x +_) (foldAppend f xs ys))
    (sym (NatP.+-assoc (f x) (foldNat f xs) (foldNat f ys)))

mapMemberBack : ∀ {A B : Set} (f : A → B) {z : B} (xs : List A) →
  z ∈ map f xs → Σ A (λ x → (x ∈ xs) × (z ≡ f x))
mapMemberBack f [] ()
mapMemberBack f (x ∷ xs) (Any.here eq) = x , Any.here refl , eq
mapMemberBack f (x ∷ xs) (Any.there mem) with mapMemberBack f xs mem
... | y , member , eq = y , Any.there member , eq

appendMemberSplit : ∀ {A : Set} {z : A} (xs ys : List A) →
  z ∈ (xs ++ ys) → (z ∈ xs) ⊎ (z ∈ ys)
appendMemberSplit [] ys mem = inj₂ mem
appendMemberSplit (x ∷ xs) ys (Any.here eq) = inj₁ (Any.here eq)
appendMemberSplit (x ∷ xs) ys (Any.there mem) with appendMemberSplit xs ys mem
... | inj₁ left = inj₁ (Any.there left)
... | inj₂ right = inj₂ right

allFromMembers : ∀ {A : Set} {P : A → Set} (xs : List A) →
  (∀ {x} → x ∈ xs → P x) → All.All P xs
allFromMembers [] f = All.[]
allFromMembers (x ∷ xs) f =
  All._∷_ (f (Any.here refl)) (allFromMembers xs (λ m → f (Any.there m)))

uniqueAppendSeparated : ∀ {A : Set} (xs ys : List A) →
  Unique.Unique xs → Unique.Unique ys →
  (∀ {z} → z ∈ xs → z ∈ ys → ⊥) →
  Unique.Unique (xs ++ ys)
uniqueAppendSeparated [] ys uniqueX uniqueY disjoint = uniqueY
uniqueAppendSeparated (x ∷ xs) ys (AllPairs._∷_ fresh rest) uniqueY disjoint =
  AllPairs._∷_ (allFromMembers (xs ++ ys) apart)
    (uniqueAppendSeparated xs ys rest uniqueY (λ l r → disjoint (Any.there l) r))
  where
    apart : ∀ {z} → z ∈ (xs ++ ys) → x ≢ z
    apart mem eq with appendMemberSplit xs ys mem
    ... | inj₁ left = All.lookup fresh left eq
    ... | inj₂ right = disjoint (Any.here (sym eq)) right


-- Membership-restricted injectivity suffices for unique mapped lists.
uniqueMapOnMembers : ∀ {A B : Set} (f : A → B) (xs : List A) →
  Unique.Unique xs →
  (∀ {x y} → x ∈ xs → y ∈ xs → f x ≡ f y → x ≡ y) →
  Unique.Unique (map f xs)
uniqueMapOnMembers f [] unique injective = AllPairs.[]
uniqueMapOnMembers f (x ∷ xs) (AllPairs._∷_ fresh rest) injective =
  AllPairs._∷_ (allFromMembers (map f xs) apart)
    (uniqueMapOnMembers f xs rest (λ mx my → injective (Any.there mx) (Any.there my)))
  where
    apart : ∀ {z} → z ∈ map f xs → f x ≢ z
    apart mem eq with mapMemberBack f xs mem
    ... | y , member , same =
      All.lookup fresh member
        (injective (Any.here refl) (Any.there member) (trans eq same))


-- Fixed-point-free involutions split the actual enumeration into pairs.
-- Fuel is the exact list length; each recursive step removes two
-- occurrences. No termination override or choice principle.
module InvolutionPairs {A : Set}
  (flip : A → A) where

  pairParity : ∀ (n : Nat) (xs : List A) → length xs ≡ n →
    Unique.Unique xs →
    (∀ {x} → x ∈ xs → flip x ∈ xs) →
    (∀ {x} → x ∈ xs → flip (flip x) ≡ x) →
    (∀ {x} → x ∈ xs → flip x ≢ x) →
    Σ Nat (λ k → n ≡ k + k)
  pairParity zero [] refl unique closed involutive free = 0 , refl
  pairParity zero (x ∷ xs) () unique closed involutive free
  pairParity (suc n) [] () unique closed involutive free
  pairParity (suc zero) (x ∷ []) refl unique closed involutive free
    with consMemberToTailWhenDifferent (closed (Any.here refl)) (free (Any.here refl))
  ... | ()
  pairParity (suc zero) (x ∷ y ∷ xs) () unique closed involutive free
  pairParity (suc (suc n)) (x ∷ xs) count
    (AllPairs._∷_ fresh rest) closed involutive free
    = liftEven (pairParity n remaining remainingLength
      (removeAtUnique rest selected) closedRemaining
      (λ mem → involutive (original mem)) (λ mem → free (original mem)))
    where
      liftEven : Σ Nat (λ k → n ≡ k + k) → Σ Nat (λ k → suc (suc n) ≡ k + k)
      liftEven (k , even) = suc k , trans (cong (λ v → suc (suc v)) even)
        (cong suc (sym (NatP.+-suc k k)))

      selected : flip x ∈ xs
      selected = consMemberToTailWhenDifferent
        (closed (Any.here refl)) (free (Any.here refl))

      remaining : List A
      remaining = removeAt selected

      remainingLength : length remaining ≡ n
      remainingLength = NatP.suc-injective
        (trans (sym (removeAtLength selected)) (NatP.suc-injective count))

      original : ∀ {z} → z ∈ remaining → z ∈ (x ∷ xs)
      original m = Any.there (removeAtMemberOriginal selected m)

      closedRemaining : ∀ {z} → z ∈ remaining → flip z ∈ remaining
      closedRemaining {z} m =
        otherMemberSurvivesRemoval selected
          (consMemberToTailWhenDifferent (closed (original m)) notX) notPartner
        where
          notX : flip z ≢ x
          notX eq = remainderMemberDifferent rest selected m
            (trans (sym (involutive (original m))) (cong flip eq))
          notPartner : flip z ≢ flip x
          notPartner eq = All.lookup fresh (removeAtMemberOriginal selected m)
            (sym (trans (sym (involutive (original m)))
              (trans (cong flip eq) (involutive (Any.here refl)))))

  evenCardinality : (xs : List A) → Unique.Unique xs →
    (∀ {x} → x ∈ xs → flip x ∈ xs) →
    (∀ {x} → x ∈ xs → flip (flip x) ≡ x) →
    (∀ {x} → x ∈ xs → flip x ≢ x) →
    Σ Nat (λ k → length xs ≡ k + k)
  evenCardinality xs unique closed involutive free =
    pairParity (length xs) xs refl unique closed involutive free


-- Removing a fixed point preserves closure under an involution.
fixedRemovalClosed : ∀ {A : Set} (flip : A → A) {xs : List A} {a : A}
  (selected : a ∈ xs) → Unique.Unique xs →
  (∀ {x} → x ∈ xs → flip x ∈ xs) →
  (∀ {x} → x ∈ xs → flip (flip x) ≡ x) →
  flip a ≡ a →
  ∀ {x} → x ∈ removeAt selected → flip x ∈ removeAt selected
fixedRemovalClosed flip selected unique closed involutive fixed {x} member =
  otherMemberSurvivesRemoval selected (closed original) apart
  where
    original = removeAtMemberOriginal selected member
    apart : flip x ≢ _
    apart eq = remainderMemberDifferent unique selected member
      (trans (sym (involutive original)) (trans (cong flip eq) fixed))

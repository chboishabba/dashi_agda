module DASHI.Physics.QuantumSensors.NVSevenLevelTaggedKrausPartitionExact where

-- The actual Gram expansion with its Kraus labels retained.
-- Partitioning leaves constructs the unselected CP remainder directly,
-- without subtracting arbitrary matrices or using a spectral oracle.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _≤_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import DASHI.Physics.QuantumSensors.NVSevenLevelCoherentJumpLiftExact as S
import DASHI.Physics.QuantumSensors.NVSevenLevelRationalChannelExact as K
import DASHI.Physics.QuantumSensors.NVSevenLevelAncillaryGramChannelExact as G
import DASHI.Physics.QuantumSensors.NVSevenLevelDensityActionExact as D
import DASHI.Physics.QuantumSensors.NVSevenLevelShelfResetExact as R
import DASHI.Physics.QuantumSensors.NVCayleyFullHamiltonianStepExact as C
import DASHI.Physics.QuantumSensors.NVTransversePreparationExact as Q
open S using (Level; gp; gz; gm; ep; ez; em; shelf)

data Tree (A : Set) : Set where
  leaf : List R.Outcome → (A → G.Vector) → Tree A
  weighted : (q : ℚ) → 0ℚ ≤ q → Tree A → Tree A
  plus : Tree A → Tree A → Tree A

erase : ∀ {A} → Tree A → G.Gram A
erase (leaf tag x) = G.pure x
erase (weighted q nn g) = G.weighted q nn (erase g)
erase (plus g f) = G.plus (erase g) (erase f)

tagInput : ∀ {A} → G.Gram A → Tree A
tagInput (G.pure x) = leaf [] x
tagInput (G.weighted q nn g) = weighted q nn (tagInput g)
tagInput (G.plus g f) = plus (tagInput g) (tagInput f)

eraseInput : ∀ {A} (g : G.Gram A) → erase (tagInput g) ≡ g
eraseInput (G.pure x) = refl
eraseInput (G.weighted q nn g) = cong (G.weighted q nn) (eraseInput g)
eraseInput (G.plus g f) = cong₂ G.plus (eraseInput g) (eraseInput f)

sumTree : ∀ {A} → (Level → Tree A) → Tree A
sumTree f = plus (plus (plus (plus (plus (plus (f gp) (f gz)) (f gm)) (f ep)) (f ez)) (f em)) (f shelf)

eraseSum : ∀ {A} (f : Level → Tree A) →
  erase (sumTree f) ≡ G.sumGram (λ j → erase (f j))
eraseSum f = refl

advanceLeaf : ∀ {A} → G.Interval → List R.Outcome → (A → G.Vector) → Tree A
advanceLeaf i tag x = plus
  (leaf (R.hold ∷ tag) (λ a → R.advanceOutcome i R.hold (x a)))
  (sumTree (λ j → sumTree (λ k → weighted
    (K.weight (G.rates i) (G.jumpTime i) j k)
    (K.weightNonnegative (G.rates i) (G.jumpTime i) (G.admissible i) j k)
    (leaf (R.jump j k ∷ tag) (λ a → R.advanceOutcome i (R.jump j k) (x a))))))

advance : ∀ {A} → G.Interval → Tree A → Tree A
advance i (leaf tag x) = advanceLeaf i tag x
advance i (weighted q nn g) = weighted q nn (advance i g)
advance i (plus g f) = plus (advance i g) (advance i f)

eraseAdvance : ∀ {A} (i : G.Interval) (g : Tree A) →
  erase (advance i g) ≡ G.advance i (erase g)
eraseAdvance i (leaf tag x) = refl
eraseAdvance i (weighted q nn g) = cong (G.weighted q nn) (eraseAdvance i g)
eraseAdvance i (plus g f) = cong₂ G.plus (eraseAdvance i g) (eraseAdvance i f)

history : ∀ {A} → List G.Interval → Tree A → Tree A
history [] g = g
history (i ∷ is) g = history is (advance i g)

eraseHistory : ∀ {A} (is : List G.Interval) (g : Tree A) →
  erase (history is g) ≡ G.history is (erase g)
eraseHistory [] g = refl
eraseHistory (i ∷ is) g =
  trans (eraseHistory is (advance i g)) (cong (G.history is) (eraseAdvance i g))

actualTree : ∀ {A} → G.Interval → G.Gram A → Tree A
actualTree i g = history (i ∷ i ∷ i ∷ []) (tagInput g)

actualTreeExact : ∀ {A} (i : G.Interval) (g : G.Gram A) →
  erase (actualTree i g) ≡ G.history (i ∷ i ∷ i ∷ []) g
actualTreeExact i g =
  trans (eraseHistory (i ∷ i ∷ i ∷ []) (tagInput g))
    (cong (G.history (i ∷ i ∷ i ∷ [])) (eraseInput g))

-- Tags are stored in reverse chronological order. Exact original
-- nine distinct paths; every other leaf goes to the complementary map.
selected : List R.Outcome → Bool
selected (R.hold ∷ R.jump ep shelf ∷ R.jump gp ep ∷ []) = true
selected (R.hold ∷ R.jump ez shelf ∷ R.jump gz ez ∷ []) = true
selected (R.hold ∷ R.jump em shelf ∷ R.jump gm em ∷ []) = true
selected (R.hold ∷ R.hold ∷ R.jump ep shelf ∷ []) = true
selected (R.hold ∷ R.hold ∷ R.jump ez shelf ∷ []) = true
selected (R.hold ∷ R.hold ∷ R.jump em shelf ∷ []) = true
selected (R.jump ep shelf ∷ R.jump gp ep ∷ R.jump shelf gz ∷ []) = true
selected (R.jump ez shelf ∷ R.jump gz ez ∷ R.jump shelf gz ∷ []) = true
selected (R.jump em shelf ∷ R.jump gm em ∷ R.jump shelf gz ∷ []) = true
selected _ = false

pathTag : R.Path → List R.Outcome
pathTag p = R.third p ∷ R.second p ∷ R.first p ∷ []

-- Literal ordered enumeration agrees with the original reset owner.
allSelected : (ps : List R.Path) → Bool
allSelected [] = true
allSelected (p ∷ ps) with selected (pathTag p)
... | true = allSelected ps
... | false = false

originalSelected : allSelected R.selected ≡ true
originalSelected = refl

not : Bool → Bool
not true = false
not false = true

zeroGram : ∀ {A} → (A → G.Vector) → G.Gram A
zeroGram x = G.weighted 0ℚ QP.≤-refl (G.pure x)

filter : ∀ {A} → (List R.Outcome → Bool) → Tree A → G.Gram A
filter keep (leaf tag x) with keep tag
... | true = G.pure x
... | false = zeroGram x
filter keep (weighted q nn g) = G.weighted q nn (filter keep g)
filter keep (plus g f) = G.plus (filter keep g) (filter keep f)

zeroC : Q.Cℚ
zeroC = Q.complex 0ℚ 0ℚ

zeroScale : (z : Q.Cℚ) → C.scale 0ℚ z ≡ zeroC
zeroScale (Q.complex a b) = cong₂ Q.complex (solve (a ∷ [])) (solve (b ∷ []))

addZeroR : (z : Q.Cℚ) → C.add z zeroC ≡ z
addZeroR (Q.complex a b) = cong₂ Q.complex (solve (a ∷ [])) (solve (b ∷ []))

addZeroL : (z : Q.Cℚ) → C.add zeroC z ≡ z
addZeroL (Q.complex a b) = cong₂ Q.complex (solve (a ∷ [])) (solve (b ∷ []))

scaleSplit : (q : ℚ) (x y : Q.Cℚ) →
  C.add (C.scale q x) (C.scale q y) ≡ C.scale q (C.add x y)
scaleSplit q (Q.complex a b) (Q.complex c d) =
  cong₂ Q.complex (solve (q ∷ a ∷ c ∷ [])) (solve (q ∷ b ∷ d ∷ []))

shuffle : (a b c d : Q.Cℚ) →
  C.add (C.add a b) (C.add c d) ≡ C.add (C.add a c) (C.add b d)
shuffle (Q.complex a e) (Q.complex b f) (Q.complex c g) (Q.complex d h) =
  cong₂ Q.complex (solve (a ∷ b ∷ c ∷ d ∷ [])) (solve (e ∷ f ∷ g ∷ h ∷ []))

-- Complement partition holds on every ancillary block, not only
-- traces, so both positive submaps are literally parts of the channel.
partitionBlock : ∀ {A} (keep : List R.Outcome → Bool) (t : Tree A)
  (a b : A) (j k : Level) →
  C.add (G.block (filter keep t) a b j k)
    (G.block (filter (λ tag → not (keep tag)) t) a b j k) ≡
  G.block (erase t) a b j k
partitionBlock keep (leaf tag x) a b j k with keep tag
... | true = trans (cong (C.add (G.cross (x a) (x b) j k)) (zeroScale _)) (addZeroR _)
... | false = trans (cong (λ z → C.add z (G.cross (x a) (x b) j k)) (zeroScale _)) (addZeroL _)
partitionBlock keep (weighted q nn g) a b j k =
  trans (scaleSplit q _ _) (cong (C.scale q) (partitionBlock keep g a b j k))
partitionBlock keep (plus g f) a b j k =
  trans (shuffle _ _ _ _) (cong₂ C.add (partitionBlock keep g a b j k) (partitionBlock keep f a b j k))

selectedGram : ∀ {A} → G.Interval → G.Gram A → G.Gram A
selectedGram i g = filter selected (actualTree i g)

complementGram : ∀ {A} → G.Interval → G.Gram A → G.Gram A
complementGram i g = filter (λ tag → not (selected tag)) (actualTree i g)

actualPartition : ∀ {A} (i : G.Interval) (g : G.Gram A)
  (a b : A) (j k : Level) →
  C.add (G.block (selectedGram i g) a b j k) (G.block (complementGram i g) a b j k) ≡
  G.block (G.history (i ∷ i ∷ i ∷ []) g) a b j k
actualPartition i g a b j k =
  trans (partitionBlock selected (actualTree i g) a b j k)
    (cong (λ z → G.block z a b j k) (actualTreeExact i g))

-- Positivity of both pieces comes from their actual Gram construction,
-- not an assumption that a difference of positive maps stays positive.
selectedNN : ∀ {A} (i : G.Interval) (g : G.Gram A)
  (test : (A → G.Vector) → Q.Cℚ) → 0ℚ ≤ G.gramTest test (selectedGram i g)
selectedNN i g test = G.gramTestNN test (selectedGram i g)

complementNN : ∀ {A} (i : G.Interval) (g : G.Gram A)
  (test : (A → G.Vector) → Q.Cℚ) → 0ℚ ≤ G.gramTest test (complementGram i g)
complementNN i g test = G.gramTestNN test (complementGram i g)

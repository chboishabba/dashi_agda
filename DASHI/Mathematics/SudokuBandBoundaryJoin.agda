module DASHI.Mathematics.SudokuBandBoundaryJoin where

open import DASHI.Core.Prelude
open import Data.Fin using (Fin)
import DASHI.Mathematics.SudokuExactCoverContraction as C
import DASHI.Mathematics.SudokuIndexedCarrier as I

-- Literal region/boundary incidence on the original six-coordinate carrier.
-- A band is the high row coordinate. Box-digit remains internal because
-- the box high coordinate is literally the high row coordinate.
data Kind (B : Set) : Set where
  internal : B → Kind B
  boundary : Kind B

bandOf : ∀ {n} → I.Candidate n → Fin n
bandOf ((r , _) , _ , _) = r

kindOf : ∀ {n} → I.Constraint n → Kind (Fin n)
kindOf (I.cell (r , _) c) = internal r
kindOf (I.rowDigit (r , _) d) = internal r
kindOf (I.colDigit c d) = boundary
kindOf (I.boxDigit (r , _) d) = internal r

internalOwner : ∀ {n} {c : I.Candidate n} {q : I.Constraint n} {b : Fin n} →
  I.Incident c q → kindOf q ≡ internal b → bandOf c ≡ b
internalOwner (I.inCell (r , l) c d) refl = refl
internalOwner (I.inRow (r , l) c d) refl = refl
internalOwner (I.inCol r c d) ()
internalOwner (I.inBox (r , l) c d) refl = refl

-- Reuse original ExactCover, not a second notion of global Sudoku.
module Join (Candidate Constraint Band : Set)
  (Incident : Candidate → Constraint → Set)
  (owner : Candidate → Band)
  (kind : Constraint → Kind Band)
  (confined : ∀ {c q b} → Incident c q → kind q ≡ internal b → owner c ≡ b)
  where

  module Cover = C.Cover Candidate Constraint Incident

  record Region (b : Band) : Set₁ where
    field
      selected : Candidate → Set
      belongs : ∀ {c} → selected c → owner c ≡ b
      inside : (q : Constraint) → kind q ≡ internal b →
        Σ Candidate (λ c → selected c × Incident c q)
      noRepeat : ∀ {c d q} → selected c → Incident c q →
        selected d → Incident d q → c ≡ d
  open Region

  -- A signature bit is occupied iff the region has an incident selected
  -- candidate. Local noRepeat makes it an at-most-one occupancy.
  Signature : (rs : (b : Band) → Region b) → Band → Constraint → Set
  Signature rs b q = Σ Candidate (λ c → selected (rs b) c × Incident c q)

  record JoinedBoundary (rs : (b : Band) → Region b) : Set where
    field
      fills : (q : Constraint) → kind q ≡ boundary →
        Σ Band (λ b → Signature rs b q)
      disjoint : (q : Constraint) → kind q ≡ boundary →
        (b d : Band) → Signature rs b q → Signature rs d q → b ≡ d
  open JoinedBoundary

  assembled : ((b : Band) → Region b) → Candidate → Set
  assembled rs c = Σ Band (λ b → selected (rs b) c)

  internalBand : ∀ {rs c q b k} → selected (rs b) c →
    Incident c q → kind q ≡ internal k → b ≡ k
  internalBand {rs} {b = b} s i eq =
    trans (sym (belongs (rs b) s)) (confined i eq)

  assembleCovers : (rs : (b : Band) → Region b) → JoinedBoundary rs →
    (q : Constraint) → Σ Candidate (λ c → assembled rs c × Incident c q)
  assembleCovers rs joint q with kind q in eq
  ... | internal b with inside (rs b) q eq
  ...   | c , s , i = c , (b , s) , i
  assembleCovers rs joint q | boundary with fills joint q eq
  ...   | b , c , s , i = c , (b , s) , i

  assembleUnique : (rs : (b : Band) → Region b) → JoinedBoundary rs →
    ∀ {c d q} → assembled rs c → Incident c q →
      assembled rs d → Incident d q → c ≡ d
  assembleUnique rs joint {c} {d} {q} (b , sc) ic (k , sd) id
    with kind q in eq
  ... | internal j with trans (internalBand {rs = rs} sc ic eq)
                            (sym (internalBand {rs = rs} sd id eq))
  ...   | refl = noRepeat (rs b) sc ic sd id
  assembleUnique rs joint {c} {d} {q} (b , sc) ic (k , sd) id
    | boundary with disjoint joint q eq b k (c , sc , ic) (d , sd , id)
  ...   | refl = noRepeat (rs b) sc ic sd id

  assemble : (rs : (b : Band) → Region b) → JoinedBoundary rs →
    Cover.ExactCover (assembled rs)
  assemble rs joint = record
    { covers = assembleCovers rs joint
    ; unique = assembleUnique rs joint }

  restrict : ∀ {S} → Cover.ExactCover S → (b : Band) → Region b
  restrict {S} cover b = record
    { selected = λ c → S c × (owner c ≡ b)
    ; belongs = proj₂
    ; inside = λ q eq → insideProof q eq
    ; noRepeat = λ sc ic sd id → Cover.unique cover (proj₁ sc) ic (proj₁ sd) id }
    where
    insideProof : (q : Constraint) → kind q ≡ internal b →
      Σ Candidate (λ c → (S c × (owner c ≡ b)) × Incident c q)
    insideProof q eq with Cover.covers cover q
    ... | c , sc , ic = c , (sc , confined ic eq) , ic

  restrictedBoundary : ∀ {S} (cover : Cover.ExactCover S) →
    JoinedBoundary (restrict cover)
  restrictedBoundary cover = record
    { fills = λ q eq → fill q
    ; disjoint = λ q eq b k sc sd → separate sc sd }
    where
    fill : (q : Constraint) → Σ Band (λ b → Signature (restrict cover) b q)
    fill q with Cover.covers cover q
    ... | c , sc , ic = owner c , c , (sc , refl) , ic

    separate : ∀ {q b k} → Signature (restrict cover) b q →
      Signature (restrict cover) k q → b ≡ k
    separate (c , (sc , bc) , ic) (d , (sd , kd) , id) =
      trans (sym bc) (trans (cong owner (Cover.unique cover sc ic sd id)) kd)

  -- Backward productive-key support receiver. Changing a local interior
  -- while retaining each boundary occupancy preserves the whole join.
  -- These maps are on actual local incidence witnesses, not equality
  -- of scalar counts. The caller must prove both directions for each key.
  replaceBoundary :
    (rs ts : (b : Band) → Region b) →
    (∀ b q → Signature rs b q → Signature ts b q) →
    (∀ b q → Signature ts b q → Signature rs b q) →
    JoinedBoundary rs → JoinedBoundary ts
  replaceBoundary rs ts forward backward joint = record
    { fills = λ q eq → fill q eq
    ; disjoint = λ q eq b k sb sk →
        disjoint joint q eq b k (backward b q sb) (backward k q sk) }
    where
    fill : (q : Constraint) → kind q ≡ boundary →
      Σ Band (λ b → Signature ts b q)
    fill q eq with fills joint q eq
    ... | b , sig = b , forward b q sig

  productiveInterior :
    (rs ts : (b : Band) → Region b) →
    (∀ b q → Signature rs b q → Signature ts b q) →
    (∀ b q → Signature ts b q → Signature rs b q) →
    JoinedBoundary rs →
    (b : Band) (c : Candidate) → selected (ts b) c →
    Cover.ExactCover (assembled ts) × assembled ts c
  productiveInterior rs ts forward backward joint b c sc =
    assemble ts (replaceBoundary rs ts forward backward joint) , b , sc

  -- Exact pointwise selected-state reopening, no function extensionality.
  reopenForward : ∀ {S} (cover : Cover.ExactCover S) {c} →
    S c → assembled (restrict cover) c
  reopenForward cover {c} sc = owner c , sc , refl

  reopenBackward : ∀ {S} (cover : Cover.ExactCover S) {c} →
    assembled (restrict cover) c → S c
  reopenBackward cover (b , sc , eq) = sc

module SudokuBandJoin (n : Nat) =
  Join (I.Candidate n) (I.Constraint n) (Fin n) I.Incident bandOf kindOf internalOwner

-- Exact capped counting arithmetic used by the native 0/1/2 consumer.
-- Finite local table multiplicities are not substituted for their witnesses.
cap : Nat → Nat
cap zero = 0
cap (suc zero) = 1
cap (suc (suc n)) = 2

capPlus : (a b : Nat) → cap (a + b) ≡ cap (cap a + cap b)
capPlus zero zero = refl
capPlus zero (suc zero) = refl
capPlus zero (suc (suc b)) = refl
capPlus (suc zero) zero = refl
capPlus (suc zero) (suc b) with b
... | zero = refl
... | suc n = refl
capPlus (suc (suc a)) b = refl

capTimes : (a b : Nat) → cap (a * b) ≡ cap (cap a * cap b)
capTimes zero b = refl
capTimes (suc a) zero
  rewrite *-zeroʳ (suc a) | *-zeroʳ (cap (suc a)) = refl
capTimes (suc zero) (suc zero) = refl
capTimes (suc zero) (suc (suc b)) = refl
capTimes (suc (suc a)) (suc zero) rewrite *-identityʳ (suc (suc a)) = refl
capTimes (suc (suc a)) (suc (suc b)) = refl

-- CF.CoarseFineReopening is the canonical source owner for an actual
-- compiled table's signature plus retained local witness. The above
-- theorem identifies the precise incidence-specific gluing law; the
-- finite bitmask enumeration and native wire correspondence are separate
-- acceptance leaves, not additional assumptions about the global solution.

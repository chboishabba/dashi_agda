module DASHI.Governance.AgnotologyFiniteLanguageStrictWitnessExact where

open import DASHI.Core.Prelude
import DASHI.Core.TypedDependencyCore as T
import DASHI.Core.FutureObservationLanguageQuotientExact as Future
import DASHI.Governance.AgnotologyFiniteLanguageReplayExact as Replay
import DASHI.Governance.AgnotologyFaceSuccessorMatchingExact as Matching

-- Standard finite branching/trace distinction, synthetic DASHI regression.
-- Same constant query, distinct availability branching. This is a concrete
-- inhabitant of the admitted subset replay semantics, not a new conditional
-- inverse theorem or an empirical institution model.

data State : Set where x y p q r t : State
data Action : Set where a b c : Action

data In {A : Set} (v : A) : List A → Set where
  here : ∀ {rest} → In v (v ∷ rest)
  there : ∀ {u rest} → In v rest → In v (u ∷ rest)

append : ∀ {A : Set} → List A → List A → List A
append [] ys = ys
append (u ∷ xs) ys = u ∷ append xs ys

splitAppend : ∀ {A : Set} {v : A} (xs ys : List A) →
  In v (append xs ys) → In v xs ⊎ In v ys
splitAppend [] ys m = inj₂ m
splitAppend (u ∷ xs) ys here = inj₁ here
splitAppend (u ∷ xs) ys (there m) with splitAppend xs ys m
... | inj₁ left = inj₁ (there left)
... | inj₂ right = inj₂ right

intoLeft : ∀ {A : Set} {v : A} {xs : List A} (ys : List A) →
  In v xs → In v (append xs ys)
intoLeft ys here = here
intoLeft ys (there m) = there (intoLeft ys m)

intoRight : ∀ {A : Set} {v : A} (xs : List A) {ys : List A} →
  In v ys → In v (append xs ys)
intoRight [] m = m
intoRight (u ∷ xs) m = there (intoRight xs m)

singleton : State → List State
singleton w = w ∷ []

singletonIn : ∀ {v w : State} → In v (singleton w) → v ≡ w
singletonIn here = refl
singletonIn (there ())

rows : State → Action → List State
rows x a = p ∷ q ∷ []
rows y a = r ∷ []
rows p b = t ∷ []
rows q c = t ∷ []
rows r b = t ∷ []
rows r c = t ∷ []
rows _ _ = []

label : Action → String
label a = "a"
label b = "b"
label c = "c"

system : T.DependentActionSystem State Action
system = record
  { Precondition = λ _ _ → ⊤
  ; Postcondition = λ before act after → In after (rows before act)
  ; actionLabel = label
  }

move : (u : State) (act : Action) (v : State) →
  In v (rows u act) → T.AdmissibleAction system u act
move u act v m = record
  { precondition = tt ; after = v ; postcondition = m
  ; dependencyReceipt = "exact synthetic finite row" }

delta : Action → List State → List State
delta act [] = []
delta act (u ∷ us) = append (rows u act) (delta act us)

rowOrigin : (act : Action) (xs : List State) {v : State} →
  In v (delta act xs) →
  Σ State (λ u → In u xs × In v (rows u act))
rowOrigin act [] ()
rowOrigin act (u ∷ us) m with splitAppend (rows u act) (delta act us) m
... | inj₁ atHead = u , (here , atHead)
... | inj₂ atTail with rowOrigin act us atTail
... | w , (inTail , inRow) = w , (there inTail , inRow)

rowLift : (act : Action) {xs : List State} {u v : State} →
  In u xs → In v (rows u act) → In v (delta act xs)
rowLift act {xs = u ∷ us} here m = intoLeft (delta act us) m
rowLift act {xs = w ∷ us} (there atTail) m =
  intoRight (rows w act) (rowLift act atTail m)

query : State → ⊤
query _ = tt

out : List State → Bool
out [] = false
out (_ ∷ _) = true

contains : ⊤ → Bool → Set
contains _ value = value ≡ true

outputSound : (xs : List State) (value : ⊤) →
  contains value (out xs) →
  Σ State (λ v → In v xs × (query v ≡ value))
outputSound [] tt ()
outputSound (v ∷ vs) tt _ = v , (here , refl)

outputComplete : (xs : List State) (value : ⊤) →
  Σ State (λ v → In v xs × (query v ≡ value)) →
  contains value (out xs)
outputComplete [] tt (v , (() , eq))
outputComplete (v ∷ vs) tt witness = refl

module R = Replay.Subsets system query In singleton delta out contains

exact : R.ExactSubsetSemantics
exact = record
  { singletonExact = λ w v → Future.logicalIff singletonIn
      (λ { refl → here })
  ; stepExact = λ act xs v → Future.logicalIff
      (λ m → stepSound act xs v m)
      (λ { (u , (atStart , (receipt , eq))) →
        rowLift act atStart
          (subst (λ z → In z (rows u act)) eq (T.postcondition receipt)) })
  ; outputExact = λ xs value →
      Future.logicalIff (outputSound xs value) (outputComplete xs value)
  }
  where
    stepSound : (act : Action) (xs : List State) (v : State) →
      In v (delta act xs) →
      Σ State (λ u → In u xs ×
        Σ (T.AdmissibleAction system u act) (λ receipt → T.after receipt ≡ v))
    stepSound act xs v m with rowOrigin act xs m
    ... | u , (atStart , atRow) =
      u , (atStart , (move u act v atRow , refl))

-- Finite positive certificate: roots and branches, plus diagonal pairs.
data Related : List State → List State → Set where
  diagonal : (xs : List State) → Related xs xs
  roots : Related (singleton x) (singleton y)
  branches : Related (p ∷ q ∷ []) (singleton r)

equalOut : ∀ {l r} → Related l r → out l ≡ out r
equalOut (diagonal xs) = refl
equalOut roots = refl
equalOut branches = refl

closed : ∀ {l r} (act : Action) → Related l r →
  Related (delta act l) (delta act r)
closed act (diagonal xs) = diagonal (delta act xs)
closed a roots = branches
closed b roots = diagonal []
closed c roots = diagonal []
closed a branches = diagonal []
closed b branches = diagonal (singleton t)
closed c branches = diagonal (singleton t)

certificate : R.ClosedPairRelation Related
certificate = record { equalOutput = equalOut ; closedStep = closed }

sameFuture : Future.FutureObservationEquivalent system query x y
sameFuture = R.replaySound exact certificate roots

-- Yet every observation-code successor-matching contract must separate
-- x and y. Match x-a-p against y-a-r; then r-c-t has no matching p-c move.
notSuccessorMatching : ∀ {Code : Set} (code : State → Code) →
  Matching.Matching.StepMatching system query code →
  code x ≡ code y → ⊥
notSuccessorMatching code matching same
  with matching same (move x a p here)
... | other , nextSame
  with matching (sym (trans nextSame (cong code (singletonIn (T.postcondition other)))))
    (move r c t here)
... | impossible , _ with T.postcondition impossible
... | ()

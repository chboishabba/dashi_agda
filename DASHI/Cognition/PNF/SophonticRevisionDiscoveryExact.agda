module DASHI.Cognition.PNF.SophonticRevisionDiscoveryExact where

-- Constructive finite search on the existing nine observer cells.
-- Costs are declared counterfactual losses (including revision costs).
-- No semantic permission is inferred from an optimum or face label.
open import DASHI.Core.Prelude
open import Data.List.Base using (_++_)
import DASHI.Cognition.PNF.SophonticSelectiveAuthorityExact as Authority
import DASHI.Reasoning.TrialecticObserverMatrix369Exact as Matrix
import DASHI.Reasoning.TrialecticBoundaryFaceNonfactorabilityExact as Face

open Matrix using (ObserverCell; cellAA; cellAB; cellAC; cellBA; cellBB;
  cellBC; cellCA; cellCB; cellCC)

-- A computed minimum, not an assumed selection witness.
record Minimum {A : Set} (loss : A → Nat) : Set where
  constructor minimum
  field
    chosen : A
    optimal : (a : A) → loss chosen ≤ loss a
open Minimum public

solveBool : (loss : Bool → Nat) → Minimum loss
solveBool loss with ≤-total (loss false) (loss true)
... | inj₁ p = minimum false (λ { false → ≤-refl ; true → p })
... | inj₂ p = minimum true (λ { false → p ; true → ≤-refl })

-- Exact nested elimination for any product objective, including coupling.
module ProductSearch {A B : Set}
  (solveA : (f : A → Nat) → Minimum f)
  (solveB : (f : B → Nat) → Minimum f)
  (loss : A × B → Nat) where

  bestB : (a : A) → Minimum (λ b → loss (a , b))
  bestB a = solveB (λ b → loss (a , b))

  envelope : A → Nat
  envelope a = loss (a , chosen (bestB a))

  bestA : Minimum envelope
  bestA = solveA envelope

  result : Minimum loss
  result = minimum (chosen bestA , chosen (bestB (chosen bestA)))
    (λ { (a , b) → ≤-trans (optimal bestA a) (optimal (bestB a) b) })

solveProduct : ∀ {A B : Set} →
  ((f : A → Nat) → Minimum f) →
  ((f : B → Nat) → Minimum f) →
  (loss : A × B → Nat) → Minimum loss
solveProduct a b loss = ProductSearch.result a b loss

Bits3 : Set
Bits3 = Bool × (Bool × Bool)

solve3 : (loss : Bits3 → Nat) → Minimum loss
solve3 = solveProduct solveBool (solveProduct solveBool solveBool)

-- Three positional orbits of simultaneous cyclic relabeling of participants:
-- self positions, forward directed models, reverse directed models.
-- This partitions positions; it does not assume C3 invariance of their costs.
Bits9 : Set
Bits9 = Bits3 × (Bits3 × Bits3)

solve9 : (loss : Bits9 → Nat) → Minimum loss
solve9 = solveProduct solve3 (solveProduct solve3 solve3)

fromGate : Authority.Gate → Bits9
fromGate g =
  (g cellAA , (g cellBB , g cellCC)) ,
  ((g cellAB , (g cellBC , g cellCA)) ,
   (g cellBA , (g cellCB , g cellAC)))

toGate : Bits9 → Authority.Gate
toGate ((a , (b , c)) , ((d , (e , f)) , (g , (h , i)))) cellAA = a
toGate ((a , (b , c)) , ((d , (e , f)) , (g , (h , i)))) cellBB = b
toGate ((a , (b , c)) , ((d , (e , f)) , (g , (h , i)))) cellCC = c
toGate ((a , (b , c)) , ((d , (e , f)) , (g , (h , i)))) cellAB = d
toGate ((a , (b , c)) , ((d , (e , f)) , (g , (h , i)))) cellBC = e
toGate ((a , (b , c)) , ((d , (e , f)) , (g , (h , i)))) cellCA = f
toGate ((a , (b , c)) , ((d , (e , f)) , (g , (h , i)))) cellBA = g
toGate ((a , (b , c)) , ((d , (e , f)) , (g , (h , i)))) cellCB = h
toGate ((a , (b , c)) , ((d , (e , f)) , (g , (h , i)))) cellAC = i

chartRoundTrip : (p : Bits9) → fromGate (toGate p) ≡ p
chartRoundTrip ((a , (b , c)) , ((d , (e , f)) , (g , (h , i)))) = refl

gateRoundTrip : (g : Authority.Gate) (i : ObserverCell) →
  toGate (fromGate g) i ≡ g i
gateRoundTrip g cellAA = refl
gateRoundTrip g cellAB = refl
gateRoundTrip g cellAC = refl
gateRoundTrip g cellBA = refl
gateRoundTrip g cellBB = refl
gateRoundTrip g cellBC = refl
gateRoundTrip g cellCA = refl
gateRoundTrip g cellCB = refl
gateRoundTrip g cellCC = refl

separable : (Bits3 → Nat) → (Bits3 → Nat) → (Bits3 → Nat) → Bits9 → Nat
separable l m n (a , (b , c)) = l a + (m b + n c)

-- 24 distinct local table entries suffice instead of 512 global entries
-- when the source certifies this additive objective decomposition.
solveSeparable : (l m n : Bits3 → Nat) → Minimum (separable l m n)
solveSeparable l m n = minimum (chosen a , (chosen b , chosen c))
  (λ { (x , (y , z)) →
    +-mono-≤ (optimal a x) (+-mono-≤ (optimal b y) (optimal c z)) })
  where
    a = solve3 l
    b = solve3 m
    c = solve3 n

-- When a nonnegative coupling term remains, the separable minimum is a
-- certified lower bound. If it attains zero coupling, it is globally optimal.
-- Otherwise use solve9 on the complete objective, not a local heuristic.
coupled : (l m n : Bits3 → Nat) → (Bits9 → Nat) → Bits9 → Nat
coupled l m n r p = separable l m n p + r p

zeroCouplingOptimal : (l m n : Bits3 → Nat) (r : Bits9 → Nat) →
  r (chosen (solveSeparable l m n)) ≡ zero →
  (p : Bits9) →
  coupled l m n r (chosen (solveSeparable l m n)) ≤ coupled l m n r p
zeroCouplingOptimal l m n r eq p
  rewrite eq | +-identityʳ (separable l m n (chosen (solveSeparable l m n))) =
  ≤-trans (optimal (solveSeparable l m n) p)
    (m≤m+n (separable l m n p) (r p))

-- Independently admitted per-position permission mask. Locked positions
-- remain unchanged even if the proposed optimum asks to edit them.
licensedGate : Authority.Gate → Authority.Gate → Bits9 → Authority.Gate
licensedGate old permit p i with permit i
... | true = toGate p i
... | false = old i

lockedUnchanged : (old permit : Authority.Gate) (p : Bits9)
  (i : ObserverCell) → permit i ≡ false →
  licensedGate old permit p i ≡ old i
lockedUnchanged old permit p i eq rewrite eq = refl

licensedChart : Authority.Gate → Authority.Gate → Bits9 → Bits9
licensedChart old permit p = fromGate (licensedGate old permit p)

-- Evaluate the actually allowed result, never the unattainable raw proposal.
discover : (s : Authority.AuthorityState) → Authority.Gate →
  (Bits9 → Nat) → Bits9
discover s permit loss =
  chosen (solve9 (λ p → loss (licensedChart (Authority.gate s) permit p)))

discoveryOptimal : (s : Authority.AuthorityState) (permit : Authority.Gate)
  (loss : Bits9 → Nat) (p : Bits9) →
  loss (licensedChart (Authority.gate s) permit (discover s permit loss)) ≤
  loss (licensedChart (Authority.gate s) permit p)
discoveryOptimal s permit loss p =
  optimal (solve9 (λ q → loss (licensedChart (Authority.gate s) permit q))) p

changedEntry : (i : ObserverCell) → Bool → Bool → List (ObserverCell × Bool)
changedEntry i false false = []
changedEntry i true true = []
changedEntry i old new = (i , old) ∷ []

auditEdits : Authority.Gate → Authority.Gate → List (ObserverCell × Bool)
auditEdits old new =
  changedEntry cellAA (old cellAA) (new cellAA) ++
  changedEntry cellBB (old cellBB) (new cellBB) ++
  changedEntry cellCC (old cellCC) (new cellCC) ++
  changedEntry cellAB (old cellAB) (new cellAB) ++
  changedEntry cellBC (old cellBC) (new cellBC) ++
  changedEntry cellCA (old cellCA) (new cellCA) ++
  changedEntry cellBA (old cellBA) (new cellBA) ++
  changedEntry cellCB (old cellCB) (new cellCB) ++
  changedEntry cellAC (old cellAC) (new cellAC)

install : Authority.AuthorityState → Authority.Gate → Bits9 →
  Authority.AuthorityState
install s permit p = Authority.authorityState
  (Authority.memory s) new (Authority.trialectic s)
  (auditEdits (Authority.gate s) new ++ Authority.priorGateEdits s)
  where
    new = licensedGate (Authority.gate s) permit p

installRetainsSource : (s : Authority.AuthorityState) (permit : Authority.Gate)
  (p : Bits9) →
  (Authority.memory (install s permit p) ≡ Authority.memory s) ×
  (Authority.trialectic (install s permit p) ≡ Authority.trialectic s)
installRetainsSource s permit p = refl , refl

installLocks : (s : Authority.AuthorityState) (permit : Authority.Gate)
  (p : Bits9) (i : ObserverCell) → permit i ≡ false →
  Authority.readAt (install s permit p) i ≡ Authority.readAt s i
installLocks s permit p i eq
  rewrite lockedUnchanged (Authority.gate s) permit p i eq = refl

-- A face-dependent loss requires a separately supplied face appraisal.
-- Same gate matrix does not manufacture that input.
faceConditionedDiscovery : (s : Authority.AuthorityState) → Authority.Gate →
  (Face.TriadicFaceRelation → Bits9 → Nat) → Authority.AuthorityState
faceConditionedDiscovery s permit loss =
  install s permit (discover s permit (loss (Face.face (Authority.trialectic s))))

-- Concrete counterexample to one-coordinate greedy search. The independent
-- face-conditioned term is synthetic, not a universal face-to-cost law.
countOn : Bits3 → Nat
countOn (a , (b , c)) = Authority.emit 1 a + (Authority.emit 1 b + Authority.emit 1 c)

collectiveLoss : Bits3 → Nat
collectiveLoss (true , (true , true)) = 6
collectiveLoss p = 10 + 2 * countOn p

allOff allOn : Bits3
allOff = false , (false , false)
allOn = true , (true , true)

singleEditWorsensA : collectiveLoss (true , (false , false)) ≡ 12
singleEditWorsensA = refl
singleEditWorsensB : collectiveLoss (false , (true , false)) ≡ 12
singleEditWorsensB = refl
singleEditWorsensC : collectiveLoss (false , (false , true)) ≡ 12
singleEditWorsensC = refl
initialLoss : collectiveLoss allOff ≡ 10
initialLoss = refl
collectiveImproves : collectiveLoss allOn ≡ 6
collectiveImproves = refl
searchFindsCollective : chosen (solve3 collectiveLoss) ≡ allOn
searchFindsCollective = refl

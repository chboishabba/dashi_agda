module DASHI.Cognition.PNF.SophonticRevisionDiscoveryExact where

-- Constructive finite search on the existing nine observer cells.
-- Costs are declared counterfactual losses (including revision costs).
-- No semantic permission is inferred from an optimum or face label.
open import DASHI.Core.Prelude
open import Data.List.Base using (_++_)
open import Data.Nat using (_≟_; _≤?_)
open import Relation.Nullary using (yes; no)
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

-- Screen expensive residual queries with the base lower bound and a
-- feasible incumbent. A skipped candidate can at best tie the incumbent.
-- The clipped objective is only a search device, not an observed loss.
module ScreenedSearch
  (base loss : Bits9 → Nat)
  (lower : (p : Bits9) → base p ≤ loss p)
  (seed : Bits9) where

  upper : Nat
  upper = loss seed

  clipped : Bits9 → Nat
  clipped p with upper ≤? base p
  ... | yes _ = upper
  ... | no _ = loss p

  clippedLower : (p : Bits9) → clipped p ≤ loss p
  clippedLower p with upper ≤? base p
  ... | yes le = ≤-trans le (lower p)
  ... | no _ = ≤-refl

  unclipped : (p : Bits9) → (upper ≤ clipped p → ⊥) →
    clipped p ≡ loss p
  unclipped p notAbove with upper ≤? base p
  ... | yes _ = ⊥-elim (notAbove ≤-refl)
  ... | no _ = refl

  best : Minimum clipped
  best = solve9 clipped

  result : Minimum loss
  result with upper ≤? clipped (chosen best)
  ... | yes le = minimum seed
    (λ p → ≤-trans le (≤-trans (optimal best p) (clippedLower p)))
  ... | no notAbove = minimum (chosen best)
    (λ p → subst (λ n → n ≤ loss p) (unclipped (chosen best) notAbove)
      (≤-trans (optimal best p) (clippedLower p)))

-- Actual adaptive dispatcher: zero residual proves the shortcut; otherwise
-- the lower bound screens residual acquisitions during complete base search.
solveCoupled : (l m n : Bits3 → Nat) → (r : Bits9 → Nat) →
  Minimum (coupled l m n r)
solveCoupled l m n r with r (chosen (solveSeparable l m n)) ≟ zero
... | yes eq = minimum (chosen (solveSeparable l m n))
    (zeroCouplingOptimal l m n r eq)
... | no _ = ScreenedSearch.result (separable l m n) (coupled l m n r)
    (λ p → m≤m+n (separable l m n p) (r p))
    (chosen (solveSeparable l m n))

-- Independently admitted per-position permission mask. Locked positions
-- remain unchanged even if the proposed optimum asks to edit them.
pickAllowed : Bool → Bool → Bool → Bool
pickAllowed old true new = new
pickAllowed old false new = old

licensedGate : Authority.Gate → Authority.Gate → Bits9 → Authority.Gate
licensedGate old permit p i = pickAllowed (old i) (permit i) (toGate p i)

lockedUnchanged : (old permit : Authority.Gate) (p : Bits9)
  (i : ObserverCell) → permit i ≡ false →
  licensedGate old permit p i ≡ old i
lockedUnchanged old permit p i eq rewrite eq = refl

licensedChart : Authority.Gate → Authority.Gate → Bits9 → Bits9
licensedChart old permit p = fromGate (licensedGate old permit p)

mask3 : Bits3 → Bits3 → Bits3 → Bits3
mask3 (a , (b , c)) (d , (e , f)) (g , (h , i)) =
  pickAllowed a d g , (pickAllowed b e h , pickAllowed c f i)

mask9 : Bits9 → Bits9 → Bits9 → Bits9
mask9 (a , (b , c)) (d , (e , f)) (g , (h , i)) =
  mask3 a d g , (mask3 b e h , mask3 c f i)

maskChartExact : (old permit : Authority.Gate) (p : Bits9) →
  licensedChart old permit p ≡ mask9 (fromGate old) (fromGate permit) p
maskChartExact old permit ((a , (b , c)) , ((d , (e , f)) , (g , (h , i)))) = refl

module LicensedStructured
  (old permit : Bits9)
  (l m n : Bits3 → Nat) (r : Bits9 → Nat) where

  leftLoss : Bits3 → Nat
  leftLoss x = l (mask3 (proj₁ old) (proj₁ permit) x)

  middleLoss : Bits3 → Nat
  middleLoss x = m (mask3 (proj₁ (proj₂ old)) (proj₁ (proj₂ permit)) x)

  rightLoss : Bits3 → Nat
  rightLoss x = n (mask3 (proj₂ (proj₂ old)) (proj₂ (proj₂ permit)) x)

  residual : Bits9 → Nat
  residual p = r (mask9 old permit p)

  lossExact : (p : Bits9) →
    coupled leftLoss middleLoss rightLoss residual p ≡
    coupled l m n r (mask9 old permit p)
  lossExact p = exact old permit p
    where
      exact : (o a q : Bits9) →
        coupled
          (λ x → l (mask3 (proj₁ o) (proj₁ a) x))
          (λ x → m (mask3 (proj₁ (proj₂ o)) (proj₁ (proj₂ a)) x))
          (λ x → n (mask3 (proj₂ (proj₂ o)) (proj₂ (proj₂ a)) x))
          (λ x → r (mask9 o a x)) q ≡ coupled l m n r (mask9 o a q)
      exact (a , (b , c)) (d , (e , f)) (g , (h , i)) = refl

  best : Minimum (λ p → coupled l m n r (mask9 old permit p))
  best = minimum (chosen rawBest) proof
    where
      rawBest = solveCoupled leftLoss middleLoss rightLoss residual
      proof : (p : Bits9) →
        coupled l m n r (mask9 old permit (chosen rawBest)) ≤
        coupled l m n r (mask9 old permit p)
      proof p rewrite sym (lossExact (chosen rawBest)) | sym (lossExact p) =
        optimal rawBest p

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
-- Even the full set of one- and two-coordinate moves cannot pay this
-- independent collective loss. The native signed extension measures
-- all eight three-axis corners; these exact Boolean controls do not
-- claim that continuous neural parameters have this loss.
pairEditWorsensAB : collectiveLoss (true , (true , false)) ≡ 14
pairEditWorsensAB = refl
pairEditWorsensAC : collectiveLoss (true , (false , true)) ≡ 14
pairEditWorsensAC = refl
pairEditWorsensBC : collectiveLoss (false , (true , true)) ≡ 14
pairEditWorsensBC = refl

initialLoss : collectiveLoss allOff ≡ 10
initialLoss = refl
collectiveImproves : collectiveLoss allOn ≡ 6
collectiveImproves = refl
searchFindsCollective : chosen (solve3 collectiveLoss) ≡ allOn
searchFindsCollective = refl

-- Install the optimized licensed proposal on the original versioned carrier.
-- The caller supplies a source-certified decomposition, and an independent
-- face if that face is used to generate any of these loss functions.
structuredDiscovery : (s : Authority.AuthorityState) (permit : Authority.Gate) →
  (Bits3 → Nat) → (Bits3 → Nat) → (Bits3 → Nat) → (Bits9 → Nat) →
  Authority.AuthorityState
structuredDiscovery s permit l m n r =
  install s permit (chosen (LicensedStructured.best
    (fromGate (Authority.gate s)) (fromGate permit) l m n r))

structuredProposalOptimal : (s : Authority.AuthorityState) (permit : Authority.Gate)
  (l m n : Bits3 → Nat) (r : Bits9 → Nat) (p : Bits9) →
  coupled l m n r (fromGate (Authority.gate (structuredDiscovery s permit l m n r))) ≤
  coupled l m n r (licensedChart (Authority.gate s) permit p)
structuredProposalOptimal s permit l m n r p
  rewrite maskChartExact (Authority.gate s) permit
    (chosen (LicensedStructured.best (fromGate (Authority.gate s))
      (fromGate permit) l m n r))
  | maskChartExact (Authority.gate s) permit p =
  optimal (LicensedStructured.best (fromGate (Authority.gate s))
    (fromGate permit) l m n r) p


-- The existing approval-objective rechart distinguishes objective choice
-- from the underlying conduct. A matched experimental sham changes only
-- the objective labels, not the scheduled phase ends.
module MatchedObjectivePhases where
  import DASHI.Core.GenderedApprovalObjectiveRechartExact as Rechart

  Phase : Set
  Phase = Nat × Rechart.Objective

  phaseEnds : List Phase → List Nat
  phaseEnds [] = []
  phaseEnds ((end , objective) ∷ rest) = end ∷ phaseEnds rest

  sham : Rechart.Objective → List Phase → List Phase
  sham objective [] = []
  sham objective ((end , _) ∷ rest) =
    (end , objective) ∷ sham objective rest

  shamPreservesBoundaries :
    (objective : Rechart.Objective) (phases : List Phase) →
    phaseEnds (sham objective phases) ≡ phaseEnds phases
  shamPreservesBoundaries objective [] = refl
  shamPreservesBoundaries objective ((end , old) ∷ rest)
    rewrite shamPreservesBoundaries objective rest = refl

  -- Returning to an objective does not identify the intervening history
  -- with the unchanged-objective control.
  treatment : List Phase
  treatment =
    (1 , Rechart.approvalIndexedObjective) ∷
    (2 , Rechart.declaredCriterionObjective) ∷
    (3 , Rechart.approvalIndexedObjective) ∷ []

  control : List Phase
  control = sham Rechart.approvalIndexedObjective treatment

  equalBoundaries : phaseEnds control ≡ phaseEnds treatment
  equalBoundaries = shamPreservesBoundaries Rechart.approvalIndexedObjective treatment

  distinctHistories : treatment ≡ control → ⊥
  distinctHistories ()


-- The native meta-selection owner measures alternative update-generating
-- objectives using one common assessment word. Reuse the existing exact
-- finite minimum; this scalar replay guard is only a finite Nat model of
-- its transaction, not a theorem about neural losses or FP equality.
module CommonAssessmentReplay where
  commitLoss : Nat → Nat → Nat → Nat
  commitLoss old measured replay with suc measured ≤? old | measured ≟ replay
  ... | yes _ | yes _ = measured
  ... | yes _ | no _ = old
  ... | no _ | _ = old

  committedNonincrease : (old measured replay : Nat) →
    commitLoss old measured replay ≤ old
  committedNonincrease old measured replay
    with suc measured ≤? old | measured ≟ replay
  ... | yes le | yes _ = ≤-trans (≤-step ≤-refl) le
  ... | yes _ | no _ = ≤-refl
  ... | no _ | _ = ≤-refl

  commonOuterLoss : Bool → Nat
  commonOuterLoss false = 11
  commonOuterLoss true = 7

  commonOuterPrefersB : chosen (solveBool commonOuterLoss) ≡ true
  commonOuterPrefersB = refl

  exactReplayCommits : commitLoss 10 7 7 ≡ 7
  exactReplayCommits = refl

  changedReplayRetains : commitLoss 10 7 8 ≡ 10
  changedReplayRetains = refl

  tieRetains : commitLoss 10 10 10 ≡ 10
  tieRetains = refl


-- The registered source reliability policy retains its prior criterion in
-- the interval between release and activation. This finite Nat instance
-- models the decision boundary, not FP Brier computation or authority.
module RegisteredAssessmentRechart where
  rechart : Nat → Nat → Nat → Bool → Bool
  rechart lower upper error prior with upper ≤? error | error ≤? lower
  ... | yes _ | _ = true
  ... | no _ | yes _ = false
  ... | no _ | no _ = prior

  retainBetween : (lower upper error : Nat) (prior : Bool) →
    ¬ (upper ≤ error) → ¬ (error ≤ lower) →
    rechart lower upper error prior ≡ prior
  retainBetween lower upper error prior below above
    with upper ≤? error | error ≤? lower
  ... | yes p | _ = ⊥-elim (below p)
  ... | no _ | yes p = ⊥-elim (above p)
  ... | no _ | no _ = refl

  sham : Nat → Bool
  sham _ = false

  activate : rechart 1 3 4 false ≡ true
  activate = refl

  retainAfterActivation : rechart 1 3 2 true ≡ true
  retainAfterActivation = refl

  retainBeforeActivation : rechart 1 3 2 false ≡ false
  retainBeforeActivation = refl

  release : rechart 1 3 0 true ≡ false
  release = refl

  shamDoesNotActivate : sham 4 ≡ false
  shamDoesNotActivate = refl

module DASHI.Mathematics.Complexity.PNPTerminalConsumerLeavesExact where

------------------------------------------------------------------------
-- Three terminal leaves, NOT three theorem inhabitants.
-- DASHI extension: original Cook finite-witness carrier + canonical
-- ConsumerDescentMinimalObserverExact and ObserverFactorizedRefinementExact.
-- JMD's existing geometry/observer owners retain their own provenance;
-- research direction Johl Brown; agent-assisted endpoint implementation.
-- Cook (1971), doi:10.1145/800157.805047; Karp (1972),
-- doi:10.1007/978-1-4684-2001-2_9; Levin (1973), Math-Net.Ru:ppi914.
-- CHMY, STACS 2021, Theorem 1, doi:10.4230/LIPIcs.STACS.2021.23:
-- external magnification implication ONLY, not a hitting theorem.
-- See Docs/SourceAttributionPolicy.md and terminal three-leaf roadmap.
------------------------------------------------------------------------

open import DASHI.Core.Prelude
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Relation.Nullary using (Dec; yes; no)
import Data.Nat.Properties as NP
import Data.Bool.Properties as BP
import Data.List.Base as L
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverFactorizedRefinementExact as F
import DASHI.Core.GovernedIndexedResidualCubeExact as Cube
import Data.List.Relation.Binary.Permutation.Propositional as Perm
import DASHI.Mathematics.Complexity.CookLevinCircuitGCTBoundary as Cook
import DASHI.Mathematics.Complexity.Karp21CookFiniteOccurrenceWitnessExact as K
import DASHI.Mathematics.Complexity.Karp21CookExecutableFiniteVerifierBidiExact as Verifier
import DASHI.Mathematics.Complexity.PNotEqualsNPCookFormulaBinaryCodecExact as Binary
import DASHI.Mathematics.Complexity.PolynomialClockArithmeticExact as Clock
import DASHI.Mathematics.Complexity.PNotEqualsNPDirectSATLowerBoundExact as Direct
import DASHI.Mathematics.Complexity.PolynomialReductionExact as PR
import DASHI.Mathematics.Complexity.PNotEqualsNPClayCoreExact as Clay

import DASHI.Mathematics.Complexity.PNotEqualsNPDiagonalizationSourceAtlasExact as Atlas

chmy2021 : Atlas.ComplexitySource
chmy2021 = Atlas.complexitySource
  "Mahdi Cheraghchi; Shuichi Hirahara; Dimitrios Myrisiotis; Yuichi Yoshida"
  "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP"
  2021
  "STACS 2021, Theorem 1; ECCC TR20-103 rev.1 Appendix A, Theorem 47"
  "doi:10.4230/LIPIcs.STACS.2021.23"
  Atlas.metaComplexityContext Atlas.verifiedDOI
  "External conditional magnification only. AND/OR/NOT basis and one-way input/two-way work tape. No HAt inhabitant, threshold transfer or native machine-cost closure supplied."

-- Source inventory only. These preprints do not inhabit HAt.
-- Keep the original CHMY work-tape model and arbitrarily small exponent
-- quantifiers. No globally exact high-to-low materializer is assumed.
liThreshold2026 : Atlas.ComplexitySource
liThreshold2026 = Atlas.complexitySource
  "Hongmin Li"
  "One-Tape Threshold Transfer and Restricted Branching-Program Lower Bounds for Exponential-Threshold MCSP"
  2026
  "rStation preprint v4, 2026-11-25, Theorem 3.1 and Corollary 3.3"
  "https://rstation.ai/problems/p_vs_np/papers/2"
  Atlas.metaComplexityContext Atlas.stableReportIdentifier
  "AI-assisted external source, not kernel-certified here. Globally exact materializers to low-threshold MCSP require the high-threshold time exponent. Restricted branching-program results are not arbitrary-machine low-threshold lower bounds."

liQuotient2026 : Atlas.ComplexitySource
liQuotient2026 = Atlas.complexitySource
  "Hongmin Li"
  "Truth-Table Quotients Do Not Close One-Tape MCSP Magnification: Small Fibers, Exact Cosets, and a Defect-Inflation Dichotomy"
  2026
  "rStation preprint v1, 2026-10-25"
  "https://rstation.ai/problems/p_vs_np/papers/1"
  Atlas.metaComplexityContext Atlas.stableReportIdentifier
  "Source context: counting and coset-fiber barriers for threshold reductions. Does not rule out all predicate-specific decisions."

zhouSpectral2026 : Atlas.ComplexitySource
zhouSpectral2026 = Atlas.complexitySource
  "Huanyi Zhou"
  "Asymptotic Spectral Geometry and the Complexity of Tensors"
  2026
  "arXiv:2611.38525v1, Lemma 2.28, Theorems 1.8 and 7.21"
  "https://doi.org/10.48550/arXiv.2611.38525"
  Atlas.modernCircuitLowerBoundContext Atlas.stableReportIdentifier
  "External graph subrank/rank and logarithmic Boolean circuit bound. No calibrated all-machine MCSP failure or fixed-power circuit lower bound imported."

Source : Set
Source = Cook.BooleanFormula

Word : Set
Word = List Bool

grade : Source → Nat
grade = Binary.formulaBitCodeLength

-- The existing compact witness is a finite bitword, not an arbitrary
-- Nat -> Bool assignment supplied for free.
Valid : Source → Word → Set
Valid f w =
  (L.length w ≡ L.length (K.formulaVariables f)) ×
  ((K.allCookObservationsConsistent
      (K.pairObservations (K.formulaVariables f) w) ≡ true) ×
   (Cook.evaluate f
      (K.recoverAssignment
        (K.pairObservations (K.formulaVariables f) w)) ≡ true))

-- Use the already-established executable verifier, not a second
-- implementation of the compact-witness predicate.
check : (f : Source) (w : Word) → Dec (Valid f w)
check f w with Verifier.verifyCompactCookBits f w in eq
... | true = yes (Verifier.verifyCompactCookBitsSound f w eq)
... | false = no (λ p → falseNeTrue
  (trans (sym eq) (Verifier.verifyCompactCookBitsComplete f w p)))
  where
  falseNeTrue : false ≡ true → ⊥
  falseNeTrue ()

verify : Source → Maybe Word → Bool
verify f nothing = false
verify f (just w) = Verifier.verifyCompactCookBits f w

verifySound : (f : Source) (o : Maybe Word) →
  verify f o ≡ true → Cook.Satisfiable f
verifySound f nothing ()
verifySound f (just w) h =
  Verifier.cookExecutableCertificateToSAT f (w , h)

-- The run parameter MUST be instantiated by the ordinary fixed-code
-- bounded interpreter, not arbitrary mathematical functions. This
-- module does not identify the existing decision-only machine output
-- ABI with a witness transducer or infer a physical clock from fuel.
module Recovery (Code : Set)
  (run : Code → Nat → Source → Maybe Word) where

  observed : Code → Nat → Nat → Source → Bool
  observed e c k f = verify f (run e (Clock.formulaPolynomialBudget c k f) f)

  sound : ∀ e c k f → observed e c k f ≡ true → Cook.Satisfiable f
  sound e c k f = verifySound f (run e (Clock.formulaPolynomialBudget c k f) f)

  Complete : Code → Nat → Nat → Set
  Complete e c k = ∀ f → Cook.Satisfiable f → observed e c k f ≡ true

  C : Set
  C = Σ Code (λ e → Σ Nat (λ c → Σ Nat (λ k → Complete e c k)))

  Miss : Code → Nat → Nat → Nat → Set
  Miss e c k L = Σ Source (λ f →
    (L ≤ grade f) × (Cook.Satisfiable f × (observed e c k f ≡ false)))

  S : Set
  S = ∀ e c k L → Miss e c k L

  S-blocks-C : S → C → ⊥
  S-blocks-C separate (e , c , k , complete)
    with separate e c k zero
  ... | f , large , sat , miss =
    contradiction (trans (sym miss) (complete f sat))
    where
    contradiction : false ≡ true → ⊥
    contradiction ()

  -- The same source-defined consumer bit can be factored through a
  -- retained view. Neither sufficiency nor factorization pays for
  -- acquiring this view; polynomialDecision is a separate receipt.
  TruthExact : (Source → Bool) → Set
  TruthExact truth = ∀ f → PR.Iff (Cook.Satisfiable f) (truth f ≡ true)

  exactBit : (truth : Source → Bool) → TruthExact truth →
    ∀ e c k → Complete e c k → ∀ f → truth f ≡ observed e c k f
  exactBit truth law e c k complete f
    with truth f in et | observed e c k f in eo
  ... | true | true = refl
  ... | false | false = refl
  ... | true | false = ⊥-elim (contradiction
    (trans (sym eo) (complete f (PR.backward (law f) et))))
    where
    contradiction : false ≡ true → ⊥
    contradiction ()
  ... | false | true = ⊥-elim (contradiction
    (trans (sym et) (PR.forward (law f) (sound e c k f eo))))
    where
    contradiction : false ≡ true → ⊥
    contradiction ()

  paidObserverFactorsTruth : ∀ {View : Set} (observe : Source → View)
    (truth : Source → Bool) → TruthExact truth →
    ∀ e c k → Complete e c k →
    D.FactorsThrough observe (observed e c k) →
    D.FactorsThrough observe truth
  paidObserverFactorsTruth observe truth law e c k complete factors =
    F.factorizedRefinement (F.factor factors)
      (λ f → trans (exactBit truth law e c k complete f)
        (F.factorizes factors f))

  paidObserverSufficient : ∀ {View : Set} (observe : Source → View)
    (truth : Source → Bool) → TruthExact truth →
    ∀ e c k → Complete e c k →
    D.FactorsThrough observe (observed e c k) →
    D.ConsumerSufficient observe truth
  paidObserverSufficient observe truth law e c k complete factors =
    D.fibreConstantIsConsumerSufficient
      (D.factorsThroughImpliesFibreConstant
        (paidObserverFactorsTruth observe truth law e c k complete factors))

  unsatMiss : ∀ e c k → observed e c k Direct.contradictionFormula ≡ false
  unsatMiss e c k with observed e c k Direct.contradictionFormula in eq
  ... | false = refl
  ... | true = ⊥-elim
    (Direct.contradictionFormulaIsUnsatisfiable
      (sound e c k Direct.contradictionFormula eq))

  -- A real inhabited MISS and the known empty anchor have identical
  -- observed success bits, but opposite semantic consumer values.
  -- This uses the actual canonical non-descent owner, not an analogy.
  missCollision : (truth : Source → Bool) → TruthExact truth →
    ∀ e c k L → Miss e c k L →
    D.ConsumerNonDescentWitness (observed e c k) truth
  missCollision truth law e c k L (f , large , sat , miss) =
    D.consumerNonDescentWitness f Direct.contradictionFormula
      (trans miss (sym (unsatMiss e c k)))
      (λ same → Direct.contradictionFormulaIsUnsatisfiable
        (PR.backward (law Direct.contradictionFormula)
          (trans (sym same) (PR.forward (law f) sat))))

  -- For this sound success bit, the empty anchor removes the
  -- arbitrary factor-map orientation ambiguity. Sufficiency is
  -- equivalent to completeness, not a substitute for affordable code.
  sufficientGivesComplete : (truth : Source → Bool) → TruthExact truth →
    ∀ e c k → D.ConsumerSufficient (observed e c k) truth →
    Complete e c k
  sufficientGivesComplete truth law e c k sufficient f sat
    with observed e c k f in eq
  ... | true = refl
  ... | false = ⊥-elim (D.nonDescentWitnessBlocksSufficiency
    (missCollision truth law e c k zero (f , z≤n , sat , eq)) sufficient)

  completeGivesFactors : (truth : Source → Bool) → TruthExact truth →
    ∀ e c k → Complete e c k →
    D.FactorsThrough (observed e c k) truth
  completeGivesFactors truth law e c k complete =
    F.factorizedRefinement (λ b → b) (exactBit truth law e c k complete)

  completeIffSufficient : (truth : Source → Bool) → TruthExact truth →
    ∀ e c k → PR.Iff (Complete e c k)
      (D.ConsumerSufficient (observed e c k) truth)
  completeIffSufficient truth law e c k = PR.iff
    (λ complete → D.fibreConstantIsConsumerSufficient
      (D.factorsThroughImpliesFibreConstant
        (completeGivesFactors truth law e c k complete)))
    (sufficientGivesComplete truth law e c k)

  S-blocks-success-bit-factorization : (truth : Source → Bool) → TruthExact truth →
    S → ∀ e c k → D.FactorsThrough (observed e c k) truth → ⊥
  S-blocks-success-bit-factorization truth law separate e c k factors =
    D.nonDescentWitnessBlocksFactorization
      (missCollision truth law e c k zero (separate e c k zero)) factors

  -- Reuse actual Cook polynomial decision model. The compilation
  -- theorem must pay verification, output and ordinary simulation.
  searchToSATInP : (cost : PR.PolynomialCostModel Source) →
    (∀ e c k → PR.polynomialTimeDecider cost (observed e c k)) →
    C → PR.InP cost Clay.SATLanguage
  searchToSATInP cost compiled (e , c , k , complete) = record
    { decide = observed e c k
    ; sound = sound e c k
    ; complete = complete
    ; polynomialDecision = compiled e c k
    }

  -- The converse is the paid search/decision self-reduction, not
  -- merely extracting the existential in Cook.Satisfiable.
  S-gives-SATNotInP : (cost : PR.PolynomialCostModel Source) →
    (PR.InP cost Clay.SATLanguage → C) → S → Clay.SATNotInP cost
  S-gives-SATNotInP cost paidSearch separate satP =
    S-blocks-C separate (paidSearch satP)

-- H is the concrete failure predicate on a declared one-way separate
-- input machine model. Parameterization exposes the model alignment
-- obligation: no arbitrary runner counts as the CHMY machine model.
-- Lean companion instantiates a finite local transition table, standard
-- AND/OR/NOT and separate B2 circuit carriers, distinct timeout, and
-- real-exponent clock/threshold.
module Hitting (Machine Exponent : Set)
  (Positive : Exponent → Set)
  (AtMost : Exponent → Exponent → Set)
  (Input : Nat → Set)
  (low : Exponent → (n : Nat) → Input n → Set)
  (run : Machine → Nat → (n : Nat) → Input n → Maybe Bool)
  (nearClock : Nat → Nat → Nat) where

  data Failure (mu : Exponent) (m : Machine) (c n : Nat)
      (x : Input n) : Set where
    timeout : run m (nearClock c n) n x ≡ nothing → Failure mu m c n x
    falseNegative : low mu n x →
      run m (nearClock c n) n x ≡ just false → Failure mu m c n x
    falsePositive : (low mu n x → ⊥) →
      run m (nearClock c n) n x ≡ just true → Failure mu m c n x

  -- The actual truth bit has exact low-language semantics.
  -- A collision is a sufficient producer of failure, not necessary:
  -- e.g. an inverted correct bit is sufficient but not oriented.
  collisionGivesFailure : ∀ mu m c n (truth : Input n → Bool) →
    (∀ x → PR.Iff (low mu n x) (truth x ≡ true)) →
    D.ConsumerNonDescentWitness (run m (nearClock c n) n) truth →
    Σ (Input n) (Failure mu m c n)
  collisionGivesFailure mu m c n truth exact w
    with truth (D.left w) in tl | truth (D.right w) in tr
       | run m (nearClock c n) n (D.left w) in rl
  ... | false | false | _ =
    ⊥-elim (D.differentOutcome w (trans tl (sym tr)))
  ... | true | true | _ =
    ⊥-elim (D.differentOutcome w (trans tl (sym tr)))
  ... | false | true | nothing = D.left w , timeout rl
  ... | true | false | nothing = D.left w , timeout rl
  ... | false | true | just false =
    D.right w , falseNegative (PR.backward (exact (D.right w)) tr)
      (trans (sym (D.sameSurface w)) rl)
  ... | true | false | just false =
    D.left w , falseNegative (PR.backward (exact (D.left w)) tl) rl
  ... | false | true | just true =
    D.left w , falsePositive
      (λ lowL → falseNeTrue (trans (sym tl) (PR.forward (exact (D.left w)) lowL))) rl
    where
    falseNeTrue : false ≡ true → ⊥
    falseNeTrue ()
  ... | true | false | just true =
    D.right w , falsePositive
      (λ lowR → falseNeTrue (trans (sym tr) (PR.forward (exact (D.right w)) lowR)))
      (trans (sym (D.sameSurface w)) rl)
    where
    falseNeTrue : false ≡ true → ⊥
    falseNeTrue ()

  HAt : Exponent → Set
  HAt mu = ∀ m c → 0 < c → ∀ L →
    Σ Nat (λ n → (L ≤ n) × Σ (Input n) (Failure mu m c n))

  -- A neighbourhood of small positive thresholds, not all exponents
  -- (large thresholds eventually admit every truth table).
  H : Set
  H = Σ Exponent (λ delta → Positive delta ×
    (∀ mu → Positive mu → AtMost mu delta → HAt mu))

  CorrectTail : Exponent → Machine → Nat → Nat → Set
  CorrectTail mu m c L = ∀ n → L ≤ n → ∀ x →
    Failure mu m c n x → ⊥

  HAt-blocks-tail : ∀ mu → HAt mu → ∀ m c → 0 < c →
    ∀ L → CorrectTail mu m c L → ⊥
  HAt-blocks-tail mu hit m c hc L correct
    with hit m c hc L
  ... | n , large , x , failure = correct n large x failure

  -- Explicit form of the published streaming upper transfer, to be
  -- instantiated at the actual small exponent, basis and machine ABI.
  ArbitrarilySmallUpper : Set
  ArbitrarilySmallUpper = ∀ delta → Positive delta →
    Σ Exponent (λ mu → Positive mu × (AtMost mu delta ×
      Σ Machine (λ m → Σ Nat (λ c → (0 < c) ×
        Σ Nat (CorrectTail mu m c)))))

  H-blocks-upper : H → ArbitrarilySmallUpper → ⊥
  H-blocks-upper (delta , positive , hit) upper
    with upper delta positive
  ... | mu , pos , small , m , c , hc , L , correct =
    HAt-blocks-tail mu (hit mu pos small) m c hc L correct

  -- Intuitionistically H only refutes C via the upper transfer.
  -- Extracting S's concrete witnesses from not-C needs the classical
  -- tail-duality/finite-patch proof supplied by the Lean companion.
  H-blocks-C : ∀ {Candidate : Set} →
    (Candidate → ArbitrarilySmallUpper) → H → Candidate → ⊥
  H-blocks-C upper hit candidate = H-blocks-upper hit (upper candidate)

-- No postulate, no endpoint inhabitant, no assertion that philosophical
-- analogies or a finite counterexample family settle a universal leaf.


------------------------------------------------------------------------
-- §78: consume the original governed cube's arbitrary-list action
-- theorem on the literal Cook evaluator. Source #1559 0c1ec49b.
-- All selected axes set their coordinates to the SAME target value.
-- No function extensionality, no new postulate, no SAT acquisition
-- is inferred from commuting endpoint observations.
------------------------------------------------------------------------
module RepairActions {Axis : Set}
  (selected : Axis → Nat → Bool)
  (target : Cook.Assignment) where

  choose : Bool → Bool → Bool → Bool
  choose true v w = v
  choose false v w = w

  chooseCommute : ∀ a b v w →
    choose b v (choose a v w) ≡ choose a v (choose b v w)
  chooseCommute false false v w = refl
  chooseCommute false true v w = refl
  chooseCommute true false v w = refl
  chooseCommute true true v w = refl

  module At (k : Nat) where
    act : Axis → Bool → Bool
    act i w = choose (selected i k) (target k) w

    commute : ∀ i j w → act j (act i w) ≡ act i (act j w)
    commute i j w = chooseCommute (selected i k) (selected j k) (target k) w

    module Paths = Cube.CommutingActions act commute

    run : List Axis → Bool → Bool
    run = Paths.replay

    runPermutation : ∀ {is js} → is Perm.↭ js →
      (w : Bool) → run is w ≡ run js w
    runPermutation = Paths.permutationEndpoint

  repair : List Axis → Cook.Assignment → Cook.Assignment
  repair is x k = At.run k is (x k)

  -- Avoid replacing a pointwise statement by equality of function
  -- objects. The original formula only consumes coordinate values.
  repairPointwise : ∀ {is js} → is Perm.↭ js → (x : Cook.Assignment) →
    (k : Nat) → repair is x k ≡ repair js x k
  repairPointwise p x k = At.runPermutation k p (x k)

  evaluatePointwise : (f : Source) →
    (x y : Cook.Assignment) → (∀ k → x k ≡ y k) →
    Cook.evaluate f x ≡ Cook.evaluate f y
  evaluatePointwise (Cook.formulaVar k) x y eq = eq k
  evaluatePointwise (Cook.constant b) x y eq = refl
  evaluatePointwise (Cook.negate f) x y eq
    rewrite evaluatePointwise f x y eq = refl
  evaluatePointwise (Cook.conjunction f g) x y eq
    rewrite evaluatePointwise f x y eq | evaluatePointwise g x y eq = refl
  evaluatePointwise (Cook.disjunction f g) x y eq
    rewrite evaluatePointwise f x y eq | evaluatePointwise g x y eq = refl

  originalConsumerEndpoint : ∀ {is js} → is Perm.↭ js →
    (f : Source) → (x : Cook.Assignment) →
    Cook.evaluate f (repair is x) ≡ Cook.evaluate f (repair js x)
  originalConsumerEndpoint {is} {js} p f x =
    evaluatePointwise f (repair is x) (repair js x) (repairPointwise p x)


------------------------------------------------------------------------
-- Functional private extension: original signed literals are Boolean
-- values. All valid private choices are forced; no private fibre mass.
-- Classical definitional extension; DASHI/Johl Brown application to
-- the original greedy port selector. No polynomial SAT claim.
------------------------------------------------------------------------
module FunctionalPort where
  pNot : Bool → Bool
  pNot false = true
  pNot true = false

  pOr : Bool → Bool → Bool
  pOr false y = y
  pOr true y = true

  pAnd : Bool → Bool → Bool
  pAnd false y = false
  pAnd true y = y

  clause : Bool → Bool → Bool → Bool
  clause a b c = pOr a (pOr b c)

  split : Bool → Bool → Bool → Bool → Bool
  split a b c u =
    pAnd (pOr a u)
      (pAnd (pOr (pNot a) (pNot u))
        (pOr b (pOr c (pNot u))))

  lift-exact : ∀ a b c → split a b c (pNot a) ≡ clause a b c
  lift-exact false false false = refl
  lift-exact false false true = refl
  lift-exact false true false = refl
  lift-exact false true true = refl
  lift-exact true false false = refl
  lift-exact true false true = refl
  lift-exact true true false = refl
  lift-exact true true true = refl

  forced : ∀ a b c u → split a b c u ≡ true → u ≡ pNot a
  forced false b c false ()
  forced false b c true h = refl
  forced true b c false h = refl
  forced true b c true ()

  reverse : ∀ a b c u → split a b c u ≡ true → clause a b c ≡ true
  reverse a b c u h =
    subst (λ value → value ≡ true)
      (lift-exact a b c)
      (subst
        (λ privateBit → split a b c privateBit ≡ true)
        (forced a b c u h)
        h)

  -- Pointwise family transport: no function extensionality postulate.
  family-forced : ∀ {I : Set} (a b c u : I → Bool) →
    (∀ i → split (a i) (b i) (c i) (u i) ≡ true) →
    (∀ i → u i ≡ pNot (a i))
  family-forced a b c u h i = forced (a i) (b i) (c i) (u i) (h i)

  pad : Bool → Bool → Bool → Bool
  pad p r s = pAnd (pOr p (pOr r s)) (pAnd r (pNot s))

  pad-lift : ∀ p → pad p true false ≡ true
  pad-lift false = refl
  pad-lift true = refl

  pad-forced : ∀ p r s → pad p r s ≡ true → (r ≡ true) × (s ≡ false)
  pad-forced false false false ()
  pad-forced false false true ()
  pad-forced false true false h = refl , refl
  pad-forced false true true ()
  pad-forced true false false ()
  pad-forced true false true ()
  pad-forced true true false h = refl , refl
  pad-forced true true true ()


------------------------------------------------------------------------
-- Guarded productive repair: actual Cook source substitution for a
-- retained XOR mask. The corresponding CNF literal implementation
-- checks guarded clause implications and F3 contribution separately.
-- This is the concrete syntax/evaluation weld, not uniform acquisition.
------------------------------------------------------------------------
module GuardedXorRepair (mask : Nat → Bool) where
  toggleBit : Bool → Bool → Bool
  toggleBit false b = b
  toggleBit true b = Cook.notBool b

  toggleInvolutive : ∀ a b → toggleBit a (toggleBit a b) ≡ b
  toggleInvolutive false b = refl
  toggleInvolutive true false = refl
  toggleInvolutive true true = refl

  applyMask : Cook.Assignment → Cook.Assignment
  applyMask x k = toggleBit (mask k) (x k)

  maskInvolutivePointwise : ∀ x k → applyMask (applyMask x) k ≡ x k
  maskInvolutivePointwise x k = toggleInvolutive (mask k) (x k)

  pullback : Source → Source
  pullback (Cook.formulaVar k) with mask k
  ... | false = Cook.formulaVar k
  ... | true = Cook.negate (Cook.formulaVar k)
  pullback (Cook.constant b) = Cook.constant b
  pullback (Cook.negate f) = Cook.negate (pullback f)
  pullback (Cook.conjunction f g) = Cook.conjunction (pullback f) (pullback g)
  pullback (Cook.disjunction f g) = Cook.disjunction (pullback f) (pullback g)

  pullbackExact : ∀ f x →
    Cook.evaluate (pullback f) x ≡ Cook.evaluate f (applyMask x)
  pullbackExact (Cook.formulaVar k) x with mask k
  ... | false = refl
  ... | true = refl
  pullbackExact (Cook.constant b) x = refl
  pullbackExact (Cook.negate f) x rewrite pullbackExact f x = refl
  pullbackExact (Cook.conjunction f g) x
    rewrite pullbackExact f x | pullbackExact g x = refl
  pullbackExact (Cook.disjunction f g) x
    rewrite pullbackExact f x | pullbackExact g x = refl

  untouched : ∀ x k → mask k ≡ false → applyMask x k ≡ x k
  untouched x k h rewrite h = refl

  flipped : ∀ x k → mask k ≡ true → applyMask x k ≡ Cook.notBool (x k)
  flipped x k h rewrite h = refl

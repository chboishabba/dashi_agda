module DASHI.Mathematics.Complexity.PNPTerminalCodedRecoveryExact where

-- Literal standard-code instantiation of terminal C/S. Reuse finite program
-- syntax, the canonical Cook bit input, split-tape execution and exact-run
-- proofs. New DASHI glue: a fixed binary output ABI, read from the final head
-- to the first blank, plus the original compact-witness verifier. This is
-- not a new universal solver. Cook 1971 doi:10.1145/800157.805047;
-- Levin 1973 Math-Net.Ru:ppi914. Existing JMD observer/geometry owners retain
-- provenance; research direction Johl Brown; agent-assisted source addition.

open import DASHI.Core.Prelude
open import Data.Maybe.Base using (Maybe; nothing; just)
import Data.Fin.Base as Fin
import DASHI.Mathematics.Complexity.CodedFiniteStandardModeSumExact as Mode
open import Relation.Nullary using (Dec; yes; no)
import Data.Nat.Properties as NP
import Data.List.Base as L
import DASHI.Mathematics.Complexity.CookLevinCircuitGCTBoundary as Cook
import DASHI.Mathematics.Complexity.PNotEqualsNPCookFormulaBinaryCodecExact as Binary
import DASHI.Mathematics.Complexity.Karp21CookStrictTripleBitBoundaryExact as Strict
import DASHI.Mathematics.Complexity.Karp21CookFiniteOccurrenceWitnessExact as K
import DASHI.Mathematics.Complexity.PNPCompactOccurrenceDecisionGainExact as Compact
import DASHI.Mathematics.Complexity.BooleanFormulaFiniteSATDecisionExact as SAT
import DASHI.Mathematics.Complexity.CodedFiniteStandardMachineExact as Code
import DASHI.Mathematics.Complexity.StandardFiniteTapePresentationExact as Present
import DASHI.Mathematics.Complexity.StandardSingleTapeMachineExact as TM
import DASHI.Mathematics.Complexity.CodedStandardPolynomialDeciderExact as Input
import DASHI.Mathematics.Complexity.CodedStandardCanonicalInputExact as Start
import DASHI.Mathematics.Complexity.ConcreteTapeStandardRunExact as Run
import DASHI.Mathematics.Complexity.StandardMachineSpanGrowthExact as Growth
import DASHI.Mathematics.Complexity.StructuralStandardMachineSimulationExact as Span
import DASHI.Mathematics.Complexity.ConcreteTapeMachineLocalityExact as Local
import DASHI.Mathematics.Complexity.ConcreteTapeCanonicalCellBitsExact as Canonical
import DASHI.Mathematics.Complexity.ConcreteTapeInputInitialRowExact as TapeInput
import DASHI.Mathematics.Complexity.StandardBlankTailBisimulationExact as BlankTail
import DASHI.Mathematics.Complexity.GuardedStandardStartBlankTailExact as GuardStart
import DASHI.Mathematics.Complexity.ConcreteTapeStandardLanguageEquivalenceExact as Language
import DASHI.Mathematics.Complexity.PNPTerminalConsumerLeavesExact as Leaves
import DASHI.Mathematics.Complexity.Karp21CookExecutableFiniteVerifierBidiExact as OriginalVerifier
import DASHI.Mathematics.Complexity.PolynomialReductionExact as PR
import DASHI.Mathematics.Complexity.PNotEqualsNPClayCoreExact as Clay
import DASHI.Mathematics.Complexity.PNotEqualsNPDirectSATLowerBoundExact as Direct
import DASHI.Mathematics.Complexity.PolynomialClockArithmeticExact as Clock

record SearchCode : Set where
  field
    program : Code.CodedFiniteStandardTM
    zeroBit oneBit : Fin.Fin (Code.symbolCount program)
    distinctBits : zeroBit ≡ oneBit → ⊥
    zeroNotBlank : zeroBit ≡ Code.blank program → ⊥
    oneNotBlank : oneBit ≡ Code.blank program → ⊥

open SearchCode public

machine : (p : SearchCode) → TM.StandardSingleTapeMachine
  (Fin.Fin (Code.stateCount (program p)))
  (Fin.Fin (Code.symbolCount (program p)))
machine p = Present.finitePresentedStandardMachine
  (Code.decodeCodedStandardTM (program p))

initial : (p : SearchCode) → Leaves.Source →
  TM.StandardConfiguration (machine p)
initial p f =
  Start.canonicalStandardStart
    {machine = Present.finitePresentedStandardToConcrete
      (Code.decodeCodedStandardTM (program p))}
    (Input.formulaInput (program p) (zeroBit p) (oneBit p) f)

-- Only actual quiescence within fuel yields a receipt. Even at zero fuel
-- inspect the terminal state for quiescence; no further transition executed.
record HaltReceipt {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol)
    (fuel : Nat) (start : TM.StandardConfiguration m) : Set where
  field
    steps : Nat
    finish : TM.StandardConfiguration m
    fits : steps ≤ fuel
    execution : Run.StandardExactRun m steps start finish
    quiescent : TM.standardNext m finish ≡ nothing

open HaltReceipt public

boundedHalt : ∀ {State Symbol : Set}
  (m : TM.StandardSingleTapeMachine State Symbol)
  (fuel : Nat) (start : TM.StandardConfiguration m) →
  Maybe (HaltReceipt m fuel start)
boundedHalt m zero start with TM.standardNext m start in eq
... | nothing = just (record
  { steps = zero ; finish = start ; fits = z≤n
  ; execution = Run.standardRunDone ; quiescent = eq })
... | just _ = nothing
boundedHalt m (suc fuel) start with TM.standardNext m start in eq
... | nothing = just (record
  { steps = zero ; finish = start ; fits = z≤n
  ; execution = Run.standardRunDone ; quiescent = eq })
... | just next with boundedHalt m fuel next
...   | nothing = nothing
...   | just h = just (record
  { steps = suc (steps h)
  ; finish = finish h
  ; fits = s≤s (fits h)
  ; execution = Run.standardRunStep eq (execution h)
  ; quiescent = quiescent h })

-- Completeness of bounded replay on the actual standard run: a
-- quiescent execution within the cap cannot be reported as timeout.
-- This is needed for the counterexample finder to certify a real
-- missed computation rather than merely a failed simulator.
boundedHaltComplete : ∀ {State Symbol : Set}
  (m : TM.StandardSingleTapeMachine State Symbol)
  {fuel count : Nat}
  {start end : TM.StandardConfiguration m} →
  Run.StandardExactRun m count start end →
  TM.standardNext m end ≡ nothing → count ≤ fuel →
  Σ (HaltReceipt m fuel start) (λ h →
    (boundedHalt m fuel start ≡ just h) ×
    (finish h ≡ end))
boundedHaltComplete m {fuel = zero}
  Run.standardRunDone halt bound rewrite halt = _ , refl , refl
boundedHaltComplete m {fuel = suc fuel}
  Run.standardRunDone halt bound rewrite halt = _ , refl , refl
boundedHaltComplete m {fuel = zero}
  (Run.standardRunStep edge rest) halt ()
boundedHaltComplete m {fuel = suc fuel}
  (Run.standardRunStep edge rest) halt (s≤s bound)
  rewrite edge with boundedHaltComplete m rest halt bound
... | h , replay , endpoint rewrite replay = _ , refl , endpoint

prepend : Bool → Maybe Leaves.Word → Maybe Leaves.Word
prepend b nothing = nothing
prepend b (just bs) = just (b ∷ bs)

-- Fixed output convention. End of explicit tape is implicit blank;
-- symbols other than the two binary symbols and blank fail closed.
decode : (p : SearchCode) →
  List (Fin.Fin (Code.symbolCount (program p))) → Maybe Leaves.Word
decode p [] = just []
decode p (a ∷ as)
  with Code.finEqual a (Code.blank (program p))
... | true = just []
... | false with Code.finEqual a (zeroBit p)
...   | true = prepend false (decode p as)
...   | false with Code.finEqual a (oneBit p)
...     | true = prepend true (decode p as)
...     | false = nothing

readOutput : (p : SearchCode) →
  TM.StandardConfiguration (machine p) → Maybe Leaves.Word
readOutput p conf with Code.finEqual (TM.state conf)
  (Code.acceptingState (program p))
... | false = nothing
... | true = decode p (TM.scanned conf ∷ TM.right conf)

execute : SearchCode → Nat → Leaves.Source → Maybe Leaves.Word
execute p t f with boundedHalt (machine p) t (initial p f)
... | nothing = nothing
... | just receipt = readOutput p (finish receipt)

-- No hypothetical output or clock is substituted for the original
-- quiescent execution in the terminal observation.
executeExact : (p : SearchCode) (t : Nat) (f : Leaves.Source)
  {count : Nat} {end : TM.StandardConfiguration (machine p)} →
  Run.StandardExactRun (machine p) count (initial p f) end →
  TM.standardNext (machine p) end ≡ nothing → count ≤ t →
  execute p t f ≡ readOutput p end
executeExact p t f actual halt fits
  with boundedHaltComplete (machine p) actual halt fits
... | h , replay , endpoint rewrite replay | endpoint = refl

-- These are now concrete literal finite-code endpoints, not arbitrary
-- mathematical functions. Actual verification remains independently
-- evaluated in Leaves.Recovery. To identify the precise all-in clock
-- with textbook P, pay output extraction, verification and the existing
-- standard/canonical model transports; do not infer those from fuel.
module Terminal = Leaves.Recovery SearchCode execute

C : Set
C = Terminal.C

S : Set
S = Terminal.S

S-blocks-C : S → C → ⊥
S-blocks-C = Terminal.S-blocks-C

-- No code witness for C, no universal miss producer for S supplied.

------------------------------------------------------------------------
-- Direct terminal S witness production. No new complexity invariant.
-- Reuse the existing original-source finite SAT decision and exact
-- compact/reopen equivalence. Enumerate literal binary source words
-- up to a supplied length, then replay the SAME coded candidate at
-- its SAME original polynomial clock. Exhaustion is only bounded.
------------------------------------------------------------------------

private
  decideWord : (P : Leaves.Word → Set) →
    ((w : Leaves.Word) → Dec (P w)) → (n : Nat) →
    Dec (Σ Leaves.Word (λ w → (L.length w ≤ n) × P w))
  decideWord P test zero with test []
  ... | yes p = yes ([] , z≤n , p)
  ... | no absent = no λ
    { ([] , _ , p) → absent p
    ; (_ ∷ _ , () , _) }
  decideWord P test (suc n) with test []
  ... | yes p = yes ([] , z≤n , p)
  ... | no absent with decideWord (λ w → P (false ∷ w))
      (λ w → test (false ∷ w)) n
  ...   | yes (w , size , p) = yes (false ∷ w , s≤s size , p)
  ...   | no noFalse with decideWord (λ w → P (true ∷ w))
        (λ w → test (true ∷ w)) n
  ...     | yes (w , size , p) = yes (true ∷ w , s≤s size , p)
  ...     | no noTrue = no λ
    { ([] , _ , p) → absent p
    ; (false ∷ w , s≤s size , p) → noFalse (w , size , p)
    ; (true ∷ w , s≤s size , p) → noTrue (w , size , p) }

  decideSat : (f : Leaves.Source) → Dec (Cook.Satisfiable f)
  decideSat f with SAT.decideFiniteSAT (Compact.compact f)
  ... | inj₁ sat = yes (Compact.fromCompactSat f sat)
  ... | inj₂ empty = no (λ sat → empty (Compact.toCompactSat f sat))

  falseNeTrue : false ≡ true → ⊥
  falseNeTrue ()

  -- The cutoffs are checked on the original canonical input grade,
  -- not on a normalized or renamed equivalent formula.
  FitsMiss : SearchCode → Nat → Nat → Nat → Nat → Leaves.Source → Set
  FitsMiss e c k lower upper f =
    (lower ≤ Leaves.grade f) ×
    ((Leaves.grade f ≤ upper) ×
      (Cook.Satisfiable f × (Terminal.observed e c k f ≡ false)))

  decideFitsMiss : (e : SearchCode) (c k lower upper : Nat)
    (f : Leaves.Source) → Dec (FitsMiss e c k lower upper f)
  decideFitsMiss e c k lower upper f
    with NP._≤?_ lower (Leaves.grade f)
  ... | no bad = no (λ p → bad (proj₁ p))
  ... | yes lo with NP._≤?_ (Leaves.grade f) upper
  ...   | no bad = no (λ p → bad (proj₁ (proj₂ p)))
  ...   | yes hi with Terminal.observed e c k f in eq
  ...     | true = no (λ p → falseNeTrue
    (trans (sym (proj₂ (proj₂ (proj₂ p)))) eq))
  ...     | false with decideSat f
  ...       | no empty = no (λ p → empty (proj₁ (proj₂ (proj₂ p))))
  ...       | yes sat = yes (lo , hi , sat , eq)

  DecodedMiss : SearchCode → Nat → Nat → Nat → Nat → Leaves.Word → Set
  DecodedMiss e c k lower upper w with Strict.strictDecodeCookFormulaBits w
  ... | nothing = ⊥
  ... | just f = FitsMiss e c k lower upper f

  decideDecodedMiss : (e : SearchCode) (c k lower upper : Nat)
    (w : Leaves.Word) → Dec (DecodedMiss e c k lower upper w)
  decideDecodedMiss e c k lower upper w with Strict.strictDecodeCookFormulaBits w
  ... | nothing = no (λ p → p)
  ... | just f = decideFitsMiss e c k lower upper f

  decodedToMiss : (e : SearchCode) (c k lower upper : Nat)
    (w : Leaves.Word) → DecodedMiss e c k lower upper w →
    Σ (Terminal.Miss e c k lower) (λ m → Leaves.grade (proj₁ m) ≤ upper)
  decodedToMiss e c k lower upper w p with Strict.strictDecodeCookFormulaBits w
  ... | nothing = ⊥-elim p
  ... | just f with p
  ...   | lo , hi , sat , miss = (f , lo , sat , miss) , hi

  originalWordMiss : (e : SearchCode) (c k lower upper : Nat)
    (f : Leaves.Source) → FitsMiss e c k lower upper f →
    DecodedMiss e c k lower upper (Binary.encodeFormulaBits f)
  originalWordMiss e c k lower upper f p
    rewrite Strict.strictCookFormulaRoundTrip f = p

  encodedLength : (f : Leaves.Source) →
    L.length (Binary.encodeFormulaBits f) ≡ Leaves.grade f
  encodedLength f =
    trans (sym (K.canonicalBitWordIsListLength (Binary.encodeFormulaBits f)))
      (K.wordLengthMatchesCookBinaryLength (Binary.encodeFormulaBits f))

-- Exact finite decision: positive result INHABITS the original
-- pointwise S obligation; negative result certifies only this bound.
-- No caller-supplied satisfiability proof or candidate miss is needed.
findMissWithin : (e : SearchCode) (c k lower upper : Nat) →
  Dec (Σ (Terminal.Miss e c k lower) (λ m → Leaves.grade (proj₁ m) ≤ upper))
findMissWithin e c k lower upper with
    decideWord (DecodedMiss e c k lower upper)
      (decideDecodedMiss e c k lower upper) upper
... | yes (w , size , miss) = yes (decodedToMiss e c k lower upper w miss)
... | no exhausted = no λ
  { ((f , lo , sat , miss) , hi) →
      exhausted (Binary.encodeFormulaBits f ,
        subst (λ n → n ≤ upper) (sym (encodedLength f)) hi ,
        originalWordMiss e c k lower upper f (lo , hi , sat , miss)) }

-- S now has a literal witness-search route: increase upper until
-- findMissWithin succeeds, keeping e,c,k,lower fixed. Its universal
-- termination is NOT established and is precisely the mathematical
-- obstruction. No timeout of this meta-search is an S witness.

-- Actual terminal C receiver for the existing decision-guided source
-- algorithm. A correct decision function alone is not a finite code.
-- The same-code execution equality at the declared polynomial budget
-- must be proved by the ordinary-machine compiler, not postulated.
compiledDecisionGivesC : ∀ {cost}
  (satP : PR.InP cost Clay.SATLanguage)
  (p : SearchCode) (c k : Nat) →
  (∀ f → execute p (Clock.formulaPolynomialBudget c k f) f ≡
    Compact.candidateOutput (Direct.inPToPolynomialSATDeciderCandidate satP) f) →
  C
compiledDecisionGivesC satP p c k compiled =
  p , c , k , λ f sat →
    trans
      (cong (Leaves.verify f)
        (trans (compiled f) (Compact.candidateOutputComplete satP f sat)))
      (Compact.candidateBitsComplete satP f sat)


-- Exact successful finite-search receipt for the EXISTING S finder.
-- This does not assert that such a bound exists for every code.
SuccessfulBound : SearchCode → Nat → Nat → Nat → Set
SuccessfulBound e c k lower =
  Σ Nat (λ upper →
    Σ (Σ (Terminal.Miss e c k lower)
      (λ m → Leaves.grade (proj₁ m) ≤ upper))
      (λ r → findMissWithin e c k lower upper ≡ yes r))

-- Pointwise form: a literal miss pays its own successful finite bound.
-- No global inhabitant of S is required to use this receiver.
miss-to-successful-bound : ∀ e c k lower →
  Terminal.Miss e c k lower → SuccessfulBound e c k lower
miss-to-successful-bound e c k lower (f , large , sat , miss)
  with findMissWithin e c k lower (Leaves.grade f) in eq
... | yes r = Leaves.grade f , r , eq
... | no exhausted = ⊥-elim
  (exhausted ((f , large , sat , miss) , NP.≤-refl))

S-to-successful-bound : S → ∀ e c k lower → SuccessfulBound e c k lower
S-to-successful-bound separate e c k lower =
  miss-to-successful-bound e c k lower (separate e c k lower)

successful-bounds-to-S :
  (∀ e c k lower → SuccessfulBound e c k lower) → S
successful-bounds-to-S produce e c k lower
  with produce e c k lower
... | upper , (m , fits) , replay = m

------------------------------------------------------------------------
-- Section37: actual successful execution is stable under a larger
-- clock, by replay of the SAME quiescent run. This is not padded
-- execution, a simulation of another code, or a claim of C or S.
-- Failed observations are contravariant in the actual budget.
------------------------------------------------------------------------

boundedHaltWiden : ∀ {State Symbol : Set}
  (m : TM.StandardSingleTapeMachine State Symbol)
  {t u : Nat} {start : TM.StandardConfiguration m} →
  (h : HaltReceipt m t start) → t ≤ u →
  Σ (HaltReceipt m u start) (λ h′ →
    (boundedHalt m u start ≡ just h′) × (finish h′ ≡ finish h))
boundedHaltWiden m h larger =
  boundedHaltComplete m (execution h) (quiescent h)
    (NP.≤-trans (fits h) larger)

verifiedWiden : (p : SearchCode) (f : Leaves.Source) (t u : Nat) →
  t ≤ u → Leaves.verify f (execute p t f) ≡ true →
  Leaves.verify f (execute p u f) ≡ true
verifiedWiden p f t u larger with boundedHalt (machine p) t (initial p f)
... | nothing = λ ()
... | just h = λ good →
  trans (cong (Leaves.verify f)
    (executeExact p u f (execution h) (quiescent h)
      (NP.≤-trans (fits h) larger))) good

verifiedMissNarrow : (p : SearchCode) (f : Leaves.Source) (t u : Nat) →
  t ≤ u → Leaves.verify f (execute p u f) ≡ false →
  Leaves.verify f (execute p t f) ≡ false
verifiedMissNarrow p f t u larger miss
  with Leaves.verify f (execute p t f) in eq
... | false = refl
... | true = ⊥-elim (falseNeTrue
    (trans (sym miss) (verifiedWiden p f t u larger eq)))

-- Native same-program clock transport for the existing C/S terminals.
-- Arithmetic comparison is explicit on the ORIGINAL encoded grade.
completeClockWiden : (p : SearchCode) (c k c′ k′ : Nat) →
  (∀ f → Clock.formulaPolynomialBudget c k f ≤
         Clock.formulaPolynomialBudget c′ k′ f) →
  Terminal.Complete p c k → Terminal.Complete p c′ k′
completeClockWiden p c k c′ k′ larger complete f sat =
  verifiedWiden p f (Clock.formulaPolynomialBudget c k f)
    (Clock.formulaPolynomialBudget c′ k′ f) (larger f) (complete f sat)

missClockNarrow : (p : SearchCode) (c k c′ k′ lower : Nat) →
  (∀ f → Clock.formulaPolynomialBudget c k f ≤
         Clock.formulaPolynomialBudget c′ k′ f) →
  Terminal.Miss p c′ k′ lower → Terminal.Miss p c k lower
missClockNarrow p c k c′ k′ lower larger (f , big , sat , miss) =
  f , big , sat ,
  verifiedMissNarrow p f (Clock.formulaPolynomialBudget c k f)
    (Clock.formulaPolynomialBudget c′ k′ f) (larger f) miss

------------------------------------------------------------------------
-- Same actual witness output under the EXISTING blank-tail bisimulation.
-- This pays the output ABI extension of the guarded decision compiler;
-- it does not compile an arbitrary search policy or finite exception trie.
------------------------------------------------------------------------

decodeBlankTail : (p : SearchCode)
  {xs ys : List (Fin.Fin (Code.symbolCount (program p)))} →
  BlankTail.ListBlankTailEq (Code.blank (program p)) xs ys →
  decode p xs ≡ decode p ys
decodeBlankTail p {[]} {[]} eq = refl
decodeBlankTail p {[]} {y ∷ ys} eq
  rewrite sym (eq zero) | Code.finEqualRefl (Code.blank (program p)) = refl
decodeBlankTail p {x ∷ xs} {[]} eq
  rewrite eq zero | Code.finEqualRefl (Code.blank (program p)) = refl
decodeBlankTail p {x ∷ xs} {y ∷ ys} eq
  with eq zero
... | refl with Code.finEqual x (Code.blank (program p))
...   | true = refl
...   | false with Code.finEqual x (zeroBit p)
...     | true = cong (prepend false)
            (decodeBlankTail p {xs} {ys} (λ i → eq (suc i)))
...     | false with Code.finEqual x (oneBit p)
...       | true = cong (prepend true)
              (decodeBlankTail p {xs} {ys} (λ i → eq (suc i)))
...       | false = refl

readOutputBlankTail : (p : SearchCode)
  {x y : TM.StandardConfiguration (machine p)} →
  BlankTail.ConfigurationBlankTailEq x y →
  readOutput p x ≡ readOutput p y
readOutputBlankTail p {x} {y} eq
  with BlankTail.stateEq eq | BlankTail.scannedEq eq
... | refl | refl with Code.finEqual (TM.state x) (Code.acceptingState (program p))
...   | false = refl
...   | true = decodeBlankTail p
        (BlankTail.consPreservesBlankTailEq (BlankTail.rightEq eq))

quiescentBlankTail : (p : SearchCode)
  {x y : TM.StandardConfiguration (machine p)} →
  BlankTail.ConfigurationBlankTailEq x y →
  TM.standardNext (machine p) x ≡ nothing →
  TM.standardNext (machine p) y ≡ nothing
quiescentBlankTail p {x} {y} eq halt
  with BlankTail.stateEq eq | BlankTail.scannedEq eq
... | refl | refl with TM.transition (machine p) (TM.state x) (TM.scanned x)
...   | nothing = refl
...   | just _ with halt
...     | ()

-- No additional execution steps are introduced by materializing blanks.
-- Transport exactly the actual run, preserve quiescence, and reopen the
-- same output under the SAME fuel. Reuse boundedHaltComplete, not a new
-- guarded evaluator.
transportWitnessHalt : (p : SearchCode) (fuel : Nat)
  {x y : TM.StandardConfiguration (machine p)} →
  BlankTail.ConfigurationBlankTailEq x y →
  (h : HaltReceipt (machine p) fuel x) →
  Σ (HaltReceipt (machine p) fuel y) (λ h′ →
    (steps h′ ≡ steps h) ×
    (readOutput p (finish h) ≡ readOutput p (finish h′)))
transportWitnessHalt p fuel eq h
  with BlankTail.transportExactRunAcrossBlankTailEq eq (execution h)
... | end , run , rel =
  record { steps = steps h ; finish = end ; fits = fits h
         ; execution = run ; quiescent = quiescentBlankTail p rel (quiescent h) }
  , refl , readOutputBlankTail p rel

-- Actual canonical Cook source, rather than an arbitrary pair of
-- configurations. Materialize a finite guard margin at the SAME fuel.
guardedWitnessStart : (p : SearchCode) (f : Leaves.Source) (fuel : Nat) →
  TM.StandardConfiguration (machine p)
guardedWitnessStart p f fuel =
  Language.guardedStandardStart
    (Input.formulaInput (program p) (zeroBit p) (oneBit p) f) fuel

canonicalGuardedWitnessEq : (p : SearchCode) (f : Leaves.Source) (fuel : Nat) →
  BlankTail.ConfigurationBlankTailEq (initial p f) (guardedWitnessStart p f fuel)
canonicalGuardedWitnessEq p f fuel =
  GuardStart.guardedStandardStartBlankTailEq
    (Input.formulaInput (program p) (zeroBit p) (oneBit p) f) fuel

reverseWitnessEq : (p : SearchCode)
  {x y : TM.StandardConfiguration (machine p)} →
  BlankTail.ConfigurationBlankTailEq x y →
  BlankTail.ConfigurationBlankTailEq y x
reverseWitnessEq p eq = record
  { BlankTail.stateEq = sym (BlankTail.stateEq eq)
  ; BlankTail.scannedEq = sym (BlankTail.scannedEq eq)
  ; BlankTail.leftEq = BlankTail.listBlankTailEqSym (BlankTail.leftEq eq)
  ; BlankTail.rightEq = BlankTail.listBlankTailEqSym (BlankTail.rightEq eq) }

canonicalToGuardedWitnessHalt : (p : SearchCode) (f : Leaves.Source) (fuel : Nat) →
  (h : HaltReceipt (machine p) fuel (initial p f)) →
  Σ (HaltReceipt (machine p) fuel (guardedWitnessStart p f fuel)) (λ h′ →
    (steps h′ ≡ steps h) × (execute p fuel f ≡ readOutput p (finish h′)))
canonicalToGuardedWitnessHalt p f fuel h
  with transportWitnessHalt p fuel (canonicalGuardedWitnessEq p f fuel) h
... | h′ , count , out =
  h′ , count , trans (executeExact p fuel f (execution h) (quiescent h) (fits h)) out

guardedToCanonicalWitnessHalt : (p : SearchCode) (f : Leaves.Source) (fuel : Nat) →
  (h : HaltReceipt (machine p) fuel (guardedWitnessStart p f fuel)) →
  Σ (HaltReceipt (machine p) fuel (initial p f)) (λ h′ →
    (steps h′ ≡ steps h) × (execute p fuel f ≡ readOutput p (finish h)))
guardedToCanonicalWitnessHalt p f fuel h
  with transportWitnessHalt p fuel
    (reverseWitnessEq p (canonicalGuardedWitnessEq p f fuel)) h
... | h′ , count , out =
  h′ , count , trans (executeExact p fuel f (execution h′) (quiescent h′) (fits h′)) (sym out)

------------------------------------------------------------------------
-- Section42: actual output length, charged by original input and actual
-- machine steps, not a free arbitrary word. Reuse existing span growth.
------------------------------------------------------------------------

prependLengthBound : (b : Bool) (n : Nat) {z : Maybe Leaves.Word}
  {w : Leaves.Word} →
  (∀ v → z ≡ just v → L.length v ≤ n) →
  prepend b z ≡ just w → L.length w ≤ suc n
prependLengthBound b n {nothing} bound ()
prependLengthBound b n {just v} bound refl =
  s≤s (bound v refl)

decodeLengthBound : (p : SearchCode)
  (xs : List (Fin.Fin (Code.symbolCount (program p))))
  {w : Leaves.Word} →
  decode p xs ≡ just w → L.length w ≤ Span.listLength xs
decodeLengthBound p [] refl = z≤n
decodeLengthBound p (a ∷ as) eq
  with Code.finEqual a (Code.blank (program p))
... | true with eq
...   | refl = z≤n
... | false with Code.finEqual a (zeroBit p)
...   | true = prependLengthBound false (Span.listLength as)
        (λ v e → decodeLengthBound p as e) eq
...   | false with Code.finEqual a (oneBit p)
...     | true = prependLengthBound true (Span.listLength as)
          (λ v e → decodeLengthBound p as e) eq
...     | false with eq
...       | ()

rightInSum : (a b : Nat) → b ≤ a + b
rightInSum zero b = NP.≤-refl
rightInSum (suc a) b =
  NP.≤-trans (rightInSum a b) (NP.n≤1+n (a + b))

readOutputLengthBound : (p : SearchCode)
  (conf : TM.StandardConfiguration (machine p)) {w : Leaves.Word} →
  readOutput p conf ≡ just w → L.length w ≤ Span.configurationSpan conf
readOutputLengthBound p conf eq
  with Code.finEqual (TM.state conf) (Code.acceptingState (program p))
... | false with eq
...   | ()
... | true = NP.≤-trans
    (decodeLengthBound p (TM.scanned conf ∷ TM.right conf) eq)
    (rightInSum (Span.listLength (TM.left conf))
      (suc (Span.listLength (TM.right conf))))

spanLengthBinary : ∀ {A : Set} (xs : List A) →
  Span.listLength xs ≡ Binary.listLength xs
spanLengthBinary [] = refl
spanLengthBinary (x ∷ xs) = cong suc (spanLengthBinary xs)

canonicalStartSpanBound : ∀ {m : Local.ConcreteTapeMachine}
  (xs : TapeInput.InputWord m) →
  Span.configurationSpan (Start.canonicalStandardStart {machine = m} xs)
  ≤ suc (Binary.listLength xs)
canonicalStartSpanBound [] = NP.≤-refl
canonicalStartSpanBound (x ∷ xs) rewrite spanLengthBinary xs =
  NP.n≤1+n _

initialSpanBound : (p : SearchCode) (f : Leaves.Source) →
  Span.configurationSpan (initial p f) ≤ suc (Leaves.grade f)
initialSpanBound p f =
  subst (λ n → Span.configurationSpan (initial p f) ≤ suc n)
    (Input.formulaInputLengthExact (program p) (zeroBit p) (oneBit p) f)
    (canonicalStartSpanBound
      (Input.formulaInput (program p) (zeroBit p) (oneBit p) f))

-- The raw output cannot be longer than represented input span plus
-- the actual run length. This covers invalid but syntactically binary
-- outputs too; original verification still required independently.
executeOutputLengthBound : (p : SearchCode) (f : Leaves.Source)
  (fuel : Nat) {w : Leaves.Word} →
  execute p fuel f ≡ just w →
  L.length w ≤ suc (Leaves.grade f) + fuel
executeOutputLengthBound p f fuel eq
  with boundedHalt (machine p) fuel (initial p f)
... | nothing with eq
...   | ()
... | just h = NP.≤-trans
    (readOutputLengthBound p (finish h) eq)
    (NP.≤-trans (Growth.standardRunSpanBound (execution h))
      (NP.+-mono-≤ (initialSpanBound p f) (fits h)))


------------------------------------------------------------------------
-- Section44. Actual single-exception finite code constructor.
-- Reuse the finite local table compiler in CodedFiniteStandardMachineExact.
-- The resident code is never replaced by a new mathematical interpreter.
-- A finite list of exceptions is compiled by iterating this constructor.
------------------------------------------------------------------------

private
  splitMode : ∀ {m n : Nat} → Fin.Fin (m + n) → Fin.Fin m ⊎ Fin.Fin n
  splitMode {zero} i = inj₂ i
  splitMode {suc m} Fin.zero = inj₁ Fin.zero
  splitMode {suc m} (Fin.suc i) with splitMode {m} i
  ... | inj₁ q = inj₁ (Fin.suc q)
  ... | inj₂ q = inj₂ q

  bitAt : List Bool → Nat → Maybe Bool
  bitAt [] i = nothing
  bitAt (b ∷ bs) zero = just b
  bitAt (b ∷ bs) (suc i) = bitAt bs i

-- A predecessor phase remains in its original finite block.
private
  weakenPhase : ∀ {n : Nat} → Fin.Fin n → Fin.Fin (suc n)
  weakenPhase {zero} ()
  weakenPhase {suc n} Fin.zero = Fin.zero
  weakenPhase {suc n} (Fin.suc i) = Fin.suc (weakenPhase i)


-- The finite word cursor exposes either a delimiter or a bit together
-- with its *already bounded* successor. No dynamic cast/jump remains.
private
  data WordPhase (n : Nat) : Set where
    wordEnd : WordPhase n
    wordBit : Bool → Fin.Fin (suc n) → WordPhase n

  readWordPhase : (w : List Bool) → Fin.Fin (suc (L.length w)) →
    WordPhase (L.length w)
  readWordPhase [] Fin.zero = wordEnd
  readWordPhase [] (Fin.suc ())
  readWordPhase (b ∷ bs) Fin.zero = wordBit b (Fin.suc Fin.zero)
  readWordPhase (b ∷ bs) (Fin.suc i) with readWordPhase bs i
  ... | wordEnd = wordEnd
  ... | wordBit c j = wordBit c (Fin.suc j)

  lastWordPhase : (w : List Bool) → Fin.Fin (suc (L.length w))
  lastWordPhase [] = Fin.zero
  lastWordPhase (b ∷ bs) = Fin.suc (lastWordPhase bs)

  typedExtra : Nat → Nat → Nat
  typedExtra n m = suc (suc n + (suc n + (suc n + (suc m + suc m))))

  checkIndex : ∀ {n m} → Fin.Fin (suc n) → Fin.Fin (typedExtra n m)
  checkIndex {n} {m} i = Fin.suc
    (Mode.embedLeft {m = suc n} {n = suc n + (suc n + (suc m + suc m))} i)

  failIndex : ∀ {n m} → Fin.Fin (suc n) → Fin.Fin (typedExtra n m)
  failIndex {n} {m} i = Fin.suc
    (Mode.embedRight {m = suc n} {n = suc n + (suc n + (suc m + suc m))}
      (Mode.embedLeft {m = suc n} {n = suc n + (suc m + suc m)} i))

  hitIndex : ∀ {n m} → Fin.Fin (suc n) → Fin.Fin (typedExtra n m)
  hitIndex {n} {m} i = Fin.suc
    (Mode.embedRight {m = suc n} {n = suc n + (suc n + (suc m + suc m))}
      (Mode.embedRight {m = suc n} {n = suc n + (suc m + suc m)}
        (Mode.embedLeft {m = suc n} {n = suc m + suc m} i)))

  writeIndex : ∀ {n m} → Fin.Fin (suc m) → Fin.Fin (typedExtra n m)
  writeIndex {n} {m} i = Fin.suc
    (Mode.embedRight {m = suc n} {n = suc n + (suc n + (suc m + suc m))}
      (Mode.embedRight {m = suc n} {n = suc n + (suc m + suc m)}
        (Mode.embedRight {m = suc n} {n = suc m + suc m}
          (Mode.embedLeft {m = suc m} {n = suc m} i))))

  backIndex : ∀ {n m} → Fin.Fin (suc m) → Fin.Fin (typedExtra n m)
  backIndex {n} {m} i = Fin.suc
    (Mode.embedRight {m = suc n} {n = suc n + (suc n + (suc m + suc m))}
      (Mode.embedRight {m = suc n} {n = suc n + (suc m + suc m)}
        (Mode.embedRight {m = suc n} {n = suc m + suc m}
          (Mode.embedRight {m = suc m} {n = suc m} i))))


-- Literal finite state layout:
-- resident | accept | check[0..L] | fail rewind[0..L] |
-- hit rewind[0..L] | writer[0..W] | output rewind[0..W].
-- Only the exception word and output determine these finite blocks.
patchOneMachine : (p : SearchCode) (word output : Leaves.Word) →
  TM.StandardSingleTapeMachine
    (Fin.Fin (Code.stateCount (program p) +
      suc (suc (L.length word) + (suc (L.length word) +
        (suc (L.length word) + (suc (L.length output) + suc (L.length output)))))))
    (Fin.Fin (Code.symbolCount (program p)))
patchOneMachine p word output = record
  { TM.blank = Code.blank (program p)
  ; TM.initialState = Mode.embedRight {m = oldCount} {n = extra} (Fin.suc Fin.zero)
  ; TM.acceptingState = Mode.embedRight {m = oldCount} {n = extra} Fin.zero
  ; TM.transition = step
  }
  where
    len = L.length word
    outLen = L.length output
    oldCount = Code.stateCount (program p)
    extra = suc (suc len + (suc len + (suc len + (suc outLen + suc outLen))))
    Q = Fin.Fin (oldCount + extra)
    A = Fin.Fin (Code.symbolCount (program p))
    T = TM.StandardTransition Q A

    accept : Q
    accept = Mode.embedRight {m = oldCount} {n = extra} Fin.zero

    resident : Fin.Fin oldCount → Q
    resident = Mode.embedLeft {m = oldCount} {n = extra}

    freshState : Fin.Fin extra → Q
    freshState = Mode.embedRight {m = oldCount} {n = extra}

    checkState failState hitState : Fin.Fin (suc len) → Q
    checkState i = freshState (checkIndex {len} {outLen} i)
    failState i = freshState (failIndex {len} {outLen} i)
    hitState i = freshState (hitIndex {len} {outLen} i)

    writeState backState : Fin.Fin (suc outLen) → Q
    writeState i = freshState (writeIndex {len} {outLen} i)
    backState i = freshState (backIndex {len} {outLen} i)

    encodeBit : Bool → A
    encodeBit false = zeroBit p
    encodeBit true = oneBit p

    checkPhase : Fin.Fin (suc len) → A → Maybe T
    checkPhase i a with readWordPhase word i
    ... | wordEnd with Code.finEqual a (Code.blank (program p))
    ...   | true = just (TM.standard-transition (hitState i) a Local.stayPut)
    ...   | false = just (TM.standard-transition (failState i) a Local.stayPut)
    checkPhase i a | wordBit b next with Code.finEqual a (encodeBit b)
    ... | true = just (TM.standard-transition (checkState next) a Local.moveRight)
    ... | false = just (TM.standard-transition (failState i) a Local.stayPut)

    failPhase : Fin.Fin (suc len) → A → Maybe T
    failPhase Fin.zero a = just (TM.standard-transition
      (resident (Code.initialState (program p))) a Local.stayPut)
    failPhase (Fin.suc i) a = just (TM.standard-transition
      (failState (weakenPhase i)) a Local.moveLeft)

    hitPhase : Fin.Fin (suc len) → A → Maybe T
    hitPhase Fin.zero a = just (TM.standard-transition (writeState Fin.zero) a Local.stayPut)
    hitPhase (Fin.suc i) a = just (TM.standard-transition
      (hitState (weakenPhase i)) a Local.moveLeft)

    writePhase : Fin.Fin (suc outLen) → A → Maybe T
    writePhase i a with readWordPhase output i
    ... | wordEnd = just (TM.standard-transition (backState (lastWordPhase output))
      (Code.blank (program p)) Local.stayPut)
    ... | wordBit b next = just (TM.standard-transition (writeState next)
      (encodeBit b) Local.moveRight)

    backPhase : Fin.Fin (suc outLen) → A → Maybe T
    backPhase Fin.zero a = just (TM.standard-transition accept a Local.stayPut)
    backPhase (Fin.suc i) a = just (TM.standard-transition
      (backState (weakenPhase i)) a Local.moveLeft)

    fresh : Fin.Fin extra → A → Maybe T
    fresh Fin.zero a = nothing
    fresh (Fin.suc j) a with splitMode {m = suc len} j
    ... | inj₁ i = checkPhase i a
    ... | inj₂ j₁ with splitMode {m = suc len} j₁
    ...   | inj₁ i = failPhase i a
    ...   | inj₂ j₂ with splitMode {m = suc len} j₂
    ...     | inj₁ i = hitPhase i a
    ...     | inj₂ j₃ with splitMode {m = suc outLen} j₃
    ...       | inj₁ i = writePhase i a
    ...       | inj₂ i = backPhase i a

    old : Fin.Fin oldCount → A → Maybe T
    old q a with TM.transition (machine p) q a
    ... | just t = just (TM.standard-transition
      (resident (TM.targetState t)) (TM.writeSymbol t) (TM.direction t))
    ... | nothing with Code.finEqual q (Code.acceptingState (program p))
    ...   | true = just (TM.standard-transition accept a Local.stayPut)
    ...   | false = nothing

    step : Q → A → Maybe T
    step q a with splitMode {m = oldCount} q
    ... | inj₁ oldQ = old oldQ a
    ... | inj₂ newQ = fresh newQ a

patchOne : SearchCode → Leaves.Word → Leaves.Word → SearchCode
patchOne p w v = record
  { program = Code.compileFiniteStandard (patchOneMachine p w v)
  ; zeroBit = zeroBit p
  ; oneBit = oneBit p
  ; distinctBits = distinctBits p
  ; zeroNotBlank = zeroNotBlank p
  ; oneNotBlank = oneNotBlank p
  }

patchFinite : SearchCode → List (Leaves.Word × Leaves.Word) → SearchCode
patchFinite p [] = p
patchFinite p ((w , v) ∷ rest) = patchOne (patchFinite p rest) w v

-- Native compilation preserves the literal local transition at every
-- key, including absent transitions (quiescence). The remaining
-- run-level finite-patch receipt must prove actual scan/rewind/write
-- phases and fallback same-run with the original source and clock.
patchOneTransitionExact : (p : SearchCode) (w v : Leaves.Word) →
  ∀ q a → TM.transition (machine (patchOne p w v)) q a ≡
    TM.transition (patchOneMachine p w v) q a
patchOneTransitionExact p w v = Code.compiledTransitionExact (patchOneMachine p w v)



-- Same literal resident control and tape transport; no added transition
-- occurs during the old live run, only scan/rewind and final accept link.
private
  splitLeftExact : ∀ {m n : Nat} (q : Fin.Fin m) →
    splitMode {m} {n} (Mode.embedLeft {m} {n} q) ≡ inj₁ q
  splitLeftExact {zero} ()
  splitLeftExact {suc m} Fin.zero = refl
  splitLeftExact {suc m} (Fin.suc q) rewrite splitLeftExact {m} q = refl

patchResident : (p : SearchCode) (w v : Leaves.Word) →
  Fin.Fin (Code.stateCount (program p)) →
  Fin.Fin (Code.stateCount (program (patchOne p w v)))
patchResident p w v = Mode.embedLeft {m = Code.stateCount (program p)}
  {n = suc (suc (L.length w) + (suc (L.length w) +
    (suc (L.length w) + (suc (L.length v) + suc (L.length v)))))}

patchConfig : (p : SearchCode) (w v : Leaves.Word) →
  TM.StandardConfiguration (machine p) →
  TM.StandardConfiguration (machine (patchOne p w v))
patchConfig p w v c = TM.standard-configuration
  (TM.left c) (patchResident p w v (TM.state c)) (TM.scanned c) (TM.right c)

patchLiveTransition : (p : SearchCode) (w v : Leaves.Word) →
  (q : Fin.Fin (Code.stateCount (program p))) →
  (a : Fin.Fin (Code.symbolCount (program p))) →
  (t : TM.StandardTransition
    (Fin.Fin (Code.stateCount (program p)))
    (Fin.Fin (Code.symbolCount (program p)))) →
  TM.transition (machine p) q a ≡ just t →
  TM.transition (machine (patchOne p w v)) (patchResident p w v q) a ≡
    just (TM.standard-transition (patchResident p w v (TM.targetState t))
      (TM.writeSymbol t) (TM.direction t))
patchLiveTransition p w v q a t eq
  rewrite patchOneTransitionExact p w v (patchResident p w v q) a
        | splitLeftExact q | eq = refl

patchApplyExact : (p : SearchCode) (w v : Leaves.Word) →
  (c : TM.StandardConfiguration (machine p)) →
  (t : TM.StandardTransition
    (Fin.Fin (Code.stateCount (program p)))
    (Fin.Fin (Code.symbolCount (program p)))) →
  TM.standardApplyTransition (machine (patchOne p w v)) (patchConfig p w v c)
    (TM.standard-transition (patchResident p w v (TM.targetState t))
      (TM.writeSymbol t) (TM.direction t))
  ≡ patchConfig p w v (TM.standardApplyTransition (machine p) c t)
patchApplyExact p w v (TM.standard-configuration [] q a rs)
    (TM.standard-transition z b Local.moveLeft) = refl
patchApplyExact p w v (TM.standard-configuration (l ∷ ls) q a rs)
    (TM.standard-transition z b Local.moveLeft) = refl
patchApplyExact p w v (TM.standard-configuration ls q a rs)
    (TM.standard-transition z b Local.stayPut) = refl
patchApplyExact p w v (TM.standard-configuration ls q a [])
    (TM.standard-transition z b Local.moveRight) = refl
patchApplyExact p w v (TM.standard-configuration ls q a (r ∷ rs))
    (TM.standard-transition z b Local.moveRight) = refl

patchLiveStep : (p : SearchCode) (w v : Leaves.Word) →
  {c d : TM.StandardConfiguration (machine p)} →
  TM.standardNext (machine p) c ≡ just d →
  TM.standardNext (machine (patchOne p w v)) (patchConfig p w v c)
    ≡ just (patchConfig p w v d)
patchLiveStep p w v {c} {d} edge
  with TM.transition (machine p) (TM.state c) (TM.scanned c) in eq
... | nothing with edge
...   | ()
patchLiveStep p w v {c} {d} edge | just t with edge
... | refl
  rewrite patchLiveTransition p w v (TM.state c) (TM.scanned c) t eq
        | patchApplyExact p w v c t = refl

patchResidentRun : (p : SearchCode) (w v : Leaves.Word) →
  ∀ {k} {c d : TM.StandardConfiguration (machine p)} →
  Run.StandardExactRun (machine p) k c d →
  Run.StandardExactRun (machine (patchOne p w v)) k
    (patchConfig p w v c) (patchConfig p w v d)
patchResidentRun p w v Run.standardRunDone = Run.standardRunDone
patchResidentRun p w v (Run.standardRunStep edge rest) =
  Run.standardRunStep (patchLiveStep p w v edge) (patchResidentRun p w v rest)

-- Remaining native receipt: actual prefix scan/rewind/write run counts,
-- accepting-link quiescence and same-output, and their finite-list fold.
-- Do not infer those from the resident run theorem alone.


------------------------------------------------------------------------
-- Acquire the finite patch entries from the original literal words.
-- Exhaustive SAT is permitted here ONLY at the fixed finite cutoff:
-- it constructs a constant finite program, not a polynomial SAT solver.
------------------------------------------------------------------------

wordsAtMost : Nat → List Leaves.Word
wordsAtMost zero = [] ∷ []
wordsAtMost (suc n) =
  [] ∷ (L._++_ (L.map (λ w → false ∷ w) (wordsAtMost n))
               (L.map (λ w → true ∷ w) (wordsAtMost n)))

verifiedException : Leaves.Word → Maybe (Leaves.Word × Leaves.Word)
verifiedException w with Strict.strictDecodeCookFormulaBits w
... | nothing = nothing
... | just f with decideSat f
...   | no _ = nothing
...   | yes sat with K.cookSatisfiableToCompact f sat
...     | v , properties with Leaves.check f v
...       | no _ = nothing
...       | yes _ = just (w , v)

verifiedExceptions : List Leaves.Word → List (Leaves.Word × Leaves.Word)
verifiedExceptions [] = []
verifiedExceptions (w ∷ ws) with verifiedException w
... | nothing = verifiedExceptions ws
... | just entry = entry ∷ verifiedExceptions ws

finiteExceptionEntries : Nat → List (Leaves.Word × Leaves.Word)
finiteExceptionEntries zero = []
finiteExceptionEntries (suc n) = verifiedExceptions (wordsAtMost n)

patchSmall : SearchCode → Nat → SearchCode
patchSmall p cutoff = patchFinite p (finiteExceptionEntries cutoff)

-- The exact proof obligations for TailC -> C now concern this actual
-- generated program: bounded word coverage, successful scan/writer
-- receipt on verified entries, fallback reset and final quiescent link,
-- plus the finite constant overhead folded into the polynomial clock.
-- No existential table or witness is a runtime parameter.


------------------------------------------------------------------------
-- §46: actual finite exception coverage, not existence of an uncompiled
-- table. Reuse the original strict parser and original verifier.
------------------------------------------------------------------------

private
  patchMemberMap : ∀ {A B : Set} (f : A → B) {a : A} {xs : List A} →
    Canonical.Member a xs → Canonical.Member (f a) (L.map f xs)
  patchMemberMap f Canonical.here = Canonical.here
  patchMemberMap f (Canonical.there h) =
    Canonical.there (patchMemberMap f h)

  patchMemberLeft : ∀ {A : Set} {a : A} {xs ys : List A} →
    Canonical.Member a xs → Canonical.Member a (L._++_ xs ys)
  patchMemberLeft Canonical.here = Canonical.here
  patchMemberLeft (Canonical.there h) =
    Canonical.there (patchMemberLeft h)

  patchMemberRight : ∀ {A : Set} {a : A} (xs : List A) {ys : List A} →
    Canonical.Member a ys → Canonical.Member a (L._++_ xs ys)
  patchMemberRight [] h = h
  patchMemberRight (x ∷ xs) h = Canonical.there (patchMemberRight xs h)

wordsAtMostComplete : (n : Nat) (w : Leaves.Word) →
  L.length w ≤ n → Canonical.Member w (wordsAtMost n)
wordsAtMostComplete zero [] h = Canonical.here
wordsAtMostComplete zero (b ∷ bs) ()
wordsAtMostComplete (suc n) [] h = Canonical.here
wordsAtMostComplete (suc n) (false ∷ w) (s≤s h) =
  Canonical.there (patchMemberLeft
    (patchMemberMap (λ u → false ∷ u) (wordsAtMostComplete n w h)))
wordsAtMostComplete (suc n) (true ∷ w) (s≤s h) =
  Canonical.there (patchMemberRight (L.map (λ u → false ∷ u) (wordsAtMost n))
    (patchMemberMap (λ u → true ∷ u) (wordsAtMostComplete n w h)))

verifiedExceptionComplete : (f : Leaves.Source) → Cook.Satisfiable f →
  Σ Leaves.Word (λ v → Leaves.Valid f v ×
    (verifiedException (Binary.encodeFormulaBits f) ≡
      just (Binary.encodeFormulaBits f , v)))
verifiedExceptionComplete f sat
  rewrite Strict.strictCookFormulaRoundTrip f
  with decideSat f
... | no bad = ⊥-elim (bad sat)
... | yes witness with K.cookSatisfiableToCompact f witness
...   | v , proof with Leaves.check f v
...     | no bad = ⊥-elim (bad proof)
...     | yes accepted = v , accepted , refl

verifiedExceptionsMember : {w : Leaves.Word} {ws : List Leaves.Word}
  {e : Leaves.Word × Leaves.Word} →
  Canonical.Member w ws → verifiedException w ≡ just e →
  Canonical.Member e (verifiedExceptions ws)
verifiedExceptionsMember Canonical.here eq rewrite eq = Canonical.here
verifiedExceptionsMember {ws = a ∷ as} (Canonical.there h) eq
  with verifiedException a
... | nothing = verifiedExceptionsMember h eq
... | just other = Canonical.there (verifiedExceptionsMember h eq)

private
  binaryListLengthExact : ∀ {A : Set} (xs : List A) →
    L.length xs ≡ Binary.listLength xs
  binaryListLengthExact [] = refl
  binaryListLengthExact (x ∷ xs) = cong suc (binaryListLengthExact xs)

finiteExceptionEntriesComplete : (n : Nat) (f : Leaves.Source) →
  Leaves.grade f ≤ n → Cook.Satisfiable f →
  Σ Leaves.Word (λ v → Leaves.Valid f v ×
    Canonical.Member (Binary.encodeFormulaBits f , v)
      (finiteExceptionEntries (suc n)))
finiteExceptionEntriesComplete n f fits sat with verifiedExceptionComplete f sat
... | v , valid , entry =
  v , valid , verifiedExceptionsMember
    (wordsAtMostComplete n (Binary.encodeFormulaBits f)
      (subst (λ k → k ≤ n)
        (sym (binaryListLengthExact (Binary.encodeFormulaBits f))) fits))
    entry

-- This closes the finite table *coverage* seam. Actual patch hit and
-- miss phase-run receipts still need the scan/rewind/write/accept proof.


------------------------------------------------------------------------
-- Actual terminal links. The resident code may visit its accepting
-- state before halting: only the absent-transition accepting key is
-- linked. Rejecting quiescent keys remain absent.
------------------------------------------------------------------------

private
  splitRightExact : ∀ {m n : Nat} (q : Fin.Fin n) →
    splitMode {m} {n} (Mode.embedRight {m} {n} q) ≡ inj₂ q
  splitRightExact {zero} q = refl
  splitRightExact {suc m} q rewrite splitRightExact {m} q = refl

patchAcceptConfig : (p : SearchCode) (w v : Leaves.Word) →
  TM.StandardConfiguration (machine p) →
  TM.StandardConfiguration (machine (patchOne p w v))
patchAcceptConfig p w v c = TM.standard-configuration
  (TM.left c) (Code.acceptingState (program (patchOne p w v)))
  (TM.scanned c) (TM.right c)

patchAcceptTransition : (p : SearchCode) (w v : Leaves.Word) →
  (a : Fin.Fin (Code.symbolCount (program p))) →
  TM.transition (machine p) (Code.acceptingState (program p)) a ≡ nothing →
  TM.transition (machine (patchOne p w v))
    (patchResident p w v (Code.acceptingState (program p))) a ≡
      just (TM.standard-transition
        (Code.acceptingState (program (patchOne p w v))) a Local.stayPut)
patchAcceptTransition p w v a absent
  rewrite patchOneTransitionExact p w v
    (patchResident p w v (Code.acceptingState (program p))) a
        | splitLeftExact (Code.acceptingState (program p))
        | absent | Code.finEqualRefl (Code.acceptingState (program p)) = refl

patchAcceptQuiescent : (p : SearchCode) (w v : Leaves.Word) →
  (c : TM.StandardConfiguration (machine p)) →
  TM.standardNext (machine (patchOne p w v)) (patchAcceptConfig p w v c)
    ≡ nothing
patchAcceptQuiescent p w v (TM.standard-configuration ls q a rs)
  rewrite patchOneTransitionExact p w v
    (Code.acceptingState (program (patchOne p w v))) a
        | splitRightExact {m = Code.stateCount (program p)} Fin.zero = refl

patchAcceptStep : (p : SearchCode) (w v : Leaves.Word) →
  (c : TM.StandardConfiguration (machine p)) →
  TM.state c ≡ Code.acceptingState (program p) →
  TM.transition (machine p) (TM.state c) (TM.scanned c) ≡ nothing →
  TM.standardNext (machine (patchOne p w v)) (patchConfig p w v c)
    ≡ just (patchAcceptConfig p w v c)
patchAcceptStep p w v (TM.standard-configuration ls q a rs) refl absent
  rewrite patchAcceptTransition p w v a absent = refl

patchRejectQuiescent : (p : SearchCode) (w v : Leaves.Word) →
  (c : TM.StandardConfiguration (machine p)) →
  (TM.state c ≡ Code.acceptingState (program p) → ⊥) →
  TM.transition (machine p) (TM.state c) (TM.scanned c) ≡ nothing →
  TM.standardNext (machine (patchOne p w v)) (patchConfig p w v c) ≡ nothing
patchRejectQuiescent p w v (TM.standard-configuration ls q a rs) different absent
  rewrite patchOneTransitionExact p w v (patchResident p w v q) a
        | splitLeftExact q | absent
  with Code.finEqual q (Code.acceptingState (program p)) in eq
... | false = refl
... | true = ⊥-elim (different (Code.finEqualSound eq))

patchDecodeSame : (p : SearchCode) (w v : Leaves.Word) →
  (xs : List (Fin.Fin (Code.symbolCount (program p)))) →
  decode (patchOne p w v) xs ≡ decode p xs
patchDecodeSame p w v [] = refl
patchDecodeSame p w v (a ∷ as)
  with Code.finEqual a (Code.blank (program p))
... | true = refl
... | false with Code.finEqual a (zeroBit p)
...   | true = cong (prepend false) (patchDecodeSame p w v as)
...   | false with Code.finEqual a (oneBit p)
...     | true = cong (prepend true) (patchDecodeSame p w v as)
...     | false = refl

patchAcceptOutput : (p : SearchCode) (w v : Leaves.Word) →
  (c : TM.StandardConfiguration (machine p)) →
  TM.state c ≡ Code.acceptingState (program p) →
  readOutput (patchOne p w v) (patchAcceptConfig p w v c) ≡
    readOutput p c
patchAcceptOutput p w v (TM.standard-configuration ls q a rs) refl
  rewrite Code.finEqualRefl (Code.acceptingState (program p))
        | Code.finEqualRefl (Code.acceptingState (program (patchOne p w v))) =
    patchDecodeSame p w v (a ∷ rs)

-- Same live run + exact one-step final accepting link, without
-- changing output ABI. This is the suffix of the mismatch path.
-- Native prefix scan/rewind and hit writer remain separate.


------------------------------------------------------------------------
-- §47: exact literal writer readout, including arbitrary stale suffix.
-- The first blank written after the output is the ABI delimiter.
------------------------------------------------------------------------

private
  finUnequal : ∀ {n : Nat} {x y : Fin.Fin n} →
    (x ≡ y → ⊥) → Code.finEqual x y ≡ false
  finUnequal {x = x} {y = y} ne with Code.finEqual x y in eq
  ... | false = refl
  ... | true = ⊥-elim (ne (Code.finEqualSound eq))

  patchWordSymbols : (p : SearchCode) → Leaves.Word →
    List (Fin.Fin (Code.symbolCount (program p)))
  patchWordSymbols p [] = []
  patchWordSymbols p (false ∷ bs) = zeroBit p ∷ patchWordSymbols p bs
  patchWordSymbols p (true ∷ bs) = oneBit p ∷ patchWordSymbols p bs

decodeWrittenWord : (p : SearchCode) (v : Leaves.Word)
  (stale : List (Fin.Fin (Code.symbolCount (program p)))) →
  decode p (L._++_ (patchWordSymbols p v)
    (Code.blank (program p) ∷ stale)) ≡ just v
decodeWrittenWord p [] stale
  rewrite Code.finEqualRefl (Code.blank (program p)) = refl
decodeWrittenWord p (false ∷ bs) stale
  rewrite finUnequal (zeroNotBlank p)
        | Code.finEqualRefl (zeroBit p)
        | decodeWrittenWord p bs stale = refl
decodeWrittenWord p (true ∷ bs) stale
  rewrite finUnequal (oneNotBlank p)
        | finUnequal (λ eq → distinctBits p (sym eq))
        | Code.finEqualRefl (oneBit p)
        | decodeWrittenWord p bs stale = refl

-- Concatenate exact counts, using the same standard-run carrier.
private
  patchRunAppend : ∀ {State Symbol : Set}
    {m : TM.StandardSingleTapeMachine State Symbol}
    {a b : Nat} {x y z : TM.StandardConfiguration m} →
    Run.StandardExactRun m a x y →
    Run.StandardExactRun m b y z →
    Run.StandardExactRun m (a + b) x z
  patchRunAppend Run.standardRunDone suffix = suffix
  patchRunAppend (Run.standardRunStep edge rest) suffix =
    Run.standardRunStep edge (patchRunAppend rest suffix)

-- Complete the accepting suffix of a fallback, now including its
-- actual additional transition, genuine halt and output.
patchResidentAcceptRun : (p : SearchCode) (w v : Leaves.Word) →
  ∀ {k} {start end : TM.StandardConfiguration (machine p)} →
  Run.StandardExactRun (machine p) k start end →
  TM.state end ≡ Code.acceptingState (program p) →
  TM.transition (machine p) (TM.state end) (TM.scanned end) ≡ nothing →
  Run.StandardExactRun (machine (patchOne p w v)) (k + suc zero)
    (patchConfig p w v start) (patchAcceptConfig p w v end)
patchResidentAcceptRun p w v {end = end} actual accepted absent =
  patchRunAppend (patchResidentRun p w v actual)
    (Run.standardRunStep (patchAcceptStep p w v end accepted absent)
      Run.standardRunDone)

-- The remaining prefix-reset receipt is an actual run (not an
-- extensional assertion of reset). Once supplied, the complete
-- fallback is now a literal execute equality at the exact total clock.
patchFallbackAcceptExecute : (p : SearchCode) (w v : Leaves.Word)
  (f : Leaves.Source) {h k fuel : Nat}
  {end : TM.StandardConfiguration (machine p)} →
  Run.StandardExactRun (machine (patchOne p w v)) h
    (initial (patchOne p w v) f) (patchConfig p w v (initial p f)) →
  Run.StandardExactRun (machine p) k (initial p f) end →
  TM.state end ≡ Code.acceptingState (program p) →
  TM.transition (machine p) (TM.state end) (TM.scanned end) ≡ nothing →
  h + (k + suc zero) ≤ fuel →
  execute (patchOne p w v) fuel f ≡ readOutput p end
patchFallbackAcceptExecute p w v f {end = end}
    reset actual accepted absent fits =
  trans
    (executeExact (patchOne p w v) _ f
      (patchRunAppend reset
        (patchResidentAcceptRun p w v actual accepted absent))
      (patchAcceptQuiescent p w v end) fits)
    (patchAcceptOutput p w v end accepted)

-- Exact reset may differ in explicit trailing blank representation:
-- use the existing StandardBlankTailBisimulationExact before applying
-- the suffix, rather than assuming identical split-tape lists.


------------------------------------------------------------------------
-- §50: actual reset endpoint modulo the existing physical tape
-- quotient, then transport the complete resident accepting suffix.
-- No extra transitions or output changes for explicit blank margins.
------------------------------------------------------------------------

patchFallbackAcceptExecuteModulo : (p : SearchCode) (w v : Leaves.Word)
  (f : Leaves.Source) {h k fuel : Nat}
  {resetEnd : TM.StandardConfiguration (machine (patchOne p w v))}
  {end : TM.StandardConfiguration (machine p)} →
  Run.StandardExactRun (machine (patchOne p w v)) h
    (initial (patchOne p w v) f) resetEnd →
  BlankTail.ConfigurationBlankTailEq (patchConfig p w v (initial p f)) resetEnd →
  Run.StandardExactRun (machine p) k (initial p f) end →
  TM.state end ≡ Code.acceptingState (program p) →
  TM.transition (machine p) (TM.state end) (TM.scanned end) ≡ nothing →
  h + (k + suc zero) ≤ fuel →
  execute (patchOne p w v) fuel f ≡ readOutput p end
patchFallbackAcceptExecuteModulo p w v f {end = end}
    reset physical actual accepted absent fits
  with BlankTail.transportExactRunAcrossBlankTailEq physical
    (patchResidentAcceptRun p w v actual accepted absent)
... | finish′ , suffix , finishEq =
  trans
    (executeExact (patchOne p w v) _ f
      (patchRunAppend reset suffix)
      (quiescentBlankTail (patchOne p w v) finishEq
        (patchAcceptQuiescent p w v end)) fits)
    (trans (sym (readOutputBlankTail (patchOne p w v) finishEq))
      (patchAcceptOutput p w v end accepted))

private
  writerFinalState : (p : SearchCode) (w v : Leaves.Word) →
    (q : Fin.Fin (Code.stateCount (program (patchOne p w v)))) →
    (bs : List (Fin.Fin (Code.symbolCount (program p)))) →
    (c : TM.StandardConfiguration (machine (patchOne p w v))) →
    TM.state (BlankTail.writtenConfig (machine (patchOne p w v)) q bs c) ≡ q
  writerFinalState p w v q [] (TM.standard-configuration ls s a rs) = refl
  writerFinalState p w v q (b ∷ bs) (TM.standard-configuration ls s a rs) = refl

-- Actual fixed output ABI on the physical write/rewind construction.
-- The remaining controller proof must establish the scheduled finite
-- phase transitions, including final quiescence, as an exact run.
patchPhysicalWriterOutput : (p : SearchCode) (w v : Leaves.Word) →
  (q : Fin.Fin (Code.stateCount (program (patchOne p w v)))) →
  (c : TM.StandardConfiguration (machine (patchOne p w v))) →
  readOutput (patchOne p w v)
    (BlankTail.writeRewind (machine (patchOne p w v)) q
      (Code.acceptingState (program (patchOne p w v))) (patchWordSymbols p v) c)
    ≡ just v
patchPhysicalWriterOutput p w v q c
  rewrite BlankTail.writeRewindPhysical (machine (patchOne p w v)) q
    (Code.acceptingState (program (patchOne p w v))) (patchWordSymbols p v) c
        | writerFinalState p w v (Code.acceptingState (program (patchOne p w v)))
            (patchWordSymbols p v) c
        | Code.finEqualRefl (Code.acceptingState (program (patchOne p w v)))
        | BlankTail.writtenPrefix (machine (patchOne p w v))
            (Code.acceptingState (program (patchOne p w v))) (patchWordSymbols p v) c =
  trans (patchDecodeSame p w v _)
    (decodeWrittenWord p v (BlankTail.dropWritten (patchWordSymbols p v) (TM.right c)))


------------------------------------------------------------------------
-- §51: literal zero-index exits of the scheduled finite phase table.
-- Unlike a physical movement alone, these name the actual encoded
-- control slots and use compiledTransitionExact at that slot.
------------------------------------------------------------------------

private
  phaseWidth : Leaves.Word → Nat
  phaseWidth w = suc (L.length w)

  patchExtra : Leaves.Word → Leaves.Word → Nat
  patchExtra w v = suc (phaseWidth w + (phaseWidth w +
    (phaseWidth w + (phaseWidth v + phaseWidth v))))

  failZeroSlot : (w v : Leaves.Word) → Fin.Fin (patchExtra w v)
  failZeroSlot w v = Fin.suc
    (Mode.embedRight {m = phaseWidth w}
      {n = phaseWidth w + (phaseWidth w + (phaseWidth v + phaseWidth v))}
      (Mode.embedLeft {m = phaseWidth w}
        {n = phaseWidth w + (phaseWidth v + phaseWidth v)} Fin.zero))

  backZeroSlot : (w v : Leaves.Word) → Fin.Fin (patchExtra w v)
  backZeroSlot w v = Fin.suc
    (Mode.embedRight {m = phaseWidth w}
      {n = phaseWidth w + (phaseWidth w + (phaseWidth v + phaseWidth v))}
      (Mode.embedRight {m = phaseWidth w}
        {n = phaseWidth w + (phaseWidth v + phaseWidth v)}
        (Mode.embedRight {m = phaseWidth w}
          {n = phaseWidth v + phaseWidth v}
          (Mode.embedRight {m = phaseWidth v}
            {n = phaseWidth v} Fin.zero))))

patchFailZeroState : (p : SearchCode) (w v : Leaves.Word) →
  Fin.Fin (Code.stateCount (program (patchOne p w v)))
patchFailZeroState p w v = Mode.embedRight
  {m = Code.stateCount (program p)} {n = patchExtra w v} (failZeroSlot w v)

patchBackZeroState : (p : SearchCode) (w v : Leaves.Word) →
  Fin.Fin (Code.stateCount (program (patchOne p w v)))
patchBackZeroState p w v = Mode.embedRight
  {m = Code.stateCount (program p)} {n = patchExtra w v} (backZeroSlot w v)

patchFailZeroTransition : (p : SearchCode) (w v : Leaves.Word)
  (a : Fin.Fin (Code.symbolCount (program p))) →
  TM.transition (machine (patchOne p w v)) (patchFailZeroState p w v) a ≡
    just (TM.standard-transition
      (patchResident p w v (Code.initialState (program p))) a Local.stayPut)
patchFailZeroTransition p w v a
  rewrite patchOneTransitionExact p w v (patchFailZeroState p w v) a
        | splitRightExact {m = Code.stateCount (program p)} (failZeroSlot w v)
        | splitRightExact {m = phaseWidth w}
            (Mode.embedLeft {m = phaseWidth w}
              {n = phaseWidth w + (phaseWidth v + phaseWidth v)} Fin.zero)
        | splitLeftExact {m = phaseWidth w}
            {n = phaseWidth w + (phaseWidth v + phaseWidth v)} Fin.zero = refl

patchBackZeroTransition : (p : SearchCode) (w v : Leaves.Word)
  (a : Fin.Fin (Code.symbolCount (program p))) →
  TM.transition (machine (patchOne p w v)) (patchBackZeroState p w v) a ≡
    just (TM.standard-transition
      (Code.acceptingState (program (patchOne p w v))) a Local.stayPut)
patchBackZeroTransition p w v a
  rewrite patchOneTransitionExact p w v (patchBackZeroState p w v) a
        | splitRightExact {m = Code.stateCount (program p)} (backZeroSlot w v)
        | splitRightExact {m = phaseWidth w}
            (Mode.embedRight {m = phaseWidth w}
              {n = phaseWidth w + (phaseWidth v + phaseWidth v)}
              (Mode.embedRight {m = phaseWidth w}
                {n = phaseWidth v + phaseWidth v}
                (Mode.embedRight {m = phaseWidth v} {n = phaseWidth v} Fin.zero)))
        | splitRightExact {m = phaseWidth w}
            (Mode.embedRight {m = phaseWidth w}
              {n = phaseWidth v + phaseWidth v}
              (Mode.embedRight {m = phaseWidth v} {n = phaseWidth v} Fin.zero))
        | splitRightExact {m = phaseWidth w}
            (Mode.embedRight {m = phaseWidth v} {n = phaseWidth v} Fin.zero)
        | splitRightExact {m = phaseWidth v} {n = phaseWidth v} Fin.zero = refl

-- The actual final rewind transition preserves all physical tape
-- coordinates. These endpoints can be used as the last step of the
-- full fail and hit rewind induction, rather than assuming control.
patchFailZeroRun : (p : SearchCode) (w v : Leaves.Word)
  (c : TM.StandardConfiguration (machine p)) →
  TM.state c ≡ Code.initialState (program p) →
  Run.StandardExactRun (machine (patchOne p w v)) (suc zero)
    (TM.standard-configuration (TM.left c) (patchFailZeroState p w v)
      (TM.scanned c) (TM.right c))
    (patchConfig p w v c)
patchFailZeroRun p w v (TM.standard-configuration ls q a rs) refl
  rewrite patchFailZeroTransition p w v a =
    Run.standardRunStep refl Run.standardRunDone

patchBackZeroRun : (p : SearchCode) (w v : Leaves.Word)
  (c : TM.StandardConfiguration (machine p)) →
  Run.StandardExactRun (machine (patchOne p w v)) (suc zero)
    (TM.standard-configuration (TM.left c) (patchBackZeroState p w v)
      (TM.scanned c) (TM.right c))
    (patchAcceptConfig p w v c)
patchBackZeroRun p w v (TM.standard-configuration ls q a rs)
  rewrite patchBackZeroTransition p w v a =
    Run.standardRunStep refl Run.standardRunDone


------------------------------------------------------------------------
-- §53: finite exception fold on the actual coded patchFinite program.
-- The clock surcharge is constant per literal entry. The two remaining
-- local premises are explicitly the paid hit and preservation (including
-- mismatch reset) of the scheduled patchOne execution.
------------------------------------------------------------------------

patchHitSteps : Leaves.Word → Leaves.Word → Nat
patchHitSteps w v = suc (L.length w) + (L.length w + (suc zero +
    (suc (L.length v) + (L.length v + suc zero))))

-- Same 2|w|+2|v|+5 surcharge, expressed in actual phase order.
patchEntryCharge : Leaves.Word → Leaves.Word → Nat
patchEntryCharge w v = suc (patchHitSteps w v)

patchFoldFuel : List (Leaves.Word × Leaves.Word) → Nat → Nat
patchFoldFuel [] t = t
patchFoldFuel ((w , v) ∷ es) t =
  patchFoldFuel es t + patchEntryCharge w v

EntrySound : Leaves.Word × Leaves.Word → Set
EntrySound (w , v) = (f : Leaves.Source) →
  Binary.encodeFormulaBits f ≡ w → Leaves.Valid f v

data EntriesSound : List (Leaves.Word × Leaves.Word) → Set where
  soundNil : EntriesSound []
  soundCons : ∀ {e es} → EntrySound e → EntriesSound es →
    EntriesSound (e ∷ es)

-- Local obligations remain indexed by the actual program, input, fuel
-- and original verifier. No assumption of an arbitrary output function.
record PatchStepPaid : Set where
  field
    paidHit : (p : SearchCode) (w v : Leaves.Word)
      (f : Leaves.Source) (t : Nat) →
      Binary.encodeFormulaBits f ≡ w → Leaves.Valid f v →
      Leaves.verify f (execute (patchOne p w v)
        (t + patchEntryCharge w v) f) ≡ true
    paidPreserve : (p : SearchCode) (w v : Leaves.Word)
      (f : Leaves.Source) (t : Nat) → EntrySound (w , v) →
      Leaves.verify f (execute p t f) ≡ true →
      Leaves.verify f (execute (patchOne p w v)
        (t + patchEntryCharge w v) f) ≡ true

patchFoldPreserve : (paid : PatchStepPaid) (p : SearchCode)
  (es : List (Leaves.Word × Leaves.Word)) →
  EntriesSound es → (f : Leaves.Source) (t : Nat) →
  Leaves.verify f (execute p t f) ≡ true →
  Leaves.verify f (execute (patchFinite p es)
    (patchFoldFuel es t) f) ≡ true
patchFoldPreserve paid p [] soundNil f t good = good
patchFoldPreserve paid p ((w , v) ∷ es) (soundCons entry tail) f t good =
  PatchStepPaid.paidPreserve paid (patchFinite p es) w v f
    (patchFoldFuel es t) entry (patchFoldPreserve paid p es tail f t good)

patchFoldMember : (paid : PatchStepPaid) (p : SearchCode)
  (es : List (Leaves.Word × Leaves.Word)) →
  EntriesSound es → (f : Leaves.Source) (v : Leaves.Word) (t : Nat) →
  Leaves.Valid f v →
  Canonical.Member (Binary.encodeFormulaBits f , v) es →
  Leaves.verify f (execute (patchFinite p es)
    (patchFoldFuel es t) f) ≡ true
patchFoldMember paid p _ (soundCons entry tail) f v t good Canonical.here =
  PatchStepPaid.paidHit paid _ (Binary.encodeFormulaBits f) v f _ refl good
patchFoldMember paid p ((w , u) ∷ es) (soundCons entry tail) f v t good
  (Canonical.there h) =
  PatchStepPaid.paidPreserve paid (patchFinite p es) w u f
    (patchFoldFuel es t) entry (patchFoldMember paid p es tail f v t good h)


-- Soundness of the *actual* enumerated table, not an assumed table
-- of successful semantic outputs. First recover its original key.
verifiedExceptionKey : (w u v : Leaves.Word) →
  verifiedException w ≡ just (u , v) → u ≡ w
verifiedExceptionKey w u v eq
  with Strict.strictDecodeCookFormulaBits w
... | nothing with eq
...   | ()
verifiedExceptionKey w u v eq | just f with decideSat f
... | no bad with eq
...   | ()
verifiedExceptionKey w u v eq | just f | yes sat
  with K.cookSatisfiableToCompact f sat
... | z , proof with Leaves.check f z
...   | no bad with eq
...     | ()
verifiedExceptionKey w u v eq | just f | yes sat | z , proof | yes good
  with eq
... | refl = refl

verifiedExceptionSourceValid : (f : Leaves.Source) (v : Leaves.Word) →
  verifiedException (Binary.encodeFormulaBits f) ≡
    just (Binary.encodeFormulaBits f , v) → Leaves.Valid f v
verifiedExceptionSourceValid f v eq
  rewrite Strict.strictCookFormulaRoundTrip f
  with decideSat f
... | no bad with eq
...   | ()
verifiedExceptionSourceValid f v eq | yes sat
  with K.cookSatisfiableToCompact f sat
... | z , proof with Leaves.check f z
...   | no bad with eq
...     | ()
verifiedExceptionSourceValid f v eq | yes sat | z , proof | yes good
  with eq
... | refl = good

verifiedExceptionEntrySound : (w u v : Leaves.Word) →
  verifiedException w ≡ just (u , v) → EntrySound (u , v)
verifiedExceptionEntrySound w u v eq f key
  with verifiedExceptionKey w u v eq
... | refl with key
...   | refl = verifiedExceptionSourceValid f v eq

verifiedExceptionsSound : (ws : List Leaves.Word) →
  EntriesSound (verifiedExceptions ws)
verifiedExceptionsSound [] = soundNil
verifiedExceptionsSound (w ∷ ws) with verifiedException w in eq
... | nothing = verifiedExceptionsSound ws
... | just (u , v) =
  soundCons (verifiedExceptionEntrySound w u v eq)
    (verifiedExceptionsSound ws)

finiteExceptionEntriesSound : (n : Nat) →
  EntriesSound (finiteExceptionEntries n)
finiteExceptionEntriesSound zero = soundNil
finiteExceptionEntriesSound (suc n) = verifiedExceptionsSound (wordsAtMost n)

-- With the local scheduled patch receipts, the ACTUAL generated
-- finite exception code covers every original inhabited short word.
patchSmallVerified : (paid : PatchStepPaid) (p : SearchCode)
  (n t : Nat) (f : Leaves.Source) →
  Leaves.grade f ≤ n → Cook.Satisfiable f →
  Leaves.verify f (execute (patchSmall p (suc n))
    (patchFoldFuel (finiteExceptionEntries (suc n)) t) f) ≡ true
patchSmallVerified paid p n t f fits sat
  with finiteExceptionEntriesComplete n f fits sat
... | v , good , member =
  patchFoldMember paid p (finiteExceptionEntries (suc n))
    (finiteExceptionEntriesSound (suc n)) f v t good member


------------------------------------------------------------------------
-- §54: actual rewind transitions use bounded predecessor slots, not
-- a Nat jump followed by a checked cast. The zero exits are unchanged.
------------------------------------------------------------------------
private
  failSlotAt : (w v : Leaves.Word) → Fin.Fin (phaseWidth w) →
    Fin.Fin (patchExtra w v)
  failSlotAt w v i = Fin.suc
    (Mode.embedRight {m = phaseWidth w}
      {n = phaseWidth w + (phaseWidth w + (phaseWidth v + phaseWidth v))}
      (Mode.embedLeft {m = phaseWidth w}
        {n = phaseWidth w + (phaseWidth v + phaseWidth v)} i))

  backSlotAt : (w v : Leaves.Word) → Fin.Fin (phaseWidth v) →
    Fin.Fin (patchExtra w v)
  backSlotAt w v i = Fin.suc
    (Mode.embedRight {m = phaseWidth w}
      {n = phaseWidth w + (phaseWidth w + (phaseWidth v + phaseWidth v))}
      (Mode.embedRight {m = phaseWidth w}
        {n = phaseWidth w + (phaseWidth v + phaseWidth v)}
        (Mode.embedRight {m = phaseWidth w}
          {n = phaseWidth v + phaseWidth v}
          (Mode.embedRight {m = phaseWidth v}
            {n = phaseWidth v} i))))

patchFailStateAt : (p : SearchCode) (w v : Leaves.Word) →
  Fin.Fin (phaseWidth w) → Fin.Fin (Code.stateCount (program (patchOne p w v)))
patchFailStateAt p w v i = Mode.embedRight
  {m = Code.stateCount (program p)} {n = patchExtra w v} (failSlotAt w v i)

patchBackStateAt : (p : SearchCode) (w v : Leaves.Word) →
  Fin.Fin (phaseWidth v) → Fin.Fin (Code.stateCount (program (patchOne p w v)))
patchBackStateAt p w v i = Mode.embedRight
  {m = Code.stateCount (program p)} {n = patchExtra w v} (backSlotAt w v i)

patchFailPredTransition : (p : SearchCode) (w v : Leaves.Word)
  (i : Fin.Fin (L.length w)) (a : Fin.Fin (Code.symbolCount (program p))) →
  TM.transition (machine (patchOne p w v)) (patchFailStateAt p w v (Fin.suc i)) a ≡
    just (TM.standard-transition (patchFailStateAt p w v (weakenPhase i))
      a Local.moveLeft)
patchFailPredTransition p w v i a
  rewrite patchOneTransitionExact p w v (patchFailStateAt p w v (Fin.suc i)) a
        | splitRightExact {m = Code.stateCount (program p)} (failSlotAt w v (Fin.suc i))
        | splitRightExact {m = phaseWidth w}
            (Mode.embedLeft {m = phaseWidth w}
              {n = phaseWidth w + (phaseWidth v + phaseWidth v)} (Fin.suc i))
        | splitLeftExact {m = phaseWidth w}
            {n = phaseWidth w + (phaseWidth v + phaseWidth v)} (Fin.suc i) = refl

patchBackPredTransition : (p : SearchCode) (w v : Leaves.Word)
  (i : Fin.Fin (L.length v)) (a : Fin.Fin (Code.symbolCount (program p))) →
  TM.transition (machine (patchOne p w v)) (patchBackStateAt p w v (Fin.suc i)) a ≡
    just (TM.standard-transition (patchBackStateAt p w v (weakenPhase i))
      a Local.moveLeft)
patchBackPredTransition p w v i a
  rewrite patchOneTransitionExact p w v (patchBackStateAt p w v (Fin.suc i)) a
        | splitRightExact {m = Code.stateCount (program p)} (backSlotAt w v (Fin.suc i))
        | splitRightExact {m = phaseWidth w}
            (Mode.embedRight {m = phaseWidth w}
              {n = phaseWidth w + (phaseWidth v + phaseWidth v)}
              (Mode.embedRight {m = phaseWidth w}
                {n = phaseWidth v + phaseWidth v}
                (Mode.embedRight {m = phaseWidth v} {n = phaseWidth v} (Fin.suc i))))
        | splitRightExact {m = phaseWidth w}
            (Mode.embedRight {m = phaseWidth w}
              {n = phaseWidth v + phaseWidth v}
              (Mode.embedRight {m = phaseWidth v} {n = phaseWidth v} (Fin.suc i)))
        | splitRightExact {m = phaseWidth w}
            (Mode.embedRight {m = phaseWidth v} {n = phaseWidth v} (Fin.suc i))
        | splitRightExact {m = phaseWidth v} {n = phaseWidth v} (Fin.suc i) = refl


-- The literal scheduled rewind run, by natural index with a finite
-- slot witness. This avoids recursion on a nonstructural weakened Fin.
private
  weakenPhaseIndex : ∀ {n : Nat} (i : Fin.Fin n) →
    Fin.toℕ (weakenPhase i) ≡ Fin.toℕ i
  weakenPhaseIndex {zero} ()
  weakenPhaseIndex {suc n} Fin.zero = refl
  weakenPhaseIndex {suc n} (Fin.suc i) = cong suc (weakenPhaseIndex i)

  phaseConfig : ∀ {State Symbol : Set}
    {m : TM.StandardSingleTapeMachine State Symbol} →
    State → TM.StandardConfiguration m → TM.StandardConfiguration m
  phaseConfig q c = TM.standard-configuration
    (TM.left c) q (TM.scanned c) (TM.right c)

  phaseLeft : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) →
    State → TM.StandardConfiguration m → TM.StandardConfiguration m
  phaseLeft m q c = TM.standardApplyTransition m c
    (TM.standard-transition q (TM.scanned c) Local.moveLeft)

  phaseRewindEnd : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q : State) →
    Nat → TM.StandardConfiguration m → TM.StandardConfiguration m
  phaseRewindEnd m q zero c = phaseConfig q c
  phaseRewindEnd m q (suc k) c = phaseRewindEnd m q k (phaseLeft m q c)

  phaseLeftRestate : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q r : State)
    (c : TM.StandardConfiguration m) →
    phaseLeft m q (phaseConfig r c) ≡ phaseLeft m q c
  phaseLeftRestate m q r (TM.standard-configuration [] s a rs) = refl
  phaseLeftRestate m q r (TM.standard-configuration (l ∷ ls) s a rs) = refl

  phaseRewindRestate : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q r : State)
    (k : Nat) (c : TM.StandardConfiguration m) →
    phaseRewindEnd m q k (phaseConfig r c) ≡ phaseRewindEnd m q k c
  phaseRewindRestate m q r zero c = refl
  phaseRewindRestate m q r (suc k) c
    rewrite phaseLeftRestate m q r c = refl

  phaseLeftTarget : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q r : State)
    (c : TM.StandardConfiguration m) →
    phaseConfig q (phaseLeft m r c) ≡ phaseLeft m q c
  phaseLeftTarget m q r (TM.standard-configuration [] s a rs) = refl
  phaseLeftTarget m q r (TM.standard-configuration (l ∷ ls) s a rs) = refl

  phaseRewindTarget : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q r : State)
    (k : Nat) (c : TM.StandardConfiguration m) →
    phaseRewindEnd m q k (phaseLeft m r c) ≡
      phaseRewindEnd m q k (phaseLeft m q c)
  phaseRewindTarget m q r k c =
    trans (sym (phaseRewindRestate m q q k (phaseLeft m r c)))
      (cong (phaseRewindEnd m q k) (phaseLeftTarget m q r c))

  scheduledRewind : ∀ {State Symbol : Set} {n : Nat}
    (m : TM.StandardSingleTapeMachine State Symbol)
    (slot : Fin.Fin (suc n) → State) →
    (∀ (i : Fin.Fin n) a →
      TM.transition m (slot (Fin.suc i)) a ≡
      just (TM.standard-transition (slot (weakenPhase i)) a Local.moveLeft)) →
    (k : Nat) (i : Fin.Fin (suc n)) → Fin.toℕ i ≡ k →
    (c : TM.StandardConfiguration m) →
    Run.StandardExactRun m k (phaseConfig (slot i) c)
      (phaseRewindEnd m (slot Fin.zero) k c)
  scheduledRewind m slot pred zero Fin.zero eq c = Run.standardRunDone
  scheduledRewind m slot pred zero (Fin.suc i) () c
  scheduledRewind m slot pred (suc k) Fin.zero () c
  scheduledRewind m slot pred (suc k) (Fin.suc i) eq c =
    Run.standardRunStep edge
      (subst (λ end → Run.StandardExactRun m k
        (phaseConfig (slot (weakenPhase i)) next) end)
        (phaseRewindTarget m (slot Fin.zero) (slot (weakenPhase i)) k c)
        (scheduledRewind m slot pred k (weakenPhase i)
          (trans (weakenPhaseIndex i) (sucInjective eq)) next))
    where
      sucInjective : ∀ {a b : Nat} → suc a ≡ suc b → a ≡ b
      sucInjective refl = refl
      next = phaseLeft m (slot (weakenPhase i)) c
      edge : TM.standardNext m (phaseConfig (slot (Fin.suc i)) c) ≡
        just (phaseConfig (slot (weakenPhase i)) next)
      edge rewrite pred i (TM.scanned c)
                 | phaseLeftRestate m (slot (weakenPhase i)) (slot (Fin.suc i)) c
                 | phaseLeftTarget m (slot (weakenPhase i)) (slot (weakenPhase i)) c = refl

patchFailRewindRun : (p : SearchCode) (w v : Leaves.Word)
  (i : Fin.Fin (phaseWidth w))
  (c : TM.StandardConfiguration (machine (patchOne p w v))) →
  Run.StandardExactRun (machine (patchOne p w v)) (Fin.toℕ i)
    (phaseConfig (patchFailStateAt p w v i) c)
    (phaseRewindEnd (machine (patchOne p w v))
      (patchFailStateAt p w v Fin.zero) (Fin.toℕ i) c)
patchFailRewindRun p w v i c =
  scheduledRewind (machine (patchOne p w v)) (patchFailStateAt p w v)
    (patchFailPredTransition p w v) (Fin.toℕ i) i refl c

patchBackRewindRun : (p : SearchCode) (w v : Leaves.Word)
  (i : Fin.Fin (phaseWidth v))
  (c : TM.StandardConfiguration (machine (patchOne p w v))) →
  Run.StandardExactRun (machine (patchOne p w v)) (Fin.toℕ i)
    (phaseConfig (patchBackStateAt p w v i) c)
    (phaseRewindEnd (machine (patchOne p w v))
      (patchBackStateAt p w v Fin.zero) (Fin.toℕ i) c)
patchBackRewindRun p w v i c =
  scheduledRewind (machine (patchOne p w v)) (patchBackStateAt p w v)
    (patchBackPredTransition p w v) (Fin.toℕ i) i refl c


------------------------------------------------------------------------
-- §55: literal check/hit/write transitions on the bounded word cursor.
------------------------------------------------------------------------

private
  phaseBit : ∀ {n} → WordPhase n → Maybe Bool
  phaseBit wordEnd = nothing
  phaseBit (wordBit b j) = just b

  phaseBitExact : (w : Leaves.Word) (i : Fin.Fin (phaseWidth w)) →
    phaseBit (readWordPhase w i) ≡ bitAt w (Fin.toℕ i)
  phaseBitExact [] Fin.zero = refl
  phaseBitExact [] (Fin.suc ())
  phaseBitExact (b ∷ bs) Fin.zero = refl
  phaseBitExact (b ∷ bs) (Fin.suc i) with readWordPhase bs i | phaseBitExact bs i
  ... | wordEnd | eq = eq
  ... | wordBit c j | eq = eq

  lastWordPhaseIndex : (w : Leaves.Word) →
    Fin.toℕ (lastWordPhase w) ≡ L.length w
  lastWordPhaseIndex [] = refl
  lastWordPhaseIndex (b ∷ bs) = cong suc (lastWordPhaseIndex bs)

patchCheckStateAt patchHitStateAt : (p : SearchCode) (w v : Leaves.Word) →
  Fin.Fin (phaseWidth w) → Fin.Fin (Code.stateCount (program (patchOne p w v)))
patchCheckStateAt p w v i = Mode.embedRight
  {m = Code.stateCount (program p)} {n = patchExtra w v}
  (checkIndex {L.length w} {L.length v} i)
patchHitStateAt p w v i = Mode.embedRight
  {m = Code.stateCount (program p)} {n = patchExtra w v}
  (hitIndex {L.length w} {L.length v} i)

patchWriteStateAt : (p : SearchCode) (w v : Leaves.Word) →
  Fin.Fin (phaseWidth v) → Fin.Fin (Code.stateCount (program (patchOne p w v)))
patchWriteStateAt p w v i = Mode.embedRight
  {m = Code.stateCount (program p)} {n = patchExtra w v}
  (writeIndex {L.length w} {L.length v} i)

private
  patchSymbol : (p : SearchCode) → Bool → Fin.Fin (Code.symbolCount (program p))
  patchSymbol p false = zeroBit p
  patchSymbol p true = oneBit p

  checkSlotSpec : (p : SearchCode) (w v : Leaves.Word)
    (i : Fin.Fin (phaseWidth w)) (a : Fin.Fin (Code.symbolCount (program p))) →
    Maybe (TM.StandardTransition
      (Fin.Fin (Code.stateCount (program (patchOne p w v))))
      (Fin.Fin (Code.symbolCount (program p))))
  checkSlotSpec p w v i a with readWordPhase w i
  ... | wordEnd with Code.finEqual a (Code.blank (program p))
  ...   | true = just (TM.standard-transition (patchHitStateAt p w v i) a Local.stayPut)
  ...   | false = just (TM.standard-transition (patchFailStateAt p w v i) a Local.stayPut)
  checkSlotSpec p w v i a | wordBit b j with Code.finEqual a (patchSymbol p b)
  ... | true = just (TM.standard-transition (patchCheckStateAt p w v j) a Local.moveRight)
  ... | false = just (TM.standard-transition (patchFailStateAt p w v i) a Local.stayPut)

  writeSlotSpec : (p : SearchCode) (w v : Leaves.Word)
    (i : Fin.Fin (phaseWidth v)) →
    Maybe (TM.StandardTransition
      (Fin.Fin (Code.stateCount (program (patchOne p w v))))
      (Fin.Fin (Code.symbolCount (program p))))
  writeSlotSpec p w v i with readWordPhase v i
  ... | wordEnd = just (TM.standard-transition
    (patchBackStateAt p w v (lastWordPhase v)) (Code.blank (program p)) Local.stayPut)
  ... | wordBit b j = just (TM.standard-transition
    (patchWriteStateAt p w v j) (patchSymbol p b) Local.moveRight)

patchCheckTransition : (p : SearchCode) (w v : Leaves.Word)
  (i : Fin.Fin (phaseWidth w)) (a : Fin.Fin (Code.symbolCount (program p))) →
  TM.transition (machine (patchOne p w v)) (patchCheckStateAt p w v i) a ≡
    checkSlotSpec p w v i a
patchCheckTransition p w v i a
  rewrite patchOneTransitionExact p w v (patchCheckStateAt p w v i) a
        | splitRightExact {m = Code.stateCount (program p)}
            (checkIndex {L.length w} {L.length v} i)
        | splitLeftExact {m = phaseWidth w}
            {n = phaseWidth w + (phaseWidth w + (phaseWidth v + phaseWidth v))} i = refl

patchHitPredTransition : (p : SearchCode) (w v : Leaves.Word)
  (i : Fin.Fin (L.length w)) (a : Fin.Fin (Code.symbolCount (program p))) →
  TM.transition (machine (patchOne p w v)) (patchHitStateAt p w v (Fin.suc i)) a ≡
    just (TM.standard-transition (patchHitStateAt p w v (weakenPhase i))
      a Local.moveLeft)
patchHitPredTransition p w v i a
  rewrite patchOneTransitionExact p w v (patchHitStateAt p w v (Fin.suc i)) a
        | splitRightExact {m = Code.stateCount (program p)}
            (hitIndex {L.length w} {L.length v} (Fin.suc i))
        | splitRightExact {m = phaseWidth w}
            (Mode.embedRight {m = phaseWidth w}
              {n = phaseWidth w + (phaseWidth v + phaseWidth v)}
              (Mode.embedLeft {m = phaseWidth w}
                {n = phaseWidth v + phaseWidth v} (Fin.suc i)))
        | splitRightExact {m = phaseWidth w}
            (Mode.embedLeft {m = phaseWidth w}
              {n = phaseWidth v + phaseWidth v} (Fin.suc i))
        | splitLeftExact {m = phaseWidth w} {n = phaseWidth v + phaseWidth v} (Fin.suc i) = refl

patchHitZeroTransition : (p : SearchCode) (w v : Leaves.Word)
  (a : Fin.Fin (Code.symbolCount (program p))) →
  TM.transition (machine (patchOne p w v)) (patchHitStateAt p w v Fin.zero) a ≡
    just (TM.standard-transition (patchWriteStateAt p w v Fin.zero) a Local.stayPut)
patchHitZeroTransition p w v a
  rewrite patchOneTransitionExact p w v (patchHitStateAt p w v Fin.zero) a
        | splitRightExact {m = Code.stateCount (program p)}
            (hitIndex {L.length w} {L.length v} Fin.zero)
        | splitRightExact {m = phaseWidth w}
            (Mode.embedRight {m = phaseWidth w}
              {n = phaseWidth w + (phaseWidth v + phaseWidth v)}
              (Mode.embedLeft {m = phaseWidth w}
                {n = phaseWidth v + phaseWidth v} Fin.zero))
        | splitRightExact {m = phaseWidth w}
            (Mode.embedLeft {m = phaseWidth w}
              {n = phaseWidth v + phaseWidth v} Fin.zero)
        | splitLeftExact {m = phaseWidth w} {n = phaseWidth v + phaseWidth v} Fin.zero = refl

patchWriteTransition : (p : SearchCode) (w v : Leaves.Word)
  (i : Fin.Fin (phaseWidth v)) (a : Fin.Fin (Code.symbolCount (program p))) →
  TM.transition (machine (patchOne p w v)) (patchWriteStateAt p w v i) a ≡
    writeSlotSpec p w v i
patchWriteTransition p w v i a
  rewrite patchOneTransitionExact p w v (patchWriteStateAt p w v i) a
        | splitRightExact {m = Code.stateCount (program p)}
            (writeIndex {L.length w} {L.length v} i)
        | splitRightExact {m = phaseWidth w}
            (Mode.embedRight {m = phaseWidth w}
              {n = phaseWidth w + (phaseWidth v + phaseWidth v)}
              (Mode.embedRight {m = phaseWidth w}
                {n = phaseWidth v + phaseWidth v}
                (Mode.embedLeft {m = phaseWidth v} {n = phaseWidth v} i)))
        | splitRightExact {m = phaseWidth w}
            (Mode.embedRight {m = phaseWidth w}
              {n = phaseWidth v + phaseWidth v}
              (Mode.embedLeft {m = phaseWidth v} {n = phaseWidth v} i))
        | splitRightExact {m = phaseWidth w}
            (Mode.embedLeft {m = phaseWidth v} {n = phaseWidth v} i)
        | splitLeftExact {m = phaseWidth v} {n = phaseWidth v} i = refl

patchHitRewindRun : (p : SearchCode) (w v : Leaves.Word)
  (i : Fin.Fin (phaseWidth w))
  (c : TM.StandardConfiguration (machine (patchOne p w v))) →
  Run.StandardExactRun (machine (patchOne p w v)) (Fin.toℕ i)
    (phaseConfig (patchHitStateAt p w v i) c)
    (phaseRewindEnd (machine (patchOne p w v))
      (patchHitStateAt p w v Fin.zero) (Fin.toℕ i) c)
patchHitRewindRun p w v i c =
  scheduledRewind (machine (patchOne p w v)) (patchHitStateAt p w v)
    (patchHitPredTransition p w v) (Fin.toℕ i) i refl c


------------------------------------------------------------------------
-- §55: structurally scheduled literal check and writer runs. A suffix
-- uses the original finite word cursor via its injective offset map.
-- No arithmetic phase jump or invented transition is used.
------------------------------------------------------------------------

private
  mapWordPhase : ∀ {n m} → (Fin.Fin (suc n) → Fin.Fin (suc m)) →
    WordPhase n → WordPhase m
  mapWordPhase e wordEnd = wordEnd
  mapWordPhase e (wordBit b j) = wordBit b (e j)

  WordSchedule : (w s : Leaves.Word) →
    (Fin.Fin (phaseWidth s) → Fin.Fin (phaseWidth w)) → Set
  WordSchedule w s e = ∀ i →
    readWordPhase w (e i) ≡ mapWordPhase e (readWordPhase s i)

  identitySchedule : (w : Leaves.Word) → WordSchedule w w (λ i → i)
  identitySchedule w i with readWordPhase w i
  ... | wordEnd = refl
  ... | wordBit b j = refl

  tailSchedule : (w s : Leaves.Word) (b : Bool)
    (e : Fin.Fin (phaseWidth (b ∷ s)) → Fin.Fin (phaseWidth w)) →
    WordSchedule w (b ∷ s) e →
    WordSchedule w s (λ i → e (Fin.suc i))
  tailSchedule w s b e schedule i with readWordPhase s i | schedule (Fin.suc i)
  ... | wordEnd | exact = exact
  ... | wordBit c j | exact = exact

  phaseRight : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) →
    State → Symbol → TM.StandardConfiguration m → TM.StandardConfiguration m
  phaseRight m q a c = TM.standardApplyTransition m c
    (TM.standard-transition q a Local.moveRight)

  phaseRightState : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q : State) (a : Symbol)
    (c : TM.StandardConfiguration m) →
    TM.state (phaseRight m q a c) ≡ q
  phaseRightState m q a (TM.standard-configuration ls s b []) = refl
  phaseRightState m q a (TM.standard-configuration ls s b (r ∷ rs)) = refl

  phaseStay : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) →
    State → Symbol → TM.StandardConfiguration m → TM.StandardConfiguration m
  phaseStay m q a c = TM.standardApplyTransition m c
    (TM.standard-transition q a Local.stayPut)

  checkEnd : (p : SearchCode) (w v s : Leaves.Word) →
    (Fin.Fin (phaseWidth s) → Fin.Fin (phaseWidth w)) →
    TM.StandardConfiguration (machine (patchOne p w v)) →
    TM.StandardConfiguration (machine (patchOne p w v))
  checkEnd p w v [] e c =
    phaseStay (machine (patchOne p w v)) (patchHitStateAt p w v (e Fin.zero))
      (TM.scanned c) c
  checkEnd p w v (b ∷ bs) e c =
    checkEnd p w v bs (λ i → e (Fin.suc i))
      (phaseRight (machine (patchOne p w v))
        (patchCheckStateAt p w v (e (Fin.suc Fin.zero))) (TM.scanned c) c)

  CheckReads : (p : SearchCode) (w v s : Leaves.Word) →
    (Fin.Fin (phaseWidth s) → Fin.Fin (phaseWidth w)) →
    TM.StandardConfiguration (machine (patchOne p w v)) → Set
  CheckReads p w v [] e c = TM.scanned c ≡ Code.blank (program p)
  CheckReads p w v (b ∷ bs) e c =
    (TM.scanned c ≡ patchSymbol p b) ×
    CheckReads p w v bs (λ i → e (Fin.suc i))
      (phaseRight (machine (patchOne p w v))
        (patchCheckStateAt p w v (e (Fin.suc Fin.zero))) (TM.scanned c) c)

  scheduledCheck : (p : SearchCode) (w v s : Leaves.Word)
    (e : Fin.Fin (phaseWidth s) → Fin.Fin (phaseWidth w))
    (c : TM.StandardConfiguration (machine (patchOne p w v))) →
    WordSchedule w s e →
    TM.state c ≡ patchCheckStateAt p w v (e Fin.zero) →
    CheckReads p w v s e c →
    Run.StandardExactRun (machine (patchOne p w v)) (suc (L.length s))
      c (checkEnd p w v s e c)
  scheduledCheck p w v [] e c schedule state read =
    Run.standardRunStep edge Run.standardRunDone
    where
      edge : TM.standardNext (machine (patchOne p w v)) c ≡
        just (checkEnd p w v [] e c)
      edge rewrite state | patchCheckTransition p w v (e Fin.zero) (TM.scanned c)
        | schedule Fin.zero | read | Code.finEqualRefl (Code.blank (program p)) = refl
  scheduledCheck p w v (b ∷ bs) e c schedule state (read , rest) =
    Run.standardRunStep edge
      (scheduledCheck p w v bs (λ i → e (Fin.suc i)) next
        (tailSchedule w bs b e schedule)
        (phaseRightState (machine (patchOne p w v))
          (patchCheckStateAt p w v (e (Fin.suc Fin.zero))) (TM.scanned c) c) rest)
    where
      next = phaseRight (machine (patchOne p w v))
        (patchCheckStateAt p w v (e (Fin.suc Fin.zero))) (TM.scanned c) c
      edge : TM.standardNext (machine (patchOne p w v)) c ≡ just next
      edge rewrite state | patchCheckTransition p w v (e Fin.zero) (TM.scanned c)
        | schedule Fin.zero | read | Code.finEqualRefl (patchSymbol p b) = refl

  writerEnd : (p : SearchCode) (w v s : Leaves.Word) →
    (Fin.Fin (phaseWidth s) → Fin.Fin (phaseWidth v)) →
    TM.StandardConfiguration (machine (patchOne p w v)) →
    TM.StandardConfiguration (machine (patchOne p w v))
  writerEnd p w v [] e c =
    phaseStay (machine (patchOne p w v))
      (patchBackStateAt p w v (lastWordPhase v)) (Code.blank (program p)) c
  writerEnd p w v (b ∷ bs) e c =
    writerEnd p w v bs (λ i → e (Fin.suc i))
      (phaseRight (machine (patchOne p w v))
        (patchWriteStateAt p w v (e (Fin.suc Fin.zero))) (patchSymbol p b) c)

  scheduledWriter : (p : SearchCode) (w v s : Leaves.Word)
    (e : Fin.Fin (phaseWidth s) → Fin.Fin (phaseWidth v))
    (c : TM.StandardConfiguration (machine (patchOne p w v))) →
    WordSchedule v s e →
    TM.state c ≡ patchWriteStateAt p w v (e Fin.zero) →
    Run.StandardExactRun (machine (patchOne p w v)) (suc (L.length s))
      c (writerEnd p w v s e c)
  scheduledWriter p w v [] e c schedule state =
    Run.standardRunStep edge Run.standardRunDone
    where
      edge : TM.standardNext (machine (patchOne p w v)) c ≡
        just (writerEnd p w v [] e c)
      edge rewrite state | patchWriteTransition p w v (e Fin.zero) (TM.scanned c)
        | schedule Fin.zero = refl
  scheduledWriter p w v (b ∷ bs) e c schedule state =
    Run.standardRunStep edge
      (scheduledWriter p w v bs (λ i → e (Fin.suc i)) next
        (tailSchedule v bs b e schedule)
        (phaseRightState (machine (patchOne p w v))
          (patchWriteStateAt p w v (e (Fin.suc Fin.zero))) (patchSymbol p b) c))
    where
      next = phaseRight (machine (patchOne p w v))
        (patchWriteStateAt p w v (e (Fin.suc Fin.zero))) (patchSymbol p b) c
      edge : TM.standardNext (machine (patchOne p w v)) c ≡ just next
      edge rewrite state | patchWriteTransition p w v (e Fin.zero) (TM.scanned c)
        | schedule Fin.zero = refl

patchCheckFullRun : (p : SearchCode) (w v : Leaves.Word)
  (c : TM.StandardConfiguration (machine (patchOne p w v))) →
  TM.state c ≡ patchCheckStateAt p w v Fin.zero →
  CheckReads p w v w (λ i → i) c →
  Run.StandardExactRun (machine (patchOne p w v)) (suc (L.length w))
    c (checkEnd p w v w (λ i → i) c)
patchCheckFullRun p w v c state reads =
  scheduledCheck p w v w (λ i → i) c (identitySchedule w) state reads

patchWriterFullRun : (p : SearchCode) (w v : Leaves.Word)
  (c : TM.StandardConfiguration (machine (patchOne p w v))) →
  TM.state c ≡ patchWriteStateAt p w v Fin.zero →
  Run.StandardExactRun (machine (patchOne p w v)) (suc (L.length v))
    c (writerEnd p w v v (λ i → i) c)
patchWriterFullRun p w v c state =
  scheduledWriter p w v v (λ i → i) c (identitySchedule v) state


------------------------------------------------------------------------
-- §56: connect the actual scheduled writer to the physical output ABI.
-- All equalities below are on the same split-tape machine.
------------------------------------------------------------------------
private
  phaseConfigAt : ∀ {State Symbol : Set}
    {m : TM.StandardSingleTapeMachine State Symbol} (q : State)
    (c : TM.StandardConfiguration m) →
    TM.state c ≡ q → phaseConfig q c ≡ c
  phaseConfigAt q (TM.standard-configuration ls s a rs) refl = refl

  phaseConfigState : ∀ {State Symbol : Set}
    {m : TM.StandardSingleTapeMachine State Symbol} (q : State)
    (c : TM.StandardConfiguration m) → TM.state (phaseConfig q c) ≡ q
  phaseConfigState q (TM.standard-configuration ls s a rs) = refl

  phaseStayState : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q : State) (a : Symbol)
    (c : TM.StandardConfiguration m) → TM.state (phaseStay m q a c) ≡ q
  phaseStayState m q a (TM.standard-configuration ls s b rs) = refl

  phaseRewindState : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q : State)
    (k : Nat) (c : TM.StandardConfiguration m) →
    TM.state (phaseRewindEnd m q k c) ≡ q
  phaseRewindState m q zero c = phaseConfigState q c
  phaseRewindState m q (suc k) c = phaseRewindState m q k (phaseLeft m q c)

  rewindLeftNext : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q : State)
    (k : Nat) (c : TM.StandardConfiguration m) →
    BlankTail.rewindLeft m q k (BlankTail.readOnlyLeft m q c) ≡
      BlankTail.readOnlyLeft m q (BlankTail.rewindLeft m q k c)
  rewindLeftNext m q zero (TM.standard-configuration [] s a rs) = refl
  rewindLeftNext m q zero (TM.standard-configuration (l ∷ ls) s a rs) = refl
  rewindLeftNext m q (suc k) c
    rewrite rewindLeftNext m q k c = refl

  phaseRewindPhysical : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q : State)
    (k : Nat) (c : TM.StandardConfiguration m) →
    phaseRewindEnd m q k c ≡ BlankTail.rewindLeft m q k c
  phaseRewindPhysical m q zero (TM.standard-configuration ls s a rs) = refl
  phaseRewindPhysical m q (suc k) c =
    trans (phaseRewindPhysical m q k (phaseLeft m q c))
      (rewindLeftNext m q k c)

  writerEndState : (p : SearchCode) (w v s : Leaves.Word)
    (e : Fin.Fin (phaseWidth s) → Fin.Fin (phaseWidth v))
    (c : TM.StandardConfiguration (machine (patchOne p w v))) →
    TM.state (writerEnd p w v s e c) ≡
      patchBackStateAt p w v (lastWordPhase v)
  writerEndState p w v [] e c = phaseStayState _ _ _ c
  writerEndState p w v (b ∷ bs) e c =
    writerEndState p w v bs (λ i → e (Fin.suc i))
      (phaseRight (machine (patchOne p w v))
        (patchWriteStateAt p w v (e (Fin.suc Fin.zero))) (patchSymbol p b) c)

  writtenCons : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q r : State)
    (a : Symbol) (bs : List Symbol) (c : TM.StandardConfiguration m) →
    BlankTail.readOnlyLeft m q (BlankTail.writtenConfig m q bs
      (phaseRight m r a c)) ≡ BlankTail.writtenConfig m q (a ∷ bs) c
  writtenCons m q r a [] (TM.standard-configuration ls s b []) = refl
  writtenCons m q r a [] (TM.standard-configuration ls s b (x ∷ xs)) = refl
  writtenCons m q r a (b ∷ bs) (TM.standard-configuration ls s c []) = refl
  writtenCons m q r a (b ∷ bs) (TM.standard-configuration ls s c (x ∷ xs)) = refl

  phaseSymbolsCons : (p : SearchCode) (b : Bool) (bs : Leaves.Word) →
    patchWordSymbols p (b ∷ bs) ≡ patchSymbol p b ∷ patchWordSymbols p bs
  phaseSymbolsCons p false bs = refl
  phaseSymbolsCons p true bs = refl

  writerPhysical : (p : SearchCode) (w v s : Leaves.Word)
    (e : Fin.Fin (phaseWidth s) → Fin.Fin (phaseWidth v))
    (q : Fin.Fin (Code.stateCount (program (patchOne p w v))))
    (c : TM.StandardConfiguration (machine (patchOne p w v))) →
    BlankTail.rewindLeft (machine (patchOne p w v)) q (L.length s)
      (writerEnd p w v s e c) ≡
    BlankTail.writtenConfig (machine (patchOne p w v)) q (patchWordSymbols p s) c
  writerPhysical p w v [] e q (TM.standard-configuration ls s a rs) = refl
  writerPhysical p w v (b ∷ bs) e q c
    rewrite writerPhysical p w v bs (λ i → e (Fin.suc i)) q
      (phaseRight (machine (patchOne p w v))
        (patchWriteStateAt p w v (e (Fin.suc Fin.zero))) (patchSymbol p b) c)
      | phaseSymbolsCons p b bs =
    writtenCons (machine (patchOne p w v)) q
      (patchWriteStateAt p w v (e (Fin.suc Fin.zero))) (patchSymbol p b)
      (patchWordSymbols p bs) c

  phaseRewindRetarget : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q r : State)
    (k : Nat) (c : TM.StandardConfiguration m) →
    phaseConfig q (phaseRewindEnd m r k c) ≡ phaseRewindEnd m q k c
  phaseRewindRetarget m q r zero (TM.standard-configuration ls s a rs) = refl
  phaseRewindRetarget m q r (suc k) c =
    trans (phaseRewindRetarget m q r k (phaseLeft m r c))
      (phaseRewindTarget m q r k c)

  phaseStayRead : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q : State)
    (c : TM.StandardConfiguration m) →
    phaseStay m q (TM.scanned c) c ≡ phaseConfig q c
  phaseStayRead m q (TM.standard-configuration ls s a rs) = refl

-- The writer, actual output rewind and accepting link are now one run.
patchWriterAcceptRun : (p : SearchCode) (w v : Leaves.Word)
  (c : TM.StandardConfiguration (machine (patchOne p w v))) →
  TM.state c ≡ patchWriteStateAt p w v Fin.zero →
  Run.StandardExactRun (machine (patchOne p w v))
    (suc (L.length v) + (L.length v + suc zero)) c
    (BlankTail.writtenConfig (machine (patchOne p w v))
      (Code.acceptingState (program (patchOne p w v))) (patchWordSymbols p v) c)
patchWriterAcceptRun p w v c state =
  patchRunAppend (patchWriterFullRun p w v c state)
    (subst (λ endpoint → Run.StandardExactRun m (L.length v + suc zero) middle endpoint)
      physical (patchRunAppend rewind acceptRun))
  where
    m = machine (patchOne p w v)
    accepting = Code.acceptingState (program (patchOne p w v))
    middle = writerEnd p w v v (λ i → i) c
    backZero = patchBackStateAt p w v Fin.zero
    backEnd = phaseRewindEnd m backZero (L.length v) middle
    finish = phaseConfig accepting backEnd
    rewind : Run.StandardExactRun m (L.length v) middle backEnd
    rewind rewrite sym (lastWordPhaseIndex v) =
      subst (λ start → Run.StandardExactRun m (Fin.toℕ (lastWordPhase v)) start
        (phaseRewindEnd m backZero (Fin.toℕ (lastWordPhase v)) middle))
        (phaseConfigAt (patchBackStateAt p w v (lastWordPhase v)) middle
          (writerEndState p w v v (λ i → i) c))
        (patchBackRewindRun p w v (lastWordPhase v) middle)
    acceptEdge : TM.standardNext m backEnd ≡ just finish
    acceptEdge rewrite phaseRewindState m backZero (L.length v) middle
      | patchBackZeroTransition p w v (TM.scanned backEnd)
      | phaseStayRead m accepting backEnd = refl
    acceptRun : Run.StandardExactRun m (suc zero) backEnd finish
    acceptRun = Run.standardRunStep acceptEdge Run.standardRunDone
    physical : finish ≡ BlankTail.writtenConfig m accepting (patchWordSymbols p v) c
    physical =
      trans (phaseRewindRetarget m accepting backZero (L.length v) middle)
        (trans (phaseRewindPhysical m accepting (L.length v) middle)
          (writerPhysical p w v v (λ i → i) accepting c))

patchWriterAcceptReadout : (p : SearchCode) (w v : Leaves.Word)
  (c : TM.StandardConfiguration (machine (patchOne p w v))) →
  readOutput (patchOne p w v)
    (BlankTail.writtenConfig (machine (patchOne p w v))
      (Code.acceptingState (program (patchOne p w v))) (patchWordSymbols p v) c)
    ≡ just v
patchWriterAcceptReadout p w v c =
  trans (sym (cong (readOutput (patchOne p w v))
    (BlankTail.writeRewindPhysical (machine (patchOne p w v))
      (patchWriteStateAt p w v Fin.zero)
      (Code.acceptingState (program (patchOne p w v))) (patchWordSymbols p v) c)))
    (patchPhysicalWriterOutput p w v (patchWriteStateAt p w v Fin.zero) c)


------------------------------------------------------------------------
-- §56: successful check/rewind/writer/rewind/accept composition.
------------------------------------------------------------------------
private
  checkEndState : (p : SearchCode) (w v s : Leaves.Word)
    (e : Fin.Fin (phaseWidth s) → Fin.Fin (phaseWidth w))
    (c : TM.StandardConfiguration (machine (patchOne p w v))) →
    TM.state (checkEnd p w v s e c) ≡ patchHitStateAt p w v (e (lastWordPhase s))
  checkEndState p w v [] e c = phaseStayState _ _ _ c
  checkEndState p w v (b ∷ bs) e c =
    checkEndState p w v bs (λ i → e (Fin.suc i))
      (phaseRight (machine (patchOne p w v))
        (patchCheckStateAt p w v (e (Fin.suc Fin.zero))) (TM.scanned c) c)

  patchWordTape : (p : SearchCode) (w v : Leaves.Word) →
    Fin.Fin (Code.stateCount (program (patchOne p w v))) →
    List (Fin.Fin (Code.symbolCount (program p))) → Leaves.Word →
    TM.StandardConfiguration (machine (patchOne p w v))
  patchWordTape p w v q ls [] =
    TM.standard-configuration ls q (Code.blank (program p)) []
  patchWordTape p w v q ls (b ∷ bs) =
    TM.standard-configuration ls q (patchSymbol p b) (patchWordSymbols p bs)

  wordTapeAdvance : (p : SearchCode) (w v : Leaves.Word)
    (q r : Fin.Fin (Code.stateCount (program (patchOne p w v))))
    (ls : List (Fin.Fin (Code.symbolCount (program p)))) (b : Bool) (s : Leaves.Word) →
    phaseRight (machine (patchOne p w v)) r (patchSymbol p b)
      (patchWordTape p w v q ls (b ∷ s)) ≡
    patchWordTape p w v r (patchSymbol p b ∷ ls) s
  wordTapeAdvance p w v q r ls b [] = refl
  wordTapeAdvance p w v q r ls b (false ∷ s) = refl
  wordTapeAdvance p w v q r ls b (true ∷ s) = refl

  wordTapeReads : (p : SearchCode) (w v s : Leaves.Word)
    (e : Fin.Fin (phaseWidth s) → Fin.Fin (phaseWidth w))
    (q : Fin.Fin (Code.stateCount (program (patchOne p w v))))
    (ls : List (Fin.Fin (Code.symbolCount (program p)))) →
    CheckReads p w v s e (patchWordTape p w v q ls s)
  wordTapeReads p w v [] e q ls = refl
  wordTapeReads p w v (b ∷ bs) e q ls
    rewrite wordTapeAdvance p w v q
      (patchCheckStateAt p w v (e (Fin.suc Fin.zero))) ls b bs =
    refl , wordTapeReads p w v bs (λ i → e (Fin.suc i))
      (patchCheckStateAt p w v (e (Fin.suc Fin.zero))) (patchSymbol p b ∷ ls)

  patchInputSymbols : (p : SearchCode) (s : Leaves.Word) →
    Input.mapFormulaBits (zeroBit p) (oneBit p) s ≡ patchWordSymbols p s
  patchInputSymbols p [] = refl
  patchInputSymbols p (false ∷ bs) = cong (λ xs → zeroBit p ∷ xs) (patchInputSymbols p bs)
  patchInputSymbols p (true ∷ bs) = cong (λ xs → oneBit p ∷ xs) (patchInputSymbols p bs)

  patchInitialTape : (p : SearchCode) (w v : Leaves.Word) (f : Leaves.Source) →
    initial (patchOne p w v) f ≡
    patchWordTape p w v (patchCheckStateAt p w v Fin.zero) [] (Binary.encodeFormulaBits f)
  patchInitialTape p w v f with Binary.encodeFormulaBits f
  ... | [] = refl
  ... | false ∷ bs rewrite patchInputSymbols p bs = refl
  ... | true ∷ bs rewrite patchInputSymbols p bs = refl

  wordTapeState : (p : SearchCode) (w v s : Leaves.Word)
    (q : Fin.Fin (Code.stateCount (program (patchOne p w v))))
    (ls : List (Fin.Fin (Code.symbolCount (program p)))) →
    TM.state (patchWordTape p w v q ls s) ≡ q
  wordTapeState p w v [] q ls = refl
  wordTapeState p w v (b ∷ bs) q ls = refl

  hitWriterStart : (p : SearchCode) (w v : Leaves.Word) →
    TM.StandardConfiguration (machine (patchOne p w v)) →
    TM.StandardConfiguration (machine (patchOne p w v))
  hitWriterStart p w v c =
    phaseConfig (patchWriteStateAt p w v Fin.zero)
      (phaseRewindEnd (machine (patchOne p w v))
        (patchHitStateAt p w v Fin.zero) (L.length w)
        (checkEnd p w v w (λ i → i) c))

  hitFinish : (p : SearchCode) (w v : Leaves.Word) →
    TM.StandardConfiguration (machine (patchOne p w v)) →
    TM.StandardConfiguration (machine (patchOne p w v))
  hitFinish p w v c =
    BlankTail.writtenConfig (machine (patchOne p w v))
      (Code.acceptingState (program (patchOne p w v))) (patchWordSymbols p v)
      (hitWriterStart p w v c)

patchWholeHitRun : (p : SearchCode) (w v : Leaves.Word)
  (c : TM.StandardConfiguration (machine (patchOne p w v))) →
  TM.state c ≡ patchCheckStateAt p w v Fin.zero →
  CheckReads p w v w (λ i → i) c →
  Run.StandardExactRun (machine (patchOne p w v))
    (suc (L.length w) + (L.length w + (suc zero +
      (suc (L.length v) + (L.length v + suc zero)))))
    c (hitFinish p w v c)
patchWholeHitRun p w v c state reads =
  patchRunAppend (patchCheckFullRun p w v c state reads)
    (patchRunAppend rewind
      (patchRunAppend enter (patchWriterAcceptRun p w v start (phaseConfigState _ _))))
  where
    m = machine (patchOne p w v)
    middle = checkEnd p w v w (λ i → i) c
    hitZero = patchHitStateAt p w v Fin.zero
    backEnd = phaseRewindEnd m hitZero (L.length w) middle
    start = hitWriterStart p w v c
    rewind : Run.StandardExactRun m (L.length w) middle backEnd
    rewind rewrite sym (lastWordPhaseIndex w) =
      subst (λ start′ → Run.StandardExactRun m (Fin.toℕ (lastWordPhase w)) start′
        (phaseRewindEnd m hitZero (Fin.toℕ (lastWordPhase w)) middle))
        (phaseConfigAt (patchHitStateAt p w v (lastWordPhase w)) middle
          (checkEndState p w v w (λ i → i) c))
        (patchHitRewindRun p w v (lastWordPhase w) middle)
    edge : TM.standardNext m backEnd ≡ just start
    edge rewrite phaseRewindState m hitZero (L.length w) middle
      | patchHitZeroTransition p w v (TM.scanned backEnd)
      | phaseStayRead m (patchWriteStateAt p w v Fin.zero) backEnd = refl
    enter : Run.StandardExactRun m (suc zero) backEnd start
    enter = Run.standardRunStep edge Run.standardRunDone

patchWholeHitQuiescent : (p : SearchCode) (w v : Leaves.Word)
  (c : TM.StandardConfiguration (machine (patchOne p w v))) →
  TM.standardNext (machine (patchOne p w v)) (hitFinish p w v c) ≡ nothing
patchWholeHitQuiescent p w v c
  rewrite writerFinalState p w v (Code.acceptingState (program (patchOne p w v)))
      (patchWordSymbols p v) (hitWriterStart p w v c)
        | patchOneTransitionExact p w v (Code.acceptingState (program (patchOne p w v)))
            (TM.scanned (hitFinish p w v c))
        | splitRightExact {m = Code.stateCount (program p)} Fin.zero = refl

patchMatchedExecute : (p : SearchCode) (w v : Leaves.Word)
  (f : Leaves.Source) (t : Nat) →
  Binary.encodeFormulaBits f ≡ w →
  (suc (L.length w) + (L.length w + (suc zero +
    (suc (L.length v) + (L.length v + suc zero))))) ≤ t →
  execute (patchOne p w v) t f ≡ just v
patchMatchedExecute p w v f t key fits =
  trans (executeExact (patchOne p w v) t f actual
    (patchWholeHitQuiescent p w v (initial (patchOne p w v) f)) fits)
    (patchWriterAcceptReadout p w v (hitWriterStart p w v (initial (patchOne p w v) f)))
  where
    c = initial (patchOne p w v) f
    tape = patchWordTape p w v (patchCheckStateAt p w v Fin.zero) [] w
    tapeExact : c ≡ tape
    tapeExact = trans (patchInitialTape p w v f)
      (cong (patchWordTape p w v (patchCheckStateAt p w v Fin.zero) []) key)
    state : TM.state c ≡ patchCheckStateAt p w v Fin.zero
    state = trans (cong TM.state tapeExact)
      (wordTapeState p w v w (patchCheckStateAt p w v Fin.zero) [])
    reads : CheckReads p w v w (λ i → i) c
    reads = subst (CheckReads p w v w (λ i → i)) (sym tapeExact)
      (wordTapeReads p w v w (λ i → i) (patchCheckStateAt p w v Fin.zero) [])
    actual = patchWholeHitRun p w v c state reads


-- §56: inhabit the successful-hit field of the paid patch contract.
-- The preservation field is deliberately separate: a nonmatching
-- canonical input must complete the literal reset, not be assumed.
patchPaidHit : (p : SearchCode) (w v : Leaves.Word)
  (f : Leaves.Source) (t : Nat) →
  Binary.encodeFormulaBits f ≡ w → Leaves.Valid f v →
  Leaves.verify f (execute (patchOne p w v)
    (t + patchEntryCharge w v) f) ≡ true
patchPaidHit p w v f t key valid =
  trans (cong (Leaves.verify f)
    (patchMatchedExecute p w v f (t + patchEntryCharge w v) key
      (NP.≤-trans (NP.n≤1+n (patchHitSteps w v))
        (rightInSum t (patchEntryCharge w v)))))
    (OriginalVerifier.verifyCompactCookBitsComplete f v valid)


------------------------------------------------------------------------
-- §56: literal first-mismatch scan. Every preceding transition is a
-- read-only right move; the mismatch is a stay-put into fail rewind.
------------------------------------------------------------------------
private
  phaseRightRestate : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q r : State)
    (c : TM.StandardConfiguration m) →
    BlankTail.readOnlyRight m q (phaseConfig r c) ≡ BlankTail.readOnlyRight m q c
  phaseRightRestate m q r (TM.standard-configuration ls s a []) = refl
  phaseRightRestate m q r (TM.standard-configuration ls s a (b ∷ bs)) = refl

  scanRightRestate : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q r : State)
    (k : Nat) (c : TM.StandardConfiguration m) →
    BlankTail.scanRight m q k (phaseConfig r c) ≡ BlankTail.scanRight m q k c
  scanRightRestate m q r zero (TM.standard-configuration ls s a rs) = refl
  scanRightRestate m q r (suc k) c
    rewrite phaseRightRestate m q r c = refl

  phaseRightTarget : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q r : State)
    (c : TM.StandardConfiguration m) →
    phaseConfig q (BlankTail.readOnlyRight m r c) ≡ BlankTail.readOnlyRight m q c
  phaseRightTarget m q r (TM.standard-configuration ls s a []) = refl
  phaseRightTarget m q r (TM.standard-configuration ls s a (b ∷ bs)) = refl

  scanRightTarget : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q r : State)
    (k : Nat) (c : TM.StandardConfiguration m) →
    BlankTail.scanRight m q k (BlankTail.readOnlyRight m r c) ≡
      BlankTail.scanRight m q k (BlankTail.readOnlyRight m q c)
  scanRightTarget m q r k c =
    trans (sym (scanRightRestate m q q k (BlankTail.readOnlyRight m r c)))
      (cong (BlankTail.scanRight m q k) (phaseRightTarget m q r c))

  scanRightState : ∀ {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol) (q : State)
    (k : Nat) (c : TM.StandardConfiguration m) →
    TM.state (BlankTail.scanRight m q k c) ≡ q
  scanRightState m q zero (TM.standard-configuration ls s a rs) = refl
  scanRightState m q (suc k) c = scanRightState m q k (BlankTail.readOnlyRight m q c)

  failScanConfig : (p : SearchCode) (w v : Leaves.Word) →
    Fin.Fin (phaseWidth w) → Nat →
    TM.StandardConfiguration (machine (patchOne p w v)) →
    TM.StandardConfiguration (machine (patchOne p w v))
  failScanConfig p w v i k c =
    BlankTail.scanRight (machine (patchOne p w v)) (patchFailStateAt p w v i) k c

  record FailScanReceipt (p : SearchCode) (w v : Leaves.Word)
      (c : TM.StandardConfiguration (machine (patchOne p w v)))
      (base max : Nat) : Set where
    field
      failChecked : Nat
      failIndexWitness : Fin.Fin (phaseWidth w)
      failIndexExact : Fin.toℕ failIndexWitness ≡ base + failChecked
      failCheckedBound : failChecked ≤ max
      failScanRun : Run.StandardExactRun (machine (patchOne p w v))
        (suc failChecked) c (failScanConfig p w v failIndexWitness failChecked c)
  open FailScanReceipt

  failAtCurrent : (p : SearchCode) (w v : Leaves.Word)
    (i : Fin.Fin (phaseWidth w)) (c : TM.StandardConfiguration (machine (patchOne p w v)))
    (base max : Nat) →
    Fin.toℕ i ≡ base + zero →
    TM.state c ≡ patchCheckStateAt p w v i →
    checkSlotSpec p w v i (TM.scanned c) ≡
      just (TM.standard-transition (patchFailStateAt p w v i) (TM.scanned c) Local.stayPut) →
    FailScanReceipt p w v c base max
  failAtCurrent p w v i c base max index state bad = record
    { failChecked = zero ; failIndexWitness = i ; failIndexExact = index
    ; failCheckedBound = z≤n ; failScanRun = Run.standardRunStep edge Run.standardRunDone }
    where
      edge : TM.standardNext (machine (patchOne p w v)) c ≡
        just (failScanConfig p w v i zero c)
      edge rewrite state | patchCheckTransition p w v i (TM.scanned c)
        | bad | phaseStayRead (machine (patchOne p w v)) (patchFailStateAt p w v i) c
        = cong just (restateSame c)
        where
          restateSame : (d : TM.StandardConfiguration (machine (patchOne p w v))) →
            phaseConfig (patchFailStateAt p w v i) d ≡
              BlankTail.restate (patchFailStateAt p w v i) d
          restateSame (TM.standard-configuration ls s a rs) = refl

  prependFailScan : (p : SearchCode) (w v : Leaves.Word)
    (c : TM.StandardConfiguration (machine (patchOne p w v)))
    (r : Fin.Fin (Code.stateCount (program (patchOne p w v))))
    (base max : Nat) →
    TM.standardNext (machine (patchOne p w v)) c ≡
      just (BlankTail.readOnlyRight (machine (patchOne p w v)) r c) →
    FailScanReceipt p w v (BlankTail.readOnlyRight (machine (patchOne p w v)) r c)
      (suc base) max →
    FailScanReceipt p w v c base (suc max)
  prependFailScan p w v c r base max edge receipt = record
    { failChecked = suc k ; failIndexWitness = i
    ; failIndexExact = trans (failIndexExact receipt) (sym (NP.+-suc base k))
    ; failCheckedBound = s≤s (failCheckedBound receipt)
    ; failScanRun = Run.standardRunStep edge
        (subst (λ end → Run.StandardExactRun m (suc k)
          (BlankTail.readOnlyRight m r c) end)
          (scanRightTarget m (patchFailStateAt p w v i) r k c)
          (failScanRun receipt)) }
    where
      m = machine (patchOne p w v)
      k = failChecked receipt
      i = failIndexWitness receipt

  scheduledFail : (p : SearchCode) (w v s : Leaves.Word)
    (e : Fin.Fin (phaseWidth s) → Fin.Fin (phaseWidth w))
    (c : TM.StandardConfiguration (machine (patchOne p w v))) (base : Nat) →
    WordSchedule w s e →
    (∀ i → Fin.toℕ (e i) ≡ base + Fin.toℕ i) →
    TM.state c ≡ patchCheckStateAt p w v (e Fin.zero) →
    (CheckReads p w v s e c → ⊥) →
    FailScanReceipt p w v c base (L.length s)
  scheduledFail p w v [] e c base schedule offset state missing
    with Code.finEqual (TM.scanned c) (Code.blank (program p)) in eq
  ... | true = ⊥-elim (missing (Code.finEqualSound eq))
  ... | false = failAtCurrent p w v (e Fin.zero) c base zero
    (offset Fin.zero) state bad
    where
      bad : checkSlotSpec p w v (e Fin.zero) (TM.scanned c) ≡
        just (TM.standard-transition (patchFailStateAt p w v (e Fin.zero))
          (TM.scanned c) Local.stayPut)
      bad rewrite schedule Fin.zero | eq = refl
  scheduledFail p w v (b ∷ bs) e c base schedule offset state missing
    with Code.finEqual (TM.scanned c) (patchSymbol p b) in eq
  ... | false = failAtCurrent p w v (e Fin.zero) c base (suc (L.length bs))
    (offset Fin.zero) state bad
    where
      bad : checkSlotSpec p w v (e Fin.zero) (TM.scanned c) ≡
        just (TM.standard-transition (patchFailStateAt p w v (e Fin.zero))
          (TM.scanned c) Local.stayPut)
      bad rewrite schedule Fin.zero | eq = refl
  ... | true = prependFailScan p w v c r base (L.length bs) edge
    (scheduledFail p w v bs (λ i → e (Fin.suc i)) next (suc base)
      (tailSchedule w bs b e schedule) nextOffset
      (phaseRightState m r (TM.scanned c) c)
      (λ rest → missing (Code.finEqualSound eq , rest)))
    where
      m = machine (patchOne p w v)
      r = patchCheckStateAt p w v (e (Fin.suc Fin.zero))
      next = BlankTail.readOnlyRight m r c
      nextOffset : ∀ i → Fin.toℕ (e (Fin.suc i)) ≡ suc base + Fin.toℕ i
      nextOffset i = trans (offset (Fin.suc i)) (NP.+-suc base (Fin.toℕ i))
      edge : TM.standardNext m c ≡ just next
      edge rewrite state | patchCheckTransition p w v (e Fin.zero) (TM.scanned c)
        | schedule Fin.zero | eq = refl

  patchSymbolInjective : (p : SearchCode) (b c : Bool) →
    patchSymbol p b ≡ patchSymbol p c → b ≡ c
  patchSymbolInjective p false false eq = refl
  patchSymbolInjective p true true eq = refl
  patchSymbolInjective p false true eq = ⊥-elim (distinctBits p eq)
  patchSymbolInjective p true false eq = ⊥-elim (distinctBits p (sym eq))

  patchSymbolNotBlank : (p : SearchCode) (b : Bool) →
    patchSymbol p b ≡ Code.blank (program p) → ⊥
  patchSymbolNotBlank p false = zeroNotBlank p
  patchSymbolNotBlank p true = oneNotBlank p

  wordTapeReadsExact : (p : SearchCode) (w v s t : Leaves.Word)
    (e : Fin.Fin (phaseWidth s) → Fin.Fin (phaseWidth w))
    (q : Fin.Fin (Code.stateCount (program (patchOne p w v))))
    (ls : List (Fin.Fin (Code.symbolCount (program p)))) →
    CheckReads p w v s e (patchWordTape p w v q ls t) → s ≡ t
  wordTapeReadsExact p w v [] [] e q ls reads = refl
  wordTapeReadsExact p w v [] (b ∷ bs) e q ls read =
    ⊥-elim (patchSymbolNotBlank p b read)
  wordTapeReadsExact p w v (b ∷ bs) [] e q ls (read , rest) =
    ⊥-elim (patchSymbolNotBlank p b (sym read))
  wordTapeReadsExact p w v (b ∷ bs) (c ∷ cs) e q ls (read , rest)
    with patchSymbolInjective p c b read
  ... | refl
    rewrite wordTapeAdvance p w v q
      (patchCheckStateAt p w v (e (Fin.suc Fin.zero))) ls b cs
    = cong (λ u → b ∷ u)
        (wordTapeReadsExact p w v bs cs (λ i → e (Fin.suc i))
          (patchCheckStateAt p w v (e (Fin.suc Fin.zero))) (patchSymbol p b ∷ ls) rest)

patchCanonicalFailScan : (p : SearchCode) (w v : Leaves.Word) (f : Leaves.Source) →
  (Binary.encodeFormulaBits f ≡ w → ⊥) →
  FailScanReceipt p w v (initial (patchOne p w v) f) zero (L.length w)
patchCanonicalFailScan p w v f different =
  scheduledFail p w v w (λ i → i) c zero (identitySchedule w)
    (λ i → refl) state missing
  where
    c = initial (patchOne p w v) f
    eq = patchInitialTape p w v f
    state : TM.state c ≡ patchCheckStateAt p w v Fin.zero
    state = trans (cong TM.state eq)
      (wordTapeState p w v (Binary.encodeFormulaBits f) (patchCheckStateAt p w v Fin.zero) [])
    missing : CheckReads p w v w (λ i → i) c → ⊥
    missing reads = different (sym (wordTapeReadsExact p w v w
      (Binary.encodeFormulaBits f) (λ i → i) (patchCheckStateAt p w v Fin.zero) []
      (subst (CheckReads p w v w (λ i → i)) eq reads)))


------------------------------------------------------------------------
-- §56: mismatch reset is a physical run with the original input
-- restored modulo implicit blank tails. Preserve a successful resident
-- execution, including its additional literal accepting link.
------------------------------------------------------------------------
private
  blankTailSym : ∀ {State Symbol : Set}
    {m : TM.StandardSingleTapeMachine State Symbol}
    {c d : TM.StandardConfiguration m} →
    BlankTail.ConfigurationBlankTailEq c d → BlankTail.ConfigurationBlankTailEq d c
  blankTailSym h = record
    { stateEq = sym (BlankTail.stateEq h)
    ; scannedEq = sym (BlankTail.scannedEq h)
    ; leftEq = λ i → sym (BlankTail.leftEq h i)
    ; rightEq = λ i → sym (BlankTail.rightEq h i) }

  patchResetInitial : (p : SearchCode) (w v : Leaves.Word) (f : Leaves.Source) →
    BlankTail.restate (patchResident p w v (Code.initialState (program p)))
      (initial (patchOne p w v) f) ≡ patchConfig p w v (initial p f)
  patchResetInitial p w v f with Binary.encodeFormulaBits f
  ... | [] = refl
  ... | false ∷ bs = refl
  ... | true ∷ bs = refl

  wordDec : (s t : Leaves.Word) → Dec (s ≡ t)
  wordDec [] [] = yes refl
  wordDec [] (b ∷ bs) = no (λ ())
  wordDec (b ∷ bs) [] = no (λ ())
  wordDec (false ∷ bs) (true ∷ cs) = no (λ ())
  wordDec (true ∷ bs) (false ∷ cs) = no (λ ())
  wordDec (false ∷ bs) (false ∷ cs) with wordDec bs cs
  ... | yes refl = yes refl
  ... | no ne = no (λ { refl → ne refl })
  wordDec (true ∷ bs) (true ∷ cs) with wordDec bs cs
  ... | yes refl = yes refl
  ... | no ne = no (λ { refl → ne refl })

  record ResetReceipt (p : SearchCode) (w v : Leaves.Word) (f : Leaves.Source) : Set where
    field
      resetSteps : Nat
      resetEndpoint : TM.StandardConfiguration (machine (patchOne p w v))
      resetBound : suc resetSteps ≤ patchEntryCharge w v
      resetExecution : Run.StandardExactRun (machine (patchOne p w v)) resetSteps
        (initial (patchOne p w v) f) resetEndpoint
      resetPhysical : BlankTail.ConfigurationBlankTailEq
        (patchConfig p w v (initial p f)) resetEndpoint
  open ResetReceipt

patchMismatchReset : (p : SearchCode) (w v : Leaves.Word) (f : Leaves.Source) →
  (Binary.encodeFormulaBits f ≡ w → ⊥) → ResetReceipt p w v f
patchMismatchReset p w v f ne = record
  { resetSteps = suc k + (k + suc zero)
  ; resetEndpoint = finish
  ; resetBound = s≤s charge
  ; resetExecution = patchRunAppend (failScanRun receipt) (patchRunAppend rewind exit)
  ; resetPhysical = blankTailSym
      (subst (BlankTail.ConfigurationBlankTailEq finish)
        (patchResetInitial p w v f) restore) }
  where
    m = machine (patchOne p w v)
    c = initial (patchOne p w v) f
    receipt = patchCanonicalFailScan p w v f ne
    k = failChecked receipt
    i = failIndexWitness receipt
    fail = patchFailStateAt p w v i
    failZero = patchFailStateAt p w v Fin.zero
    resident = patchResident p w v (Code.initialState (program p))
    scan = failScanConfig p w v i k c
    back = phaseRewindEnd m failZero k scan
    finish = phaseConfig resident back
    rewind : Run.StandardExactRun m k scan back
    rewind = subst (λ start → Run.StandardExactRun m k start back)
      (phaseConfigAt fail scan (scanRightState m fail k c))
      (scheduledRewind m (patchFailStateAt p w v)
        (patchFailPredTransition p w v) k i (failIndexExact receipt) scan)
    edge : TM.standardNext m back ≡ just finish
    edge rewrite phaseRewindState m failZero k scan
      | patchFailZeroTransition p w v (TM.scanned back)
      | phaseStayRead m resident back = refl
    exit : Run.StandardExactRun m (suc zero) back finish
    exit = Run.standardRunStep edge Run.standardRunDone
    restore : BlankTail.ConfigurationBlankTailEq finish (BlankTail.restate resident c)
    restore rewrite phaseRewindRetarget m resident failZero k scan
      | phaseRewindPhysical m resident k scan =
      BlankTail.scanRewindPhysical m fail resident k c
    charge : suc k + (k + suc zero) ≤ patchHitSteps w v
    charge = NP.+-mono-≤ (s≤s (failCheckedBound receipt))
      (NP.+-mono-≤ (failCheckedBound receipt) (s≤s z≤n))

private
  successfulAcceptState : (p : SearchCode) (f : Leaves.Source)
    (c : TM.StandardConfiguration (machine p)) →
    Leaves.verify f (readOutput p c) ≡ true →
    TM.state c ≡ Code.acceptingState (program p)
  successfulAcceptState p f c good
    with Code.finEqual (TM.state c) (Code.acceptingState (program p)) in eq
  ... | true = Code.finEqualSound eq
  ... | false = ⊥-elim (falseNeTrue good)

  quiescentAbsent : (p : SearchCode)
    (c : TM.StandardConfiguration (machine p)) →
    TM.standardNext (machine p) c ≡ nothing →
    TM.transition (machine p) (TM.state c) (TM.scanned c) ≡ nothing
  quiescentAbsent p c halt with TM.transition (machine p) (TM.state c) (TM.scanned c)
  ... | nothing = refl
  ... | just t with halt
  ...   | ()

  fallbackCharge : (h k t charge : Nat) →
    suc h ≤ charge → k ≤ t → h + (k + suc zero) ≤ t + charge
  fallbackCharge h k t charge hb kb
    rewrite NP.+-comm k (suc zero)
          | sym (NP.+-assoc h (suc zero) k)
          | NP.+-suc h zero | NP.+-identityʳ h
          | NP.+-comm t charge =
    NP.+-mono-≤ hb kb

patchPaidPreserve : (p : SearchCode) (w v : Leaves.Word)
  (f : Leaves.Source) (t : Nat) → EntrySound (w , v) →
  Leaves.verify f (execute p t f) ≡ true →
  Leaves.verify f (execute (patchOne p w v)
    (t + patchEntryCharge w v) f) ≡ true
patchPaidPreserve p w v f t sound good with wordDec (Binary.encodeFormulaBits f) w
... | yes key = patchPaidHit p w v f t key (sound f key)
... | no ne with boundedHalt (machine p) t (initial p f)
...   | nothing = ⊥-elim (falseNeTrue good)
...   | just h = trans
    (cong (Leaves.verify f)
      (patchFallbackAcceptExecuteModulo p w v f
        (resetExecution reset) (resetPhysical reset) (execution h)
        (successfulAcceptState p f (finish h) good)
        (quiescentAbsent p (finish h) (quiescent h))
        (fallbackCharge (resetSteps reset) (steps h) t (patchEntryCharge w v)
          (resetBound reset) (fits h))))
    good
  where
    reset = patchMismatchReset p w v f ne

-- Literal implementation of BOTH fields, not a caller-supplied oracle.
-- Native elaboration and regressions must still accept this body.
patchStepPaidCandidate : PatchStepPaid
patchStepPaidCandidate = record
  { paidHit = patchPaidHit
  ; paidPreserve = patchPaidPreserve }


------------------------------------------------------------------------
-- §57: absorb the actual finite exception surcharge into the original
-- canonical polynomial clock. No change to the exponent or grade.
------------------------------------------------------------------------

patchFoldFuelAdd : (es : List (Leaves.Word × Leaves.Word)) (t : Nat) →
  patchFoldFuel es t ≡ t + patchFoldFuel es zero
patchFoldFuelAdd [] t = sym (NP.+-identityʳ t)
patchFoldFuelAdd ((w , v) ∷ es) t
  rewrite patchFoldFuelAdd es t
        | NP.+-assoc t (patchFoldFuel es zero) (patchEntryCharge w v) = refl

private
  leftInSum : (a b : Nat) → a ≤ a + b
  leftInSum a b =
    subst (λ u → a ≤ u) (NP.+-comm b a) (rightInSum b a)

  positiveClockPower : (b k : Nat) → suc zero ≤ Clock.natPower (suc b) k
  positiveClockPower b zero = NP.≤-refl
  positiveClockPower b (suc k) =
    NP.≤-trans (positiveClockPower b k)
      (leftInSum (Clock.natPower (suc b) k)
        (b * Clock.natPower (suc b) k))

  absorbClockConstant : (c q p : Nat) → suc zero ≤ p →
    c * p + q ≤ (c + q) * p
  absorbClockConstant c zero p pos
    rewrite NP.+-identityʳ c | NP.+-identityʳ (c * p) = NP.≤-refl
  absorbClockConstant c (suc q) p pos
    rewrite NP.+-suc c q | NP.+-suc (c * p) q =
    NP.+-mono-≤ pos (absorbClockConstant c q p pos)

patchFoldClockBound : (es : List (Leaves.Word × Leaves.Word))
  (c k : Nat) (f : Leaves.Source) →
  patchFoldFuel es (Clock.formulaPolynomialBudget c k f) ≤
  Clock.formulaPolynomialBudget (c + patchFoldFuel es zero) k f
patchFoldClockBound es c k f
  rewrite patchFoldFuelAdd es (Clock.formulaPolynomialBudget c k f) =
    absorbClockConstant c (patchFoldFuel es zero)
      (Clock.natPower (suc (Leaves.grade f)) k)
      (positiveClockPower (Leaves.grade f) k)

CodedTailComplete : SearchCode → Nat → Nat → Nat → Set
CodedTailComplete p c k lower =
  ∀ f → lower ≤ Leaves.grade f → Cook.Satisfiable f →
    Terminal.observed p c k f ≡ true

-- Actual finite patch fold applied to both short inputs and the
-- successful tail. Only the pre-existing tail recovery premise remains.
patchTailComplete : (paid : PatchStepPaid) (p : SearchCode)
  (c k n : Nat) → CodedTailComplete p c k n →
  Terminal.Complete (patchSmall p (suc n))
    (c + patchFoldFuel (finiteExceptionEntries (suc n)) zero) k
patchTailComplete paid p c k n tail f sat
  with NP.≤-total (Leaves.grade f) n
... | inj₁ small =
  verifiedWiden (patchSmall p (suc n)) f
    (patchFoldFuel (finiteExceptionEntries (suc n))
      (Clock.formulaPolynomialBudget c k f))
    (Clock.formulaPolynomialBudget
      (c + patchFoldFuel (finiteExceptionEntries (suc n)) zero) k f)
    (patchFoldClockBound (finiteExceptionEntries (suc n)) c k f)
    (patchSmallVerified paid p n (Clock.formulaPolynomialBudget c k f) f small sat)
... | inj₂ large =
  verifiedWiden (patchSmall p (suc n)) f
    (patchFoldFuel (finiteExceptionEntries (suc n))
      (Clock.formulaPolynomialBudget c k f))
    (Clock.formulaPolynomialBudget
      (c + patchFoldFuel (finiteExceptionEntries (suc n)) zero) k f)
    (patchFoldClockBound (finiteExceptionEntries (suc n)) c k f)
    (patchFoldPreserve paid p (finiteExceptionEntries (suc n))
      (finiteExceptionEntriesSound (suc n)) f
      (Clock.formulaPolynomialBudget c k f) (tail f large sat))

CodedTailC : Set
CodedTailC = Σ SearchCode (λ p → Σ Nat (λ c → Σ Nat (λ k →
  Σ Nat (CodedTailComplete p c k))))

codedTailToC : PatchStepPaid → CodedTailC → C
codedTailToC paid (p , c , k , n , tail) =
  patchSmall p (suc n) ,
  (c + patchFoldFuel (finiteExceptionEntries (suc n)) zero) ,
  k , patchTailComplete paid p c k n tail

-- The actual source-written single-patch candidate, not an additional
-- caller oracle. Kernel acceptance remains a separate receipt.
codedTailToCCandidate : CodedTailC → C
codedTailToCCandidate = codedTailToC patchStepPaidCandidate


------------------------------------------------------------------------
-- §88: terminal S versus actual patched C for a FIXED coded candidate.
-- Use the existing complete finite miss finder and literal patch fold.
-- No excluded middle over an unbounded search, no new postulate.
-- Johl Brown / DASHI, agent-assisted; original owners retained.
------------------------------------------------------------------------

noBoundedMissGivesTail : (p : SearchCode) (c k lower : Nat) →
  (∀ upper → Σ (Terminal.Miss p c k lower)
    (λ m → Leaves.grade (proj₁ m) ≤ upper) → ⊥) →
  CodedTailComplete p c k lower
noBoundedMissGivesTail p c k lower exhausted f large sat
  with Terminal.observed p c k f in eq
... | true = refl
... | false = ⊥-elim
  (exhausted (Leaves.grade f) ((f , large , sat , eq) , NP.≤-refl))

noBoundedMissGivesC : (p : SearchCode) (c k lower : Nat) →
  (∀ upper → Σ (Terminal.Miss p c k lower)
    (λ m → Leaves.grade (proj₁ m) ≤ upper) → ⊥) → C
noBoundedMissGivesC p c k lower exhausted =
  codedTailToCCandidate
    (p , c , k , lower , noBoundedMissGivesTail p c k lower exhausted)

-- An actual S inhabitant defeats each fixed candidate's finite patch
-- alternative. This is a constructive contradiction, not extraction
-- of a witness from the negation of an infinite search.
S-blocks-noBoundedMiss : S → (p : SearchCode) (c k lower : Nat) →
  (∀ upper → Σ (Terminal.Miss p c k lower)
    (λ m → Leaves.grade (proj₁ m) ≤ upper) → ⊥) → ⊥
S-blocks-noBoundedMiss separate p c k lower exhausted =
  S-blocks-C separate (noBoundedMissGivesC p c k lower exhausted)


------------------------------------------------------------------------
-- §89: cofinal diagonal clocks on the SAME literal SearchCode.
-- No universal simulator or finite-patch premise needed for this
-- direct direction. The remaining all-code diagonal miss producer
-- is still a terminal mathematical obligation.
-- Johl Brown / DASHI, agent-assisted.
------------------------------------------------------------------------
private
  clockExponentMono : (b k j : Nat) → k ≤ j →
    Clock.natPower (suc b) k ≤ Clock.natPower (suc b) j
  clockExponentMono b zero j z≤n = positiveClockPower b j
  clockExponentMono b (suc k) (suc j) (s≤s le) =
    NP.*-mono-≤ NP.≤-refl (clockExponentMono b k j le)

diagonalClockDominates : (c k : Nat) (f : Leaves.Source) →
  Clock.formulaPolynomialBudget c k f ≤
  Clock.formulaPolynomialBudget (c + k) (c + k) f
diagonalClockDominates c k f =
  NP.*-mono-≤ (leftInSum c k)
    (clockExponentMono (Leaves.grade f) k (c + k) (rightInSum c k))

diagonalMissesToS :
  (∀ e j L → Terminal.Miss e j j L) → S
diagonalMissesToS produce e c k L =
  missClockNarrow e c k (c + k) (c + k) L
    (diagonalClockDominates c k) (produce e (c + k) L)

S-to-diagonalMisses : S → ∀ e j L → Terminal.Miss e j j L
S-to-diagonalMisses separate e j L = separate e j j L


------------------------------------------------------------------------
-- §90: actual inhabited diagonal misses for bounded output codes on
-- an explicit unbounded original source family. The verifier charges
-- occurrences, not just distinct variable names. This does NOT assume
-- that arbitrary polynomial-time codes have bounded output.
------------------------------------------------------------------------

positiveChain : Nat → Leaves.Source
positiveChain zero = Cook.constant true
positiveChain (suc m) = Cook.conjunction (Cook.formulaVar zero) (positiveChain m)

private
  sucNotLeSelf : ∀ b → suc b ≤ b → ⊥
  sucNotLeSelf zero ()
  sucNotLeSelf (suc b) (s≤s h) = sucNotLeSelf b h

  positiveChainTrue : ∀ m → Cook.evaluate (positiveChain m) (λ _ → true) ≡ true
  positiveChainTrue zero = refl
  positiveChainTrue (suc m) = positiveChainTrue m

  positiveChainOccurrences : ∀ m → L.length (K.formulaVariables (positiveChain m)) ≡ m
  positiveChainOccurrences zero = refl
  positiveChainOccurrences (suc m) rewrite positiveChainOccurrences m = refl

  positiveChainGradeStep : ∀ m → Leaves.grade (positiveChain (suc m)) ≡
    9 + Leaves.grade (positiveChain m)
  positiveChainGradeStep m = refl

  positiveChainGrade : ∀ m → m ≤ Leaves.grade (positiveChain m)
  positiveChainGrade zero = z≤n
  positiveChainGrade (suc m) rewrite positiveChainGradeStep m =
    s≤s (NP.≤-trans (positiveChainGrade m) (rightInSum 8 (Leaves.grade (positiveChain m))))

-- The exact literal interpreter, at its diagonal clock, must produce
-- an occurrence-length witness. Bounded output on this family gives
-- actual S instances at every requested cutoff, without search.
boundedChainOutputMiss : (e : SearchCode) (j B lower : Nat) →
  (∀ m w → execute e (Clock.formulaPolynomialBudget j j (positiveChain m))
    (positiveChain m) ≡ just w → L.length w ≤ B) →
  Terminal.Miss e j j lower
boundedChainOutputMiss e j B lower bound =
  f , large , Cook.satisfyingAssignment (λ _ → true) (positiveChainTrue m) , miss
  where
    m = suc (B + lower)
    f = positiveChain m
    large : lower ≤ Leaves.grade f
    large = NP.≤-trans (rightInSum (suc B) lower) (positiveChainGrade m)
    miss : Terminal.observed e j j f ≡ false
    miss with execute e (Clock.formulaPolynomialBudget j j f) f in ex
    ... | nothing = refl
    ... | just w with Leaves.verify f (just w) in verified
    ...   | false = refl
    ...   | true = ⊥-elim (sucNotLeSelf B
      (NP.≤-trans (s≤s (leftInSum B lower))
        (subst (λ z → z ≤ B)
          (trans (proj₁ (OriginalVerifier.verifyCompactCookBitsSound f w verified))
            (positiveChainOccurrences m))
          (bound m w ex))))


------------------------------------------------------------------------
-- §91: same-grade, same-occurrence, opposite consumer polarity.
-- Explicit misses for a literal same-output collision, even if the
-- output lengths grow without bound. No universal collision premise.
-- Johl Brown / DASHI, agent-assisted; original verifier retained.
------------------------------------------------------------------------

polarityPin : Bool → Leaves.Source
polarityPin b =
  Cook.conjunction
    (Cook.disjunction (Cook.formulaVar zero) (Cook.constant (Cook.notBool b)))
    (Cook.disjunction (Cook.negate (Cook.formulaVar zero)) (Cook.constant b))

paddedPin : Nat → Bool → Leaves.Source
paddedPin zero b = polarityPin b
paddedPin (suc m) b = Cook.conjunction (Cook.constant true) (paddedPin m b)

private
  paddedPinEval : ∀ m b a →
    Cook.evaluate (paddedPin m b) a ≡ Cook.evaluate (polarityPin b) a
  paddedPinEval zero b a = refl
  paddedPinEval (suc m) b a = paddedPinEval m b a

  pinRead : ∀ b a → Cook.evaluate (polarityPin b) a ≡ true → a zero ≡ b
  pinRead false a h with a zero in eq
  ... | false = refl
  ... | true = ⊥-elim (bad h)
    where bad : false ≡ true → ⊥
          bad ()
  pinRead true a h with a zero in eq
  ... | false = ⊥-elim (bad h)
    where bad : false ≡ true → ⊥
          bad ()
  ... | true = refl

  paddedPinSat : ∀ m b → Cook.Satisfiable (paddedPin m b)
  paddedPinSat m false = Cook.satisfyingAssignment (λ _ → false)
    (paddedPinEval m false (λ _ → false))
  paddedPinSat m true = Cook.satisfyingAssignment (λ _ → true)
    (paddedPinEval m true (λ _ → true))

  paddedPinVars : ∀ m b → K.formulaVariables (paddedPin m b) ≡ zero ∷ zero ∷ []
  paddedPinVars zero b = refl
  paddedPinVars (suc m) b = paddedPinVars m b

  paddedPinGradeStep : ∀ m b → Leaves.grade (paddedPin (suc m) b) ≡
    6 + Leaves.grade (paddedPin m b)
  paddedPinGradeStep m b = refl

  paddedPinLarge : ∀ m b → m ≤ Leaves.grade (paddedPin m b)
  paddedPinLarge zero b = z≤n
  paddedPinLarge (suc m) b rewrite paddedPinGradeStep m b =
    s≤s (NP.≤-trans (paddedPinLarge m b)
      (rightInSum 5 (Leaves.grade (paddedPin m b))))

paddedPinSameGrade : ∀ m → Leaves.grade (paddedPin m false) ≡
  Leaves.grade (paddedPin m true)
paddedPinSameGrade zero = refl
paddedPinSameGrade (suc m)
  rewrite paddedPinGradeStep m false | paddedPinGradeStep m true |
    paddedPinSameGrade m = refl

private
  verifiedPinValue : ∀ m b w → Leaves.verify (paddedPin m b) (just w) ≡ true →
    K.recoverAssignment (K.pairObservations (zero ∷ zero ∷ []) w) zero ≡ b
  verifiedPinValue m b w verified =
    pinRead b a (trans (sym (paddedPinEval m b a))
      (subst
        (λ vars → Cook.evaluate (paddedPin m b)
          (K.recoverAssignment (K.pairObservations vars w)) ≡ true)
        (paddedPinVars m b)
        (proj₂ (proj₂ (OriginalVerifier.verifyCompactCookBitsSound
          (paddedPin m b) w verified)))))
    where
      a = K.recoverAssignment (K.pairObservations (zero ∷ zero ∷ []) w)

  verifiedPinCollision : ∀ m w →
    Leaves.verify (paddedPin m false) (just w) ≡ true →
    Leaves.verify (paddedPin m true) (just w) ≡ true → ⊥
  verifiedPinCollision m w left right =
    bad (trans (sym (verifiedPinValue m false w left))
      (verifiedPinValue m true w right))
    where
      bad : false ≡ true → ⊥
      bad ()

  pinMissFromOutput : ∀ e j lower b out →
    execute e (Clock.formulaPolynomialBudget j j (paddedPin lower b))
      (paddedPin lower b) ≡ out →
    Leaves.verify (paddedPin lower b) out ≡ false →
    Terminal.Miss e j j lower
  pinMissFromOutput e j lower b out eq bad =
    paddedPin lower b , paddedPinLarge lower b , paddedPinSat lower b ,
      trans (cong (Leaves.verify (paddedPin lower b)) eq) bad

  pinSharedOutputMiss : ∀ e j lower out →
    execute e (Clock.formulaPolynomialBudget j j (paddedPin lower false))
      (paddedPin lower false) ≡ out →
    execute e (Clock.formulaPolynomialBudget j j (paddedPin lower true))
      (paddedPin lower true) ≡ out →
    Terminal.Miss e j j lower
  pinSharedOutputMiss e j lower nothing left right =
    pinMissFromOutput e j lower false nothing left refl
  pinSharedOutputMiss e j lower (just w) left right
    with Leaves.verify (paddedPin lower false) (just w) in lf
  ... | false = pinMissFromOutput e j lower false (just w) left lf
  ... | true with Leaves.verify (paddedPin lower true) (just w) in rt
  ...   | false = pinMissFromOutput e j lower true (just w) right rt
  ...   | true = ⊥-elim (verifiedPinCollision lower w lf rt)

sameOutputPinMiss : ∀ e j lower →
  execute e (Clock.formulaPolynomialBudget j j (paddedPin lower false))
    (paddedPin lower false) ≡
  execute e (Clock.formulaPolynomialBudget j j (paddedPin lower true))
    (paddedPin lower true) →
  Terminal.Miss e j j lower
sameOutputPinMiss e j lower eq =
  pinSharedOutputMiss e j lower _ refl (sym eq)


------------------------------------------------------------------------
-- §147: the YM shared-circulation/pleccative donor motivates retaining
-- both orientations on the SAME original clock. No physical transfer
-- theorem or new SAT endpoint. Use the existing padded pin pair,
-- existing verifier, and actual successful-bound receiver.
------------------------------------------------------------------------
private
  pinOutput : SearchCode → Nat → Nat → Bool → Maybe Leaves.Word
  pinOutput e j m b =
    execute e (Clock.formulaPolynomialBudget j j (paddedPin m b))
      (paddedPin m b)

  rejectOppositeFromFalse : ∀ m out →
    Leaves.verify (paddedPin m false) out ≡ true →
    Leaves.verify (paddedPin m true) out ≡ false
  rejectOppositeFromFalse m nothing ()
  rejectOppositeFromFalse m (just w) ok
    with Leaves.verify (paddedPin m true) (just w) in cross
  ... | false = refl
  ... | true = ⊥-elim (verifiedPinCollision m w ok cross)

  rejectOppositeFromTrue : ∀ m out →
    Leaves.verify (paddedPin m true) out ≡ true →
    Leaves.verify (paddedPin m false) out ≡ false
  rejectOppositeFromTrue m nothing ()
  rejectOppositeFromTrue m (just w) ok
    with Leaves.verify (paddedPin m false) (just w) in cross
  ... | false = refl
  ... | true = ⊥-elim (verifiedPinCollision m w cross ok)

-- A collision supplies an actual pointwise successful finite bound.
sameOutputPinSuccessfulBound : ∀ e j lower →
  pinOutput e j lower false ≡ pinOutput e j lower true →
  SuccessfulBound e j j lower
sameOutputPinSuccessfulBound e j lower same =
  miss-to-successful-bound e j j lower (sameOutputPinMiss e j lower same)

-- Four crossed verifier bits are retained. A correct pair is the identity
-- matrix; EVERY other matrix has an inhabited diagonal miss, even when
-- its raw outputs are distinct. The identity alternative is necessary
-- to expose the bypass (a cheap pin reader can always realize it).
PinPairOriented : SearchCode → Nat → Nat → Set
PinPairOriented e j lower =
  (Leaves.verify (paddedPin lower false) (pinOutput e j lower false) ≡ true) ×
  ((Leaves.verify (paddedPin lower true) (pinOutput e j lower true) ≡ true) ×
   ((Leaves.verify (paddedPin lower false) (pinOutput e j lower true) ≡ false) ×
    (Leaves.verify (paddedPin lower true) (pinOutput e j lower false) ≡ false)))

pinPairBoundOrOriented : ∀ e j lower →
  SuccessfulBound e j j lower ⊎ PinPairOriented e j lower
pinPairBoundOrOriented e j lower =
  classify (Terminal.observed e j j (paddedPin lower false))
    (Terminal.observed e j j (paddedPin lower true)) refl refl
  where
    classify : (a b : Bool) →
      Terminal.observed e j j (paddedPin lower false) ≡ a →
      Terminal.observed e j j (paddedPin lower true) ≡ b →
      SuccessfulBound e j j lower ⊎ PinPairOriented e j lower
    classify false b left right =
      inj₁ (miss-to-successful-bound e j j lower
        (paddedPin lower false , paddedPinLarge lower false ,
         paddedPinSat lower false , left))
    classify true false left right =
      inj₁ (miss-to-successful-bound e j j lower
        (paddedPin lower true , paddedPinLarge lower true ,
         paddedPinSat lower true , right))
    classify true true left right =
      inj₂ (left , right ,
        rejectOppositeFromTrue lower (pinOutput e j lower true) right ,
        rejectOppositeFromFalse lower (pinOutput e j lower false) left)

-- The actual terminal condition is unchanged. This merely makes
-- the already-proved diagonal equivalence available in finder form.
diagonalSuccessfulBoundsToS :
  (∀ e j lower → SuccessfulBound e j j lower) → S
diagonalSuccessfulBoundsToS produce =
  diagonalMissesToS (λ e j lower → proj₁ (proj₁ (proj₂ (produce e j lower))))


------------------------------------------------------------------------
-- §149: two fixed assignment labels, arbitrary original occurrence
-- histories. Use the existing Cook AST and occurrence verifier; no
-- new syntax or alternative certificate ABI.
------------------------------------------------------------------------

occurrenceFragment149 : Bool → Leaves.Source
occurrenceFragment149 false =
  Cook.disjunction (Cook.constant true) (Cook.negate (Cook.formulaVar zero))
occurrenceFragment149 true =
  Cook.disjunction (Cook.constant true) (Cook.formulaVar (suc zero))

occurrenceBlock149 : Leaves.Word → Leaves.Source
occurrenceBlock149 [] = Cook.constant true
occurrenceBlock149 (b ∷ bs) =
  Cook.conjunction (occurrenceFragment149 b) (occurrenceBlock149 bs)

occurrencePad149 : Nat → Leaves.Source → Leaves.Source
occurrencePad149 zero f = f
occurrencePad149 (suc m) f =
  Cook.conjunction (Cook.constant true) (occurrencePad149 m f)

private
  pinOne149 : Leaves.Source
  pinOne149 =
    Cook.conjunction
      (Cook.disjunction (Cook.formulaVar (suc zero)) (Cook.constant false))
      (Cook.disjunction (Cook.negate (Cook.formulaVar (suc zero)))
        (Cook.constant true))

  assignment149 : Cook.Assignment
  assignment149 zero = false
  assignment149 (suc n) = true

  blockTrue149 : ∀ bs a → Cook.evaluate (occurrenceBlock149 bs) a ≡ true
  blockTrue149 [] a = refl
  blockTrue149 (false ∷ bs) a = blockTrue149 bs a
  blockTrue149 (true ∷ bs) a = blockTrue149 bs a

  padTrue149 : ∀ m f a →
    Cook.evaluate (occurrencePad149 m f) a ≡ Cook.evaluate f a
  padTrue149 zero f a = refl
  padTrue149 (suc m) f a = padTrue149 m f a

  padVariables149 : ∀ m f →
    K.formulaVariables (occurrencePad149 m f) ≡ K.formulaVariables f
  padVariables149 zero f = refl
  padVariables149 (suc m) f = padVariables149 m f

  projectAppend149 : ∀ xs ys a →
    K.projectBits (xs L.++ ys) a ≡
      (K.projectBits xs a L.++ K.projectBits ys a)
  projectAppend149 [] ys a = refl
  projectAppend149 (x ∷ xs) ys a =
    cong (a x ∷_) (projectAppend149 xs ys a)

  blockProject149 : ∀ bs →
    K.projectBits (K.formulaVariables (occurrenceBlock149 bs)) assignment149 ≡ bs
  blockProject149 [] = refl
  blockProject149 (false ∷ bs) = cong (false ∷_) (blockProject149 bs)
  blockProject149 (true ∷ bs) = cong (true ∷_) (blockProject149 bs)

occurrenceSource149 : Nat → Leaves.Word → Leaves.Word → Leaves.Source
occurrenceSource149 m a b =
  Cook.conjunction (polarityPin false)
    (Cook.conjunction pinOne149
      (Cook.conjunction (occurrenceBlock149 a)
        (occurrencePad149 m (occurrenceBlock149 b))))

occurrenceSourceSat149 : ∀ m a b → Cook.Satisfiable (occurrenceSource149 m a b)
occurrenceSourceSat149 m a b = Cook.satisfyingAssignment assignment149 proof
  where
    proof : Cook.evaluate (occurrenceSource149 m a b) assignment149 ≡ true
    proof rewrite blockTrue149 a assignment149
      | padTrue149 m (occurrenceBlock149 b) assignment149
      | blockTrue149 b assignment149 = refl

occurrenceHistory149 : Leaves.Word → Leaves.Word → Leaves.Word
occurrenceHistory149 a b = false ∷ false ∷ true ∷ true ∷ (a L.++ b)

occurrenceProjection149 : ∀ m a b →
  K.projectBits (K.formulaVariables (occurrenceSource149 m a b))
    assignment149 ≡ occurrenceHistory149 a b
occurrenceProjection149 m a b
  rewrite padVariables149 m (occurrenceBlock149 b)
        | projectAppend149 (K.formulaVariables (occurrenceBlock149 a))
            (K.formulaVariables (occurrenceBlock149 b)) assignment149
        | blockProject149 a | blockProject149 b = refl

-- The original verifier accepts the source-projected history. Uniqueness
-- follows mathematically from both pins and consistency; native uniqueness
-- and physical crossing counting are not proved by this source addition.
occurrenceVerified149 : ∀ m a b →
  Leaves.verify (occurrenceSource149 m a b) (just (occurrenceHistory149 a b))
    ≡ true
occurrenceVerified149 m a b =
  trans
    (cong (λ w → Leaves.verify f (just w)) (sym (occurrenceProjection149 m a b)))
    (OriginalVerifier.verifyCompactCookBitsComplete f
      (proj₂ (K.cookSatisfiableToCompact f (occurrenceSourceSat149 m a b))))
  where
    f = occurrenceSource149 m a b

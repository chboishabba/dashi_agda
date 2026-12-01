module DASHI.ComputerScience.HyperfabricFractranIntegerRealizationExact where

-- Actual positive-integer fraction emission and literal divisibility scan.
-- Classical fundamental theorem of arithmetic is the remaining generic
-- numeric bridge; do not infer it from typed prime names or finite SSP.
-- Conway FRACTRAN / Dudenhefner CM2 / DASHI application attribution
-- follows HyperfabricFractranCompilerExact.

open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Data.Nat.Divisibility using (_∣_; _∣?_; m∣n⇒n≡m*quotient)
open import Relation.Nullary.Decidable.Core using (yes; no)
import DASHI.Foundations.PrimorialFactorAddressConcrete as Prime
import DASHI.ComputerScience.HyperfabricBalancedCounterExact as B
import DASHI.ComputerScience.HyperfabricFractranCompilerExact as F
import DASHI.ComputerScience.HyperfabricBalancedExecutionExact as E
import DASHI.ComputerScience.HyperfabricUniversalHistoryExact as C
import DASHI.Programmes.FRACDASHNumericInterpreterTargetExact as Ordered

record Fraction : Set where
  constructor fraction
  field
    num den : Nat
open Fraction public

-- A finite compilation uses only finitely many distinct addresses from
-- this atlas (including out-of-program destinations). It is not bounded
-- by the existing SSP15 table.
module Numeric (controlPrime : Nat → F.Phase → Nat) where

  raw : F.State → Nat
  raw s = controlPrime (F.pc s) (F.phase s) *
    (Prime.pow 2 (B.decode (F.a s)) * Prime.pow 3 (B.decode (F.b s)))

  emit : F.Rule → Fraction
  emit r = fraction
    (controlPrime (F.targetPC r) (F.targetPhase r) *
      (Prime.pow 2 (F.growACount (F.effect r)) * Prime.pow 3 (F.growBCount (F.effect r))))
    (controlPrime (F.sourcePC r) (F.sourcePhase r) *
      (Prime.pow 2 (F.takeACount (F.effect r)) * Prime.pow 3 (F.takeBCount (F.effect r))))

  emitAll : List F.Rule → List Fraction
  emitAll [] = []
  emitAll (r ∷ rs) = emit r ∷ emitAll rs

  program : C.Program → List Fraction
  program p = emitAll (F.compile p)

  -- This is the literal FRACTRAN definition: scan ordered fractions,
  -- accept denominator divisibility of the numerator product. It is
  -- valid even when written with unreduced fractions.
  numericStep : List Fraction → Nat → Maybe Nat
  numericStep [] n = nothing
  numericStep (f ∷ fs) n with den f ∣? (n * num f)
  ... | yes d = just (_∣_.quotient d)
  ... | no _ = numericStep fs n

  data In (r : F.Rule) : List F.Rule → Set where
    here : ∀ {rs} → In r (r ∷ rs)
    there : ∀ {x rs} → In r rs → In r (x ∷ rs)

  -- Remaining numeric authority, expressed over the ACTUAL emitted
  -- fractions and raw positive-integer states. No proof from a tag alone.
  record PrimeArithmetic (rs : List F.Rule) : Set₁ where
    field
      positiveRaw : (s : F.State) → 0 < raw s
      distinctControl : (q k : Nat) (ph kh : F.Phase) →
        controlPrime q ph ≡ controlPrime k kh → (q ≡ k) × (ph ≡ kh)
      rawInjective : (s t : F.State) → raw s ≡ raw t → s ≡ t
      guardToDivides : (s : F.State) (r : F.Rule) → In r rs → F.Applies s r →
        den (emit r) ∣ (raw s * num (emit r))
      dividesToGuard : (s : F.State) (r : F.Rule) → In r rs →
        den (emit r) ∣ (raw s * num (emit r)) → F.Applies s r
      quotientExact : (s : F.State) (r : F.Rule) →
        In r rs → (d : den (emit r) ∣ (raw s * num (emit r))) →
        _∣_.quotient d ≡ raw (F.apply s r)

  -- With the exact arithmetic lemma supplied, the *actual* ordered
  -- numeric scan agrees with the native exponent scan for any rule list
  -- satisfying its arithmetic hypotheses, not just a bounded fixture.
  scanCorrect : ∀ {all} → PrimeArithmetic all → (rs : List F.Rule) (s : F.State) →
    ((r : F.Rule) → In r rs → In r all) →
    numericStep (emitAll rs) (raw s) ≡ E.mapMaybe raw (F.scan rs s)
  scanCorrect proof [] s include = refl
  scanCorrect proof (r ∷ rs) s include
    with den (emit r) ∣? (raw s * num (emit r))
  ... | yes d rewrite PrimeArithmetic.dividesToGuard proof s r (include r here) d =
    cong just (PrimeArithmetic.quotientExact proof s r (include r here) d)
  ... | no blocked with F.enabled s r in eq
  ...   | true = ⊥-elim (blocked (PrimeArithmetic.guardToDivides proof s r (include r here) eq))
  ...   | false = scanCorrect proof rs s (λ r ix → include r (there ix))

  stepCorrect : (p : C.Program) → PrimeArithmetic (F.compile p) → (s : F.State) →
    numericStep (program p) (raw s) ≡ E.mapMaybe raw (F.step p s)
  stepCorrect p proof s = scanCorrect proof (F.compile p) s (λ r ix → ix)


  module Whole (p : C.Program) (proof : PrimeArithmetic (F.compile p)) where
    module Native = C.Partial F.State (F.step p)
    module Integer = C.Partial Nat (numericStep (program p))

    liftCorrect : (s : Maybe F.State) →
      Integer.liftStep (E.mapMaybe raw s) ≡ E.mapMaybe raw (Native.liftStep s)
    liftCorrect nothing = refl
    liftCorrect (just s) = stepCorrect p proof s

    allTime : (s : F.State) (n : Nat) →
      Integer.at (raw s) n ≡ E.mapMaybe raw (Native.at s n)
    allTime s zero = refl
    allTime s (suc n) =
      trans (cong Integer.liftStep (allTime s n)) (liftCorrect (Native.at s n))

    wholeAt : (s : F.State) (n : Nat) →
      Integer.H.pointAt (Integer.whole (raw s)) n ≡ E.mapMaybe raw (Native.at s n)
    wholeAt s n = trans (Integer.encloseAt (raw s) n) (allTime s n)

    mapNothingReflects : (m : Maybe F.State) → E.mapMaybe raw m ≡ nothing → m ≡ nothing
    mapNothingReflects nothing eq = refl
    mapNothingReflects (just s) ()

    haltForward : ∀ {s} → Native.Halts s → Integer.Halts (raw s)
    haltForward {s} (n , eq) = n , trans (allTime s n) (cong (E.mapMaybe raw) eq)

    haltBackward : ∀ {s} → Integer.Halts (raw s) → Native.Halts s
    haltBackward {s} (n , eq) =
      n , mapNothingReflects (Native.at s n) (trans (sym (allTime s n)) eq)

    divergesForward : ∀ {s} → Native.Diverges s → Integer.Diverges (raw s)
    divergesForward {s} live =
      Integer.noHaltImpliesDivergence {seed = raw s}
        (λ halted → Native.divergenceExcludesHalt {seed = s} live (haltBackward {s} halted))

    divergesBackward : ∀ {s} → Integer.Diverges (raw s) → Native.Diverges s
    divergesBackward {s} live =
      Native.noHaltImpliesDivergence {seed = s}
        (λ halted → Integer.divergenceExcludesHalt {seed = raw s} live (haltForward {s} halted))

    mapJustReflects : (m : Maybe F.State) (t : F.State) →
      E.mapMaybe raw m ≡ just (raw t) → m ≡ just t
    mapJustReflects nothing t ()
    mapJustReflects (just s) t eq =
      cong just (PrimeArithmetic.rawInjective proof s t (F.justInjective eq))

    outputAtForward : (s t : F.State) (n : Nat) →
      Native.at s n ≡ just t → Integer.at (raw s) n ≡ just (raw t)
    outputAtForward s t n eq = trans (allTime s n) (cong (E.mapMaybe raw) eq)

    outputAtBackward : (s t : F.State) (n : Nat) →
      Integer.at (raw s) n ≡ just (raw t) → Native.at s n ≡ just t
    outputAtBackward s t n eq = mapJustReflects (Native.at s n) t
      (trans (sym (allTime s n)) eq)

module DASHI.ComputerScience.HyperfabricFractranPrimeArithmeticExact where

-- Actual inhabitant of the prior numeric FRACTRAN proof interface.
-- Reuse Euclid prime atlas, stdlib factorisation uniqueness, balanced
-- counter BIDI, and the compiled guarded-update law. No postulates.
-- Classical prime arithmetic and Conway FRACTRAN retain attribution;
-- DASHI application proof source, not kernel acceptance.

open import DASHI.Core.Prelude
open import Data.Nat.Base using (NonZero; ≢-nonZero; >-nonZero⁻¹)
open import Data.Nat.Divisibility using (_∣_; divides; m∣n⇒n≡m*quotient)
open import Relation.Nullary.Decidable using (from-yes)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:*_; con; _:=_)
import Data.Nat.Primality as P
import Data.Nat.ListAction as Prod
import Data.List.Relation.Unary.All as All
import DASHI.ComputerScience.HyperfabricFreshPrimeAtlasExact as A
import DASHI.ComputerScience.HyperfabricPrimeMultiplicityExact as V
import DASHI.ComputerScience.HyperfabricFractranCompilerExact as F
import DASHI.ComputerScience.HyperfabricFractranIntegerRealizationExact as I
import DASHI.ComputerScience.HyperfabricBalancedCounterExact as B
import DASHI.ComputerScience.HyperfabricUniversalHistoryExact as C
import DASHI.ComputerScience.HyperfabricCM2UniversalityAdapterExact as CM
import DASHI.ComputerScience.HyperfabricBalancedExecutionExact as E
import DASHI.Foundations.PrimorialFactorAddressConcrete as Pow

module ForAtlas (atlas : A.CertifiedControlAtlas) where
  open A.CertifiedControlAtlas atlas

  module N = I.Numeric controlPrime

  prime3 : P.Prime 3
  prime3 = from-yes (P.prime? 3)

  record Code : Set where
    constructor code
    field
      address : Nat
      ph : F.Phase
      ea eb : Nat
  open Code public

  tag : Code → Nat
  tag c = controlPrime (address c) (ph c)

  rawCode : F.State → Code
  rawCode s = code (F.pc s) (F.phase s) (B.decode (F.a s)) (B.decode (F.b s))

  numCode : F.Rule → Code
  numCode r = code (F.targetPC r) (F.targetPhase r)
    (F.growACount (F.effect r)) (F.growBCount (F.effect r))

  denCode : F.Rule → Code
  denCode r = code (F.sourcePC r) (F.sourcePhase r)
    (F.takeACount (F.effect r)) (F.takeBCount (F.effect r))

  value : Code → Nat
  value c = tag c * (Pow.pow 2 (ea c) * Pow.pow 3 (eb c))

  factors : Code → List Nat
  factors c = tag c ∷ V.append (V.repeat 2 (ea c)) (V.repeat 3 (eb c))

  certified : (c : Code) → All.All P.Prime (factors c)
  certified c = All._∷_ (controlIsPrime (address c) (ph c))
    (V.allAppend (V.allRepeat 2 (ea c) P.prime[2]) (V.allRepeat 3 (eb c) prime3))

  repeatProduct : (p n : Nat) → Prod.product (V.repeat p n) ≡ Pow.pow p n
  repeatProduct p zero = refl
  repeatProduct p (suc n) rewrite repeatProduct p n = refl

  valueExact : (c : Code) → Prod.product (factors c) ≡ value c
  valueExact c = cong (tag c *_)
    (trans (V.productAppend (V.repeat 2 (ea c)) (V.repeat 3 (eb c)))
      (cong₂ _*_ (repeatProduct 2 (ea c)) (repeatProduct 3 (eb c))))

  valueNonzero : (c : Code) → value c ≡ zero → ⊥
  valueNonzero c eq = V.productNonzero (factors c) (certified c) (trans (valueExact c) eq)

  valuePositive : (c : Code) → 0 < value c
  valuePositive c = >-nonZero⁻¹ (value c) {{≢-nonZero (valueNonzero c)}}

  notTwo : (c : Code) → 2 ≡ tag c → ⊥
  notTwo c = <⇒≢ (<-trans (n<1+n 2) (controlAboveThree (address c) (ph c)))

  notThree : (c : Code) → 3 ≡ tag c → ⊥
  notThree c = <⇒≢ (controlAboveThree (address c) (ph c))

  countA : (c : Code) → V.count 2 (factors c) ≡ ea c
  countA c rewrite V.markApart 2 (tag c) (notTwo c)
    | V.countAppend 2 (V.repeat 2 (ea c)) (V.repeat 3 (eb c))
    | V.countRepeatSelf 2 (ea c) | V.countRepeatApart 2 3 (eb c) (λ ())
    | +-identityʳ (ea c) = refl

  countB : (c : Code) → V.count 3 (factors c) ≡ eb c
  countB c rewrite V.markApart 3 (tag c) (notThree c)
    | V.countAppend 3 (V.repeat 2 (ea c)) (V.repeat 3 (eb c))
    | V.countRepeatApart 3 2 (ea c) (λ ()) | V.countRepeatSelf 3 (eb c) = refl

  countTag : (p c : Code) → V.count (tag p) (factors c) ≡ V.mark (tag p) (tag c)
  countTag p c rewrite V.countAppend (tag p) (V.repeat 2 (ea c)) (V.repeat 3 (eb c))
    | V.countRepeatApart (tag p) 2 (ea c) (λ eq → notTwo p (sym eq))
    | V.countRepeatApart (tag p) 3 (eb c) (λ eq → notThree p (sym eq))
    | +-identityʳ (V.mark (tag p) (tag c)) = refl

  equalCount : (p : Nat) (x y : Code) → value x ≡ value y →
    V.count p (factors x) ≡ V.count p (factors y)
  equalCount p x y eq = V.sameProductCount p (factors x) (factors y)
    (certified x) (certified y)
    (trans (valueExact x) (trans eq (sym (valueExact y))))

  equalA : (x y : Code) → value x ≡ value y → ea x ≡ ea y
  equalA x y eq = trans (sym (countA x)) (trans (equalCount 2 x y eq) (countA y))

  equalB : (x y : Code) → value x ≡ value y → eb x ≡ eb y
  equalB x y eq = trans (sym (countB x)) (trans (equalCount 3 x y eq) (countB y))

  equalTag : (x y : Code) → value x ≡ value y → tag x ≡ tag y
  equalTag x y eq = V.markPositive (tag x) (tag y)
    (subst (1 ≤_) markOne ≤-refl)
    where
    markOne : 1 ≡ V.mark (tag x) (tag y)
    markOne = trans (sym (V.markSelf (tag x)))
      (trans (sym (countTag x x)) (trans (equalCount (tag x) x y eq) (countTag x y)))

  stateInjective : (s t : F.State) → N.raw s ≡ N.raw t → s ≡ t
  stateInjective s@(F.state q ph a b) t@(F.state k kh x y) eq
    with controlInjective q k ph kh (equalTag (rawCode s) (rawCode t) eq)
  ... | refl , refl
    rewrite B.decodeInjective a x (equalA (rawCode s) (rawCode t) eq)
          | B.decodeInjective b y (equalB (rawCode s) (rawCode t) eq) = refl

  -- One denominator's prime multiplicities cannot exceed those of the
  -- literal numerator product. The quotient factors are the residual.
  dividesCounts : (p : Nat) (d x y : Code) → value d ∣ (value x * value y) →
    V.count p (factors d) ≤ V.count p (factors x) + V.count p (factors y)
  dividesCounts p d x y div =
    subst (V.count p (factors d) ≤_) (V.countAppend p (factors x) (factors y))
      (V.dividesCount p (factors d) (V.append (factors x) (factors y))
        (certified d) (V.allAppend (certified x) (certified y)) listDiv)
    where
    targetProduct : Prod.product (V.append (factors x) (factors y)) ≡ value x * value y
    targetProduct = trans (V.productAppend (factors x) (factors y))
      (cong₂ _*_ (valueExact x) (valueExact y))

    listDiv : Prod.product (factors d) ∣ Prod.product (V.append (factors x) (factors y))
    listDiv = subst (Prod.product (factors d) ∣_) (sym targetProduct)
      (subst (_∣ (value x * value y)) (sym (valueExact d)) div)

  boundsA : (d x y : Code) → value d ∣ (value x * value y) → ea d ≤ ea x + ea y
  boundsA d x y div = subst (ea d ≤_) (cong₂ _+_ (countA x) (countA y))
    (subst (_≤ (V.count 2 (factors x) + V.count 2 (factors y))) (countA d)
      (dividesCounts 2 d x y div))

  boundsB : (d x y : Code) → value d ∣ (value x * value y) → eb d ≤ eb x + eb y
  boundsB d x y div = subst (eb d ≤_) (cong₂ _+_ (countB x) (countB y))
    (subst (_≤ (V.count 3 (factors x) + V.count 3 (factors y))) (countB d)
      (dividesCounts 3 d x y div))

  noTagCancellation : (r : F.Rule) → F.DifferentPhase r → tag (denCode r) ≡ tag (numCode r) → ⊥
  noTagCancellation r different eq = different
    (proj₂ (controlInjective (F.sourcePC r) (F.targetPC r) (F.sourcePhase r) (F.targetPhase r) eq))

  activeTag : (s : F.State) (r : F.Rule) → F.DifferentPhase r →
    I.den (N.emit r) ∣ (N.raw s * I.num (N.emit r)) →
    tag (denCode r) ≡ tag (rawCode s)
  activeTag s r different div = V.markPositive (tag d) (tag x) bound
    where
    d = denCode r
    x = rawCode s
    y = numCode r
    p = tag d

    lhs : V.count p (factors d) ≡ 1
    lhs = trans (countTag d d) (V.markSelf p)

    rhs : V.count p (factors x) + V.count p (factors y) ≡ V.mark p (tag x)
    rhs = trans (cong₂ _+_ (countTag d x)
      (trans (countTag d y) (V.markApart p (tag y) (noTagCancellation r different))))
      (+-identityʳ (V.mark p (tag x)))

    bound : 1 ≤ V.mark p (tag x)
    bound = subst (1 ≤_) rhs
      (subst (_≤ (V.count p (factors x) + V.count p (factors y))) lhs
        (dividesCounts p d x y div))

  guardFromBounds : (e : F.Effect) (s : F.State) →
    F.takeACount e ≤ B.decode (F.a s) + F.growACount e →
    F.takeBCount e ≤ B.decode (F.b s) + F.growBCount e →
    F.guard e s ≡ true
  guardFromBounds F.keep s a b = refl
  guardFromBounds F.growA s a b = refl
  guardFromBounds F.growB s a b = refl
  guardFromBounds F.takeA (F.state q ph B.empty y) () b
  guardFromBounds F.takeA (F.state q ph (B.positive x) y) a b = refl
  guardFromBounds F.takeB (F.state q ph x B.empty) a ()
  guardFromBounds F.takeB (F.state q ph x (B.positive y)) a b = refl

  phaseRefl : (ph : F.Phase) → F.phaseEq ph ph ≡ true
  phaseRefl F.boundary = refl
  phaseRefl F.first = refl
  phaseRefl F.second = refl

  enableFromParts : (s : F.State) (r : F.Rule) →
    F.pc s ≡ F.sourcePC r → F.phase s ≡ F.sourcePhase r →
    F.guard (F.effect r) s ≡ true → F.Applies s r
  enableFromParts s r pcEq phEq g
    rewrite pcEq | phEq | F.natRefl (F.sourcePC r) | phaseRefl (F.sourcePhase r) | g = refl

  dividesGuard : (s : F.State) (r : F.Rule) → F.DifferentPhase r →
    I.den (N.emit r) ∣ (N.raw s * I.num (N.emit r)) → F.Applies s r
  dividesGuard s r different div =
    enableFromParts s r (proj₁ pairEq) (proj₂ pairEq)
      (guardFromBounds (F.effect r) s
        (boundsA (denCode r) (rawCode s) (numCode r) div)
        (boundsB (denCode r) (rawCode s) (numCode r) div))
    where
    pairEq = controlInjective (F.pc s) (F.sourcePC r) (F.phase s) (F.sourcePhase r)
      (sym (activeTag s r different div))

  -- Group multiplication by control, 2-adic and 3-adic lanes; this is
  -- ordinary commutative semiring rearrangement, not an oracle.
  groupProduct : (q r a b c d : Nat) →
    (q * (a * b)) * (r * (c * d)) ≡ (q * r) * ((a * c) * (b * d))
  groupProduct = solve 6 (λ q r a b c d →
    (q :* (a :* b)) :* (r :* (c :* d)) := (q :* r) :* ((a :* c) :* (b :* d))) refl

  powAdd : (p a b : Nat) → Pow.pow p (a + b) ≡ Pow.pow p a * Pow.pow p b
  powAdd p zero b = sym (*-identityˡ (Pow.pow p b))
  powAdd p (suc a) b rewrite powAdd p a b | *-assoc p (Pow.pow p a) (Pow.pow p b) = refl

  combineValue : (x y : Code) → value x * value y ≡
    (tag x * tag y) * (Pow.pow 2 (ea x + ea y) * Pow.pow 3 (eb x + eb y))
  combineValue x y = trans
    (groupProduct (tag x) (tag y) (Pow.pow 2 (ea x)) (Pow.pow 3 (eb x))
      (Pow.pow 2 (ea y)) (Pow.pow 3 (eb y)))
    (cong ((tag x * tag y) *_) (cong₂ _*_ (sym (powAdd 2 (ea x) (ea y)))
      (sym (powAdd 3 (eb x) (eb y)))))

  tagBalance : (s : F.State) (r : F.Rule) → F.Applies s r →
    tag (rawCode s) * tag (numCode r) ≡ tag (rawCode (F.apply s r)) * tag (denCode r)
  tagBalance s r yes rewrite F.sourcePCExact s r yes | F.sourcePhaseExact s r yes =
    *-comm (tag (denCode r)) (tag (numCode r))

  productBalance : (s : F.State) (r : F.Rule) → F.Applies s r →
    N.raw s * I.num (N.emit r) ≡ N.raw (F.apply s r) * I.den (N.emit r)
  productBalance s r yes =
    trans (combineValue (rawCode s) (numCode r))
      (trans (cong₂ _*_ (tagBalance s r yes)
        (cong₂ _*_ (cong (Pow.pow 2) (sym (F.balanceA (F.effect r) s (F.guardExact s r yes))))
          (cong (Pow.pow 3) (sym (F.balanceB (F.effect r) s (F.guardExact s r yes))))))
        (sym (combineValue (rawCode (F.apply s r)) (denCode r))))

  guardDivides : (s : F.State) (r : F.Rule) → F.Applies s r →
    I.den (N.emit r) ∣ (N.raw s * I.num (N.emit r))
  guardDivides s r yes = divides (N.raw (F.apply s r)) (productBalance s r yes)

  quotientCorrect : (s : F.State) (r : F.Rule) → F.DifferentPhase r →
    (div : I.den (N.emit r) ∣ (N.raw s * I.num (N.emit r))) →
    _∣_.quotient div ≡ N.raw (F.apply s r)
  quotientCorrect s r different div =
    *-cancelˡ-≡ (_∣_.quotient div) (N.raw (F.apply s r)) (I.den (N.emit r))
      {{≢-nonZero (valueNonzero (denCode r))}}
      (trans (sym (m∣n⇒n≡m*quotient div))
        (trans (productBalance s r (dividesGuard s r different div))
          (*-comm (N.raw (F.apply s r)) (I.den (N.emit r)))))

  memberDifferent : ∀ {r rs} → N.In r rs → F.AllDifferent rs → F.DifferentPhase r
  memberDifferent N.here (head , tail) = head
  memberDifferent (N.there ix) (head , tail) = memberDifferent ix tail

  -- The actual prior arithmetic interface, populated for every compiler
  -- output. The dependency on different phase is paid by allCompiledDifferent.
  canonicalPrimeArithmetic : (p : C.Program) → N.PrimeArithmetic (F.compile p)
  canonicalPrimeArithmetic p = record
    { positiveRaw = λ s → valuePositive (rawCode s)
    ; distinctControl = controlInjective
    ; rawInjective = stateInjective
    ; guardToDivides = λ s r ix yes → guardDivides s r yes
    ; dividesToGuard = λ s r ix div → dividesGuard s r
        (memberDifferent ix (F.allCompiledDifferent zero p)) div
    ; quotientExact = λ s r ix div → quotientCorrect s r
        (memberDifferent ix (F.allCompiledDifferent zero p)) div
    }

  module Whole (p : C.Program) = N.Whole p (canonicalPrimeArithmetic p)



  -- Compose the concrete integer interpreter with the actual CM2
  -- compiler at the microclock 2n. No additional arithmetic premise.
  module CM2 (p : CM.CM2Program) where
    module S = F.Simulation p
    module W = Whole (CM.compile p)

    rawEncode : C.Config → Nat
    rawEncode s = N.raw (F.encode s)

    mapCompose : (s : Maybe C.Config) →
      E.mapMaybe N.raw (E.mapMaybe F.encode s) ≡ E.mapMaybe rawEncode s
    mapCompose nothing = refl
    mapCompose (just s) = refl

    boundary : (s : C.Config) (n : Nat) →
      W.Integer.at (rawEncode s) (S.double n) ≡ E.mapMaybe rawEncode (S.Source.at s n)
    boundary s n =
      trans (W.allTime (F.encode s) (S.double n))
        (trans (cong (E.mapMaybe N.raw) (S.microBoundary s n))
               (mapCompose (S.Source.at s n)))

    wholeBoundary : (s : C.Config) (n : Nat) →
      W.Integer.H.pointAt (W.Integer.whole (rawEncode s)) (S.double n) ≡
      E.mapMaybe rawEncode (S.Source.at s n)
    wholeBoundary s n =
      trans (W.Integer.encloseAt (rawEncode s) (S.double n)) (boundary s n)

    haltsForward : ∀ {s} → S.Source.Halts s → W.Integer.Halts (rawEncode s)
    haltsForward {s} h = W.haltForward {s = F.encode s} (S.sourceHaltToMicro {s} h)

    haltsBackward : ∀ {s} → W.Integer.Halts (rawEncode s) → S.Source.Halts s
    haltsBackward {s} h = S.microHaltToSource {s} (W.haltBackward {s = F.encode s} h)

    divergesForward : ∀ {s} → S.Source.Diverges s → W.Integer.Diverges (rawEncode s)
    divergesForward {s} h =
      W.divergesForward {s = F.encode s} (S.sourceDivergesToMicro {s} h)

    divergesBackward : ∀ {s} → W.Integer.Diverges (rawEncode s) → S.Source.Diverges s
    divergesBackward {s} h =
      S.microDivergesToSource {s} (W.divergesBackward {s = F.encode s} h)

    outputAtForward : (s t : C.Config) (n : Nat) →
      S.Source.at s n ≡ just t →
      W.Integer.at (rawEncode s) (S.double n) ≡ just (rawEncode t)
    outputAtForward s t n eq = trans (boundary s n) (cong (E.mapMaybe rawEncode) eq)

    rawEncodeInjective : (s t : C.Config) → rawEncode s ≡ rawEncode t → s ≡ t
    rawEncodeInjective s t eq =
      F.justInjective
        (trans (sym (F.decodeEncode s))
          (trans (cong F.decode (stateInjective (F.encode s) (F.encode t) eq))
                 (F.decodeEncode t)))

    mapReflect : (m : Maybe C.Config) (t : C.Config) →
      E.mapMaybe rawEncode m ≡ just (rawEncode t) → m ≡ just t
    mapReflect nothing t ()
    mapReflect (just s) t eq = cong just (rawEncodeInjective s t (F.justInjective eq))

    outputAtBackward : (s t : C.Config) (n : Nat) →
      W.Integer.at (rawEncode s) (S.double n) ≡ just (rawEncode t) →
      S.Source.at s n ≡ just t
    outputAtBackward s t n eq = mapReflect (S.Source.at s n) t
      (trans (sym (boundary s n)) eq)

module Canonical = ForAtlas A.canonicalControlAtlas
open Canonical public

module DASHI.Cognition.PNF.X369CompositeR4FeatureMetricExact where

-- Original Leech-LILA: Anatolii Kornienko. DASHI source extension.
-- Reuse the original directed polynomial, not a new action hypothesis.
-- Integer source algebra; real/FP realization is a separate obligation.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Integer using (ℤ; +_; _+_; _*_; _-_; ∣_∣)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:-_; _:*_; con; _:=_)
open import Relation.Binary.PropositionalEquality using (trans; sym; cong; cong₂)
import DASHI.Cognition.PNF.X369OriginalDirectedTriadC3PolynomialCandidate as O

absZ : ℤ → ℤ
absZ a = + ∣ a ∣

qPlus : ∀ a b c → O.qTriad b c a ≡ O.qTriad a b c
qPlus a b c =
  solve 3
    (λ a b c →
      ((((((b :* b) :+ (c :* c)) :+ (a :* a)) :- (b :* c)) :- (c :* a)) :- (a :* b))
      := ((((((a :* a) :+ (b :* b)) :+ (c :* c)) :- (a :* b)) :- (b :* c)) :- (c :* a)))
    refl a b c

qMinus : ∀ a b c → O.qTriad c a b ≡ O.qTriad a b c
qMinus a b c = trans (qPlus b c a) (qPlus a b c)

record Triad : Set where
  constructor triad
  field x0 x1 x2 : ℤ
open Triad

q : Triad → ℤ
q (triad a b c) = O.qTriad a b c

turn : O.OriginalMixedOrientation → Triad → Triad
turn O.originalForward (triad a b c) = triad b c a
turn O.originalReverse (triad a b c) = triad c a b

qTurn : ∀ o x → q (turn o x) ≡ q x
qTurn O.originalForward (triad a b c) = qPlus a b c
qTurn O.originalReverse (triad a b c) = qMinus a b c

-- Any deterministic gate depending only on the complete q-vector and a
-- fixed base mask is invariant under independently chosen triad turns.
record Marked : Set where
  constructor marked
  field orientation : O.OriginalMixedOrientation
        source : Triad
open Marked

beforeQ afterQ : List Marked → List ℤ
beforeQ [] = []
beforeQ (m ∷ ms) = q (source m) ∷ beforeQ ms
afterQ [] = []
afterQ (m ∷ ms) = q (turn (orientation m) (source m)) ∷ afterQ ms

qVectorInvariant : ∀ ms → afterQ ms ≡ beforeQ ms
qVectorInvariant [] = refl
qVectorInvariant (m ∷ ms) =
  cong₂ _∷_ (qTurn (orientation m) (source m)) (qVectorInvariant ms)

gateInvariant : ∀ {A : Set} (gate : List ℤ → A) ms →
  gate (afterQ ms) ≡ gate (beforeQ ms)
gateInvariant gate ms = cong gate (qVectorInvariant ms)

absTriad : Triad → Triad
absTriad (triad a b c) = triad (absZ a) (absZ b) (absZ c)

absTurn : ∀ o x → absTriad (turn o x) ≡ turn o (absTriad x)
absTurn O.originalForward (triad a b c) = refl
absTurn O.originalReverse (triad a b c) = refl

rawEnergy : O.OriginalMixedOrientation → Triad → ℤ
rawEnergy O.originalForward (triad a b c) =
  O.square (b - a) + O.square (c - b) + O.square (a - c)
rawEnergy O.originalReverse (triad a b c) =
  O.square (c - a) + O.square (a - b) + O.square (b - c)

rawFactors : ∀ o x → rawEnergy o x ≡ (+ 2) * q x
rawFactors O.originalForward (triad a b c) = O.rawTriadRotation a b c
rawFactors O.originalReverse (triad a b c) = O.rawTriadInverseRotation a b c

directedEnergy : O.OriginalMixedOrientation → Triad → Triad → ℤ
directedEnergy o (triad a b c) (triad A B C) =
  O.originalBlockMixed o (O.originalExpertTriad a b c A B C)

directedFactors : ∀ o x h → directedEnergy o x h ≡ (+ 2) * q x * q h
directedFactors O.originalForward (triad a b c) (triad A B C) =
  O.originalDirectedTriadC3DisplacementSquaredFactors a b c A B C
directedFactors O.originalReverse (triad a b c) (triad A B C) =
  O.originalDirectedInverseC3DisplacementSquaredFactors a b c A B C

-- The source residual phase is selected before the intervention.
-- Gate invariance above means that the same phase applies after it.
-- Independent cyclic rotations commute; the directed energy is that
-- of applying the external orientation to the already phased x.
composite : O.OriginalMixedOrientation → O.OriginalMixedOrientation →
  Triad → Triad → ℤ
composite o p x h = rawEnergy o (absTriad x) + directedEnergy o (turn p x) h

compositeFactors : ∀ o p x h →
  composite o p x h ≡ ((+ 2) * q (absTriad x)) + ((+ 2) * q x * q h)
compositeFactors o p x h =
  cong₂ _+_ (rawFactors o (absTriad x))
    (trans (directedFactors o (turn p x) h)
      (cong (λ v → (+ 2) * v * q h) (qTurn p x)))

compositeMixedEqualsCoherent : ∀ o p x h →
  composite o p x h ≡ composite O.originalForward p x h
compositeMixedEqualsCoherent o p x h =
  trans (compositeFactors o p x h)
    (sym (compositeFactors O.originalForward p x h))

c2Composite : O.OriginalMixedOrientation → Triad → ℤ
c2Composite o x = rawEnergy o (absTriad x) + rawEnergy o (absTriad x)

c2MixedEqualsCoherent : ∀ o x →
  c2Composite o x ≡ c2Composite O.originalForward x
c2MixedEqualsCoherent o x =
  cong₂ _+_ e e
  where
  e : rawEnergy o (absTriad x) ≡ rawEnergy O.originalForward (absTriad x)
  e = trans (rawFactors o (absTriad x))
            (sym (rawFactors O.originalForward (absTriad x)))

-- Sum over any finite number of source/history blocks, arbitrary mask.
record Block : Set where
  constructor block
  field external phase : O.OriginalMixedOrientation
        activation history : Triad
open Block

mixedTotal coherentTotal : List Block → ℤ
mixedTotal [] = (+ 0)
mixedTotal (b ∷ bs) =
  composite (external b) (phase b) (activation b) (history b) + mixedTotal bs
coherentTotal [] = (+ 0)
coherentTotal (b ∷ bs) =
  composite O.originalForward (phase b) (activation b) (history b) + coherentTotal bs

mixedTotalEqualsCoherent : ∀ bs → mixedTotal bs ≡ coherentTotal bs
mixedTotalEqualsCoherent [] = refl
mixedTotalEqualsCoherent (b ∷ bs) =
  cong₂ _+_ (compositeMixedEqualsCoherent (external b) (phase b) (activation b) (history b))
            (mixedTotalEqualsCoherent bs)

-- Source unary invariants contribute zero under ideal cyclic turns;
-- this module handles the nonzero absolute and directed summands.
-- No equality of learned logits, top-k, softmax or histories follows.

-- Exact commuting external and internal phase actions.
turnCommutes : ∀ o p x → turn o (turn p x) ≡ turn p (turn o x)
turnCommutes O.originalForward O.originalForward (triad a b c) = refl
turnCommutes O.originalForward O.originalReverse (triad a b c) = refl
turnCommutes O.originalReverse O.originalForward (triad a b c) = refl
turnCommutes O.originalReverse O.originalReverse (triad a b c) = refl

sumTriad productTriad : Triad → ℤ
sumTriad (triad a b c) = a + b + c
productTriad (triad a b c) = a * b * c

sumPlus : ∀ a b c → b + c + a ≡ a + b + c
sumPlus a b c = solve 3 (λ a b c → (b :+ c :+ a) := (a :+ b :+ c)) refl a b c

productPlus : ∀ a b c → b * c * a ≡ a * b * c
productPlus a b c = solve 3 (λ a b c → (b :* c :* a) := (a :* b :* c)) refl a b c

sumTurn : ∀ o x → sumTriad (turn o x) ≡ sumTriad x
sumTurn O.originalForward (triad a b c) = sumPlus a b c
sumTurn O.originalReverse (triad a b c) = trans (sumPlus b c a) (sumPlus a b c)

productTurn : ∀ o x → productTriad (turn o x) ≡ productTriad x
productTurn O.originalForward (triad a b c) = productPlus a b c
productTurn O.originalReverse (triad a b c) = trans (productPlus b c a) (productPlus a b c)

-- Original wave3 uses re=(2a-b-c)/sqrt(6), im=(b-c)/sqrt(2).
-- Thus 6(re²+im²)=4q; no square roots or division in the kernel lemma.
waveEnergyNumerator : ℤ → ℤ → ℤ → ℤ
waveEnergyNumerator a b c =
  O.square (((+ 2) * a - b) - c) + (+ 3) * O.square (b - c)

waveEnergyFactors : ∀ a b c → waveEnergyNumerator a b c ≡ (+ 4) * O.qTriad a b c
waveEnergyFactors a b c =
  solve 3
    (λ a b c →
      (((((con (+ 2) :* a) :- b) :- c) :* (((con (+ 2) :* a) :- b) :- c))
       :+ (con (+ 3) :* ((b :- c) :* (b :- c))))
      := (con (+ 4) :* ((((((a :* a) :+ (b :* b)) :+ (c :* c)) :- (a :* b)) :- (b :* c)) :- (c :* a))))
    refl a b c

-- The unary source coordinates factor through abs(sum), q and
-- abs(product) after their fixed real scalings.
record Unary : Set where
  constructor unary
  field sumAbs rotatingQ productAbs : ℤ

unaryCode : Triad → Unary
unaryCode x = unary (absZ (sumTriad x)) (q x) (absZ (productTriad x))

unaryInvariant : ∀ o x → unaryCode (turn o x) ≡ unaryCode x
unaryInvariant o x rewrite sumTurn o x | qTurn o x | productTurn o x = refl

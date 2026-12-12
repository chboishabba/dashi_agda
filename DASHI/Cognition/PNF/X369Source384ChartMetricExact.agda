module DASHI.Cognition.PNF.X369Source384ChartMetricExact where

-- Original Leech-LILA: Anatolii Kornienko. DASHI extension.
-- Existing E8/puncture/B4 owners have different action types.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat) renaming (_*_ to _*N_; _+_ to _+N_)
open import Data.Fin using (Fin)
open import Data.Product using (_×_; _,_)
open import Data.Integer using (ℤ; _+_; _-_; _*_; +_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:-_; _:*_; con; _:=_)
import DASHI.Reasoning.LeechPuncturedNineArithmeticExact as P
import DASHI.Cognition.PNF.X369ForwardOnlyBlockRefinementExact as C
import DASHI.Cognition.PNF.X369PuncturedPairRouteConsumerExact as Pair

-- Native contiguous triad and lane-major charts: explicit index BIDI.
-- This transports a coordinate labelling, not a root-lattice action.
Native : Set
Native = Fin 16 × (Fin 8 × Fin 3)

Lanes : Set
Lanes = Fin 16 × (Fin 3 × Fin 8)

toLanes : Native → Lanes
toLanes (b , (s , c)) = b , (c , s)

fromLanes : Lanes → Native
fromLanes (b , (c , s)) = b , (s , c)

nativeRoundtrip : ∀ x → fromLanes (toLanes x) ≡ x
nativeRoundtrip (b , (s , c)) = refl

laneRoundtrip : ∀ x → toLanes (fromLanes x) ≡ x
laneRoundtrip (b , (c , s)) = refl

sourceWidth : 384 ≡ 16 *N 3 *N P.puncturedNineCount
sourceWidth = P.fullLearner

sourceSectorCount : 384 ≡ 128 +N 256
sourceSectorCount = refl

-- Three real directed correlation channels. Their DC is product of
-- source sums; the centered modes are the remaining two coordinates.
self cyclic reverse : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ
self a b c A B C = a * A + b * B + c * C
cyclic a b c A B C = a * B + b * C + c * A
reverse a b c A B C = a * C + b * A + c * B

channelDC : ∀ a b c A B C →
  self a b c A B C + cyclic a b c A B C + reverse a b c A B C
  ≡ (a + b + c) * (A + B + C)
channelDC a b c A B C = solve 6 (λ a b c A B C →
  (((((a :* A) :+ (b :* B)) :+ (c :* C)) :+
    (((a :* B) :+ (b :* C)) :+ (c :* A))) :+
    (((a :* C) :+ (b :* A)) :+ (c :* B)))
  := (((a :+ b) :+ c) :* ((A :+ B) :+ C))) refl a b c A B C

-- Relative score factors through the covector difference.
relativeBilinear : ∀ w x y → w * x - w * y ≡ w * (x - y)
relativeBilinear w x y = solve 3 (λ w x y →
  ((w :* x) :- (w :* y)) := (w :* (x :- y))) refl w x y

-- A zero relative covector evaluation gives zero change at this
-- observed site. Extending to all future sites requires a separate
-- consumer witness; no finite observed design is a universal quotient.
zeroRelative : ∀ w → w * (+ 0) ≡ (+ 0)
zeroRelative w = solve 1 (λ w → (w :* con (+ 0)) := con (+ 0)) refl w

-- Local Fisher form for top2 softmax: w(1-w) times relative score².
-- Integer identity clears denominators; positivity over 0≤w≤1 in
-- reals and damped numerical solve remain separately scoped.
topTwoFisher : ∀ w x y →
  w * (x * x) + ((+ 1) - w) * (y * y) -
    (w * x + ((+ 1) - w) * y) * (w * x + ((+ 1) - w) * y)
  ≡ w * ((+ 1) - w) * (x - y) * (x - y)
topTwoFisher w x y = solve 3 (λ w x y →
  (((w :* (x :* x)) :+ ((con (+ 1) :- w) :* (y :* y))) :-
    (((w :* x) :+ ((con (+ 1) :- w) :* y)) :*
     ((w :* x) :+ ((con (+ 1) :- w) :* y))))
  := (((w :* (con (+ 1) :- w)) :* (x :- y)) :* (x :- y))) refl w x y

-- Existing complete triad inverse and pair scaled inverse consumed;
-- these are not lossy magnitude charts.
triadReopenA = C.reopenA
triadReopenB = C.reopenB
triadReopenC = C.reopenC
pairReopenFirst = Pair.recoverFirstScaled
pairReopenSecond = Pair.recoverSecondScaled


-- Metric correction on the one-dimensional constant site axis.
-- For J^2=8J, (4I+J)^2(9I-J)=144I, denominator-cleared.
-- Coefficient multiplication in the algebra I,J is the following
-- two identities; the actual 8x8 matrix lift is a separate finite
-- realization (executed independently in SymPy).
constantMetricI : (+ 16) * (+ 9) ≡ (+ 144)
constantMetricI = refl

constantMetricJ : (+ 16) * ((+ 0) - (+ 1)) +
                  (+ 16) * (+ 9) -
                  (+ 16) * (+ 8) ≡ (+ 0)
constantMetricJ = refl

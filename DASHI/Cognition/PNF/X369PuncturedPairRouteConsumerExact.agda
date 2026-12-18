module DASHI.Cognition.PNF.X369PuncturedPairRouteConsumerExact where

-- Original Leech-LILA: Anatolii Kornienko. DASHI extension.
-- The original punctured_nine_wave_prior pair_wave_router_features
-- has one activation energy, one dot and one wedge per character pair.
-- Reuse the existing shared score cancellation owner, and keep
-- spatial puncture / Fourier pair / E8 carrier distinct.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer using (ℤ; _+_; _-_; _*_; +_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:-_; _:*_; con; _:=_)
open import Data.Product using (_×_; _,_)
import DASHI.Cognition.PNF.X369R4SharedScoreConsumerWeldExact as Shared

energy : ℤ → ℤ → ℤ
energy a b = a * a + b * b

dot : ℤ → ℤ → ℤ → ℤ → ℤ
dot a b c d = a * c + b * d

wedge : ℤ → ℤ → ℤ → ℤ → ℤ
wedge a b c d = a * d - b * c

-- Denominator-free inverse of the source pair relation. A nonzero
-- activation pair in a real field makes this map invertible.
-- This integer lemma does not divide or assume an inverse exists.
recoverFirstScaled : ∀ a b c d →
  a * dot a b c d - b * wedge a b c d ≡ energy a b * c
recoverFirstScaled a b c d =
  solve 4 (λ a b c d →
    (((a :* ((a :* c) :+ (b :* d))) :- (b :* ((a :* d) :- (b :* c))))
      := (((a :* a) :+ (b :* b)) :* c)) refl a b c d

recoverSecondScaled : ∀ a b c d →
  b * dot a b c d + a * wedge a b c d ≡ energy a b * d
recoverSecondScaled a b c d =
  solve 4 (λ a b c d →
    (((b :* ((a :* c) :+ (b :* d))) :+ (a :* ((a :* d) :- (b :* c))))
      := (((a :* a) :+ (b :* b)) :* d)) refl a b c d

-- Exact zero residual score transplant, independently of source chart.
-- For any new feature column and zero coefficient, old relative
-- score is unchanged. Finite precision and actual selector still separate.
zeroResidualPairScore : ∀ oldI oldJ fi fj →
  (oldI + (+ 0) * fi) - (oldJ + (+ 0) * fj) ≡ oldI - oldJ
zeroResidualPairScore oldI oldJ fi fj =
  solve 4 (λ i j f g →
    ((((i :+ (con (+ 0) :* f)) :- (j :+ (con (+ 0) :* g))))
      := (i :- j))) refl oldI oldJ fi fj

-- General shared unary gauge: independent of the chosen geometry.
-- This is precisely the existing R4 score law, not a new assumption.
commonScoreGauge : ∀ u hi hj bi bj →
  ((u + hi) + bi) - ((u + hj) + bj) ≡ (hi + bi) - (hj + bj)
commonScoreGauge = Shared.commonUnaryCancelsRelativeScores

-- The source compact punctured map has 3 entries per character pair:
-- energy cancels, dot/wedge remain. The nonlinear F6 tail retains
-- further functions of those coordinates, not further spatial axes.
-- Full rank for unconstrained nonzero Fourier activation follows
-- over reals from the scaled inverse; actual finite learned design
-- rank, log1p tail independence, native roundoff, optimizer and
-- resource claims are separate.

module DASHI.Cognition.Teleodynamics.T5E8CoxeterElserSloaneWeldExact where

-- Johl Brown / DASHI: compose the actual original source Table-I chart
-- with the integral Coxeter chart and trace. Elser--Sloane (1987),
-- Bayer-Fluckiger (2000) and classical cyclotomic geometry retain credit.
-- No new quasicrystal/window definition; source-written, not checked.
open import Agda.Builtin.Equality using (_≡_)
open import Data.Integer using (ℤ; +_; _*_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Cognition.Teleodynamics.T5E8CoxeterCyclotomicChartExact as C
import DASHI.Cognition.Teleodynamics.T5E8CoxeterTraceResidueExact as T
import DASHI.Cognition.Teleodynamics.T5E8ElserSloaneSourceChartExact as S

sourceFromCyclotomic : C.Lattice → C.Lattice
sourceFromCyclotomic x = S.sourceChart (C.toLattice x)

sourceGolden : (x : C.Lattice) →
  S.sourceTwiceInflation (sourceFromCyclotomic x) ≡
  S.twice (sourceFromCyclotomic (C.goldenPolynomial x))
sourceGolden x =
  trans (S.sourceInflationWeld (C.toLattice x))
    (cong (λ q → S.twice (S.sourceChart q)) (C.goldenWeld x))

sourceMetric : (x : C.Lattice) →
  S.chartTranspose (sourceFromCyclotomic x) ≡ S.four (S.gram (C.toLattice x))
sourceMetric x = S.sourceMetricWeld (C.toLattice x)

actualTrace : (x y : C.Lattice) →
  (+ 15) * C.metric (C.toLattice x) (C.toLattice y) ≡ T.traceProduct x y
actualTrace x y = trans (C.traceWeld x y)
  (sym (T.traceProductExact x y))

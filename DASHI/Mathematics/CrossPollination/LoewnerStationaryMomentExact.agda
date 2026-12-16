module DASHI.Mathematics.CrossPollination.LoewnerStationaryMomentExact where

-- JMD/DASHI: stationary directional observation moment receiver.
-- Classical two-mode Prony/Hankel algebra, Lagrange inversion and
-- Theodosiadis radial flow retain attribution. Reuse original Eisenstein
-- arithmetic and the original Basrak chamber theorem. Source written;
-- no kernel or analytic coefficient extraction receipt claimed.

open import DASHI.Core.Prelude using (_≡_; trans; cong)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Q
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as P
import DASHI.Mathematics.CrossPollination.BasrakPolySignThreeExact as B
open import Data.Rational.Base using (_≤_)

read : E.Eisenstein → ℚ
read (E.eisenstein a b) = a - b

readIsOriginalOnFold : ∀ a b → 0ℚ ≤ b → b ≤ a →
  P.coarse (E.eisenstein a b) ≡ P.rayOne (read (E.eisenstein a b))
readIsOriginalOnFold = B.coarse0BA

m0 m1 m2 m3 : E.Eisenstein → E.Eisenstein → ℚ
m0 w λ₀ = read w
m1 w λ₀ = read (E.multiply w λ₀)
m2 w λ₀ = read (E.multiply (E.multiply w λ₀) λ₀)
m3 w λ₀ = read (E.multiply (E.multiply (E.multiply w λ₀) λ₀) λ₀)

trace : E.Eisenstein → ℚ
trace (E.eisenstein c d) = c + c - d

hankel : E.Eisenstein → E.Eisenstein → ℚ
hankel w l = m0 w l * m2 w l - m1 w l * m1 w l

detCoeff : ∀ (a b c d : ℚ) →
  hankel (E.eisenstein a b) (E.eisenstein c d) ≡
  0ℚ - (E.norm (E.eisenstein a b) * (d * d))
detCoeff = Q.solve-∀

detExact : ∀ w l →
  hankel w l ≡ 0ℚ - (E.norm w * (E.omegaCoordinate l * E.omegaCoordinate l))
detExact (E.eisenstein a b) (E.eisenstein c d) = detCoeff a b c d

traceCoeff : ∀ (a b c d : ℚ) →
  m0 (E.eisenstein a b) (E.eisenstein c d) *
  m3 (E.eisenstein a b) (E.eisenstein c d) -
  m1 (E.eisenstein a b) (E.eisenstein c d) *
  m2 (E.eisenstein a b) (E.eisenstein c d) ≡
  trace (E.eisenstein c d) * hankel (E.eisenstein a b) (E.eisenstein c d)
traceCoeff = Q.solve-∀

normCoeff : ∀ (a b c d : ℚ) →
  m1 (E.eisenstein a b) (E.eisenstein c d) *
  m3 (E.eisenstein a b) (E.eisenstein c d) -
  m2 (E.eisenstein a b) (E.eisenstein c d) *
  m2 (E.eisenstein a b) (E.eisenstein c d) ≡
  E.norm (E.eisenstein c d) * hankel (E.eisenstein a b) (E.eisenstein c d)
normCoeff = Q.solve-∀

traceNumerator : ∀ w l →
  m0 w l * m3 w l - m1 w l * m2 w l ≡ trace l * hankel w l
traceNumerator (E.eisenstein a b) (E.eisenstein c d) = traceCoeff a b c d

normNumerator : ∀ w l →
  m1 w l * m3 w l - m2 w l * m2 w l ≡ E.norm l * hankel w l
normNumerator (E.eisenstein a b) (E.eisenstein c d) = normCoeff a b c d

-- Rank-one branch: no division by a vanishing Hankel determinant.
rankOneCoeff : ∀ (a b c : ℚ) →
  m1 (E.eisenstein a b) (E.eisenstein c 0ℚ) ≡
  c * m0 (E.eisenstein a b) (E.eisenstein c 0ℚ)
rankOneCoeff = Q.solve-∀

rankOne : ∀ w c → m1 w (E.eisenstein c 0ℚ) ≡ c * m0 w (E.eisenstein c 0ℚ)
rankOne (E.eisenstein a b) c = rankOneCoeff a b c

-- On the folded chamber the norm is strictly increasing in b at fixed
-- positive read a-b. This algebraic difference is the exact order seam.
foldNormCoeff : ∀ (s b d : ℚ) →
  E.norm (E.eisenstein (s + b) b) - E.norm (E.eisenstein (s + d) d)
  ≡ (b - d) * (s + b + d)
foldNormCoeff = Q.solve-∀

-- Analytic producer: λ₀=w^m with m a positive multiple of three.
-- Actual inverse chart coefficients, positivity/order and transport of
-- Taylor coefficient equality remain separate from these rational identities.


-- General chamber linear row, including different late chambers on
-- two trajectories. No assumption that the same row was observed.
linearRead : ℚ → ℚ → E.Eisenstein → ℚ
linearRead u v (E.eisenstein a b) = u * a + v * b

g0 g1 g2 g3 : ℚ → ℚ → E.Eisenstein → E.Eisenstein → ℚ
g0 u v w l = linearRead u v w
g1 u v w l = linearRead u v (E.multiply w l)
g2 u v w l = linearRead u v (E.multiply (E.multiply w l) l)
g3 u v w l = linearRead u v (E.multiply (E.multiply (E.multiply w l) l) l)

generalHankel : ℚ → ℚ → E.Eisenstein → E.Eisenstein → ℚ
generalHankel u v w l = g0 u v w l * g2 u v w l - g1 u v w l * g1 u v w l

generalDet : (u v a b c d : ℚ) →
  generalHankel u v (E.eisenstein a b) (E.eisenstein c d) ≡
  0ℚ - ((u * u + u * v + v * v) * E.norm (E.eisenstein a b) * (d * d))
generalDet = Q.solve-∀

generalTrace : (u v a b c d : ℚ) →
  g0 u v (E.eisenstein a b) (E.eisenstein c d) *
  g3 u v (E.eisenstein a b) (E.eisenstein c d) -
  g1 u v (E.eisenstein a b) (E.eisenstein c d) *
  g2 u v (E.eisenstein a b) (E.eisenstein c d) ≡
  trace (E.eisenstein c d) *
  generalHankel u v (E.eisenstein a b) (E.eisenstein c d)
generalTrace = Q.solve-∀

generalNorm : (u v a b c d : ℚ) →
  g1 u v (E.eisenstein a b) (E.eisenstein c d) *
  g3 u v (E.eisenstein a b) (E.eisenstein c d) -
  g2 u v (E.eisenstein a b) (E.eisenstein c d) *
  g2 u v (E.eisenstein a b) (E.eisenstein c d) ≡
  E.norm (E.eisenstein c d) *
  generalHankel u v (E.eisenstein a b) (E.eisenstein c d)
generalNorm = Q.solve-∀

generalRankOne : (u v a b c : ℚ) →
  g1 u v (E.eisenstein a b) (E.eisenstein c 0ℚ) ≡
  c * g0 u v (E.eisenstein a b) (E.eisenstein c 0ℚ)
generalRankOne = Q.solve-∀

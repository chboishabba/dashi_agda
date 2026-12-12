module DASHI.Mathematics.Complexity.MatrixRankPermanentLPExact where

-- Strassen, Gaussian elimination is not optimal (1969).
-- Valiant, The complexity of computing the permanent (1979).
-- Finite LP weak-duality algebra: primal/dual slack decomposition.
-- Scope: exact rational polynomial identities; no omega lower bound,
-- VP/VNP separation, or strongly polynomial LP algorithm is asserted.

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational using (ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Ring

record Matrix2 : Set where
  constructor mat
  field a b c d : ℚ

open Matrix2 public

-- The seven bilinear channels of Strassen's rank-seven decomposition.
p₁ p₂ p₃ p₄ p₅ p₆ p₇ : Matrix2 → Matrix2 → ℚ
p₁ A B = (a A + d A) * (a B + d B)
p₂ A B = (c A + d A) * a B
p₃ A B = a A * (b B - d B)
p₄ A B = d A * (c B - a B)
p₅ A B = (a A + b A) * d B
p₆ A B = (c A - a A) * (a B + b B)
p₇ A B = (b A - d A) * (c B + d B)

dense : Matrix2 → Matrix2 → Matrix2
dense A B = mat
  (a A * a B + b A * c B)
  (a A * b B + b A * d B)
  (c A * a B + d A * c B)
  (c A * b B + d A * d B)

rankSeven : Matrix2 → Matrix2 → Matrix2
rankSeven A B = mat
  (p₁ A B + p₄ A B - p₅ A B + p₇ A B)
  (p₃ A B + p₅ A B)
  (p₂ A B + p₄ A B)
  (p₁ A B - p₂ A B + p₃ A B + p₆ A B)

entry11 : ∀ a b c d e f g h →
  (a + d) * (e + h) + d * (g - e) - (a + b) * h + (b - d) * (g + h)
  ≡ a * e + b * g
entry11 = Ring.solve-∀

entry12 : ∀ a b f h →
  a * (f - h) + (a + b) * h ≡ a * f + b * h
entry12 = Ring.solve-∀

entry21 : ∀ c d e g →
  (c + d) * e + d * (g - e) ≡ c * e + d * g
entry21 = Ring.solve-∀

entry22 : ∀ a c d e f h →
  (a + d) * (e + h) - (c + d) * e + a * (f - h) + (c - a) * (e + f)
  ≡ c * f + d * h
entry22 = Ring.solve-∀

open import Relation.Binary.PropositionalEquality using (refl)

rankSevenCorrect : ∀ A B → rankSeven A B ≡ dense A B
rankSevenCorrect (mat a b c d) (mat e f g h)
  rewrite entry11 a b c d e f g h
        | entry12 a b f h
        | entry21 c d e g
        | entry22 a c d e f h = refl

-- Permanent is the unsigned matching sum; determinant is its signed shadow.
permanent2 determinant2 : Matrix2 → ℚ
permanent2 A = a A * d A + b A * c A
determinant2 A = a A * d A - b A * c A

permanentResidual : ∀ a b c d →
  (a * d + b * c) - (a * d - b * c) ≡ b * c + b * c
permanentResidual = Ring.solve-∀

signedEvenChannel : ∀ a b c d →
  (a * d + b * c) + (a * d - b * c) ≡ a * d + a * d
signedEvenChannel = Ring.solve-∀

-- LP with two variables and two inequalities. This is the exact
-- primal/dual gap decomposition, independent of the feasibility proof.
-- A*x ≤ b, Aᵀ*y ≥ c, x,y ≥ 0 imply all four slack products are
-- nonnegative. The inequality and general finite sum weld are separate.
dualGap : ∀ a b c d x z y w r s u v →
  (r * y + s * w) - (u * x + v * z)
  ≡ y * (r - (a * x + b * z))
    + w * (s - (c * x + d * z))
    + x * ((a * y + c * w) - u)
    + z * ((b * y + d * w) - v)
dualGap = Ring.solve-∀

module DASHI.Cognition.Teleodynamics.T5E8GoldenQuotientExact where

-- Johl Brown / DASHI. Original F3^4 symplectic quotient and original
-- IIT/jFine F81 chart retained; classical finite fields and E8 prior art.
-- Explicit selected isomorphism to X^4+X+2 coefficients, not an
-- identification of cognitive observables. Source-written; no kernel run.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import DASHI.Algebra.Trit using (Trit; zer; pos; neg)
import DASHI.Cognition.Teleodynamics.ExceptionalE6E8PluckerDualityExact as P
import DASHI.Cognition.Teleodynamics.ExceptionalE8Order3SameObjectSymplecticExact as Original

pentadic : P.Symplectic4 → P.Symplectic4
pentadic (P.s4 a b c d) = P.s4
  (((P.neg3 a) P.⊕ (P.neg3 b)) P.⊕ d)
  ((a P.⊕ b) P.⊕ (P.neg3 c))
  ((P.neg3 a) P.⊕ (P.neg3 b))
  ((a P.⊕ c) P.⊕ (P.neg3 d))

golden : P.Symplectic4 → P.Symplectic4
golden (P.s4 a b c d) = P.s4
  (a P.⊕ (P.neg3 d))
  ((b P.⊕ c) P.⊕ (P.neg3 d))
  ((P.neg3 a) P.⊕ b)
  (P.neg3 a)

quarticToQuotient : P.Symplectic4 → P.Symplectic4
quarticToQuotient (P.s4 a b c d) = P.s4
  (a P.⊕ c)
  (c P.⊕ (P.neg3 d))
  (P.neg3 b)
  ((P.neg3 c) P.⊕ (P.neg3 d))

quotientToQuartic : P.Symplectic4 → P.Symplectic4
quotientToQuartic (P.s4 a b c d) = P.s4
  ((a P.⊕ b) P.⊕ (P.neg3 d))
  (P.neg3 c)
  ((P.neg3 b) P.⊕ d)
  (b P.⊕ d)

antipode : P.Symplectic4 → P.Symplectic4
antipode (P.s4 a b c d) = P.s4
  (P.neg3 a)
  (P.neg3 b)
  (P.neg3 c)
  (P.neg3 d)

quarticLeft : (x : P.Symplectic4) → quotientToQuartic (quarticToQuotient x) ≡ x
quarticLeft (P.s4 zer zer zer zer) = refl
quarticLeft (P.s4 pos zer zer zer) = refl
quarticLeft (P.s4 neg zer zer zer) = refl
quarticLeft (P.s4 zer pos zer zer) = refl
quarticLeft (P.s4 pos pos zer zer) = refl
quarticLeft (P.s4 neg pos zer zer) = refl
quarticLeft (P.s4 zer neg zer zer) = refl
quarticLeft (P.s4 pos neg zer zer) = refl
quarticLeft (P.s4 neg neg zer zer) = refl
quarticLeft (P.s4 zer zer pos zer) = refl
quarticLeft (P.s4 pos zer pos zer) = refl
quarticLeft (P.s4 neg zer pos zer) = refl
quarticLeft (P.s4 zer pos pos zer) = refl
quarticLeft (P.s4 pos pos pos zer) = refl
quarticLeft (P.s4 neg pos pos zer) = refl
quarticLeft (P.s4 zer neg pos zer) = refl
quarticLeft (P.s4 pos neg pos zer) = refl
quarticLeft (P.s4 neg neg pos zer) = refl
quarticLeft (P.s4 zer zer neg zer) = refl
quarticLeft (P.s4 pos zer neg zer) = refl
quarticLeft (P.s4 neg zer neg zer) = refl
quarticLeft (P.s4 zer pos neg zer) = refl
quarticLeft (P.s4 pos pos neg zer) = refl
quarticLeft (P.s4 neg pos neg zer) = refl
quarticLeft (P.s4 zer neg neg zer) = refl
quarticLeft (P.s4 pos neg neg zer) = refl
quarticLeft (P.s4 neg neg neg zer) = refl
quarticLeft (P.s4 zer zer zer pos) = refl
quarticLeft (P.s4 pos zer zer pos) = refl
quarticLeft (P.s4 neg zer zer pos) = refl
quarticLeft (P.s4 zer pos zer pos) = refl
quarticLeft (P.s4 pos pos zer pos) = refl
quarticLeft (P.s4 neg pos zer pos) = refl
quarticLeft (P.s4 zer neg zer pos) = refl
quarticLeft (P.s4 pos neg zer pos) = refl
quarticLeft (P.s4 neg neg zer pos) = refl
quarticLeft (P.s4 zer zer pos pos) = refl
quarticLeft (P.s4 pos zer pos pos) = refl
quarticLeft (P.s4 neg zer pos pos) = refl
quarticLeft (P.s4 zer pos pos pos) = refl
quarticLeft (P.s4 pos pos pos pos) = refl
quarticLeft (P.s4 neg pos pos pos) = refl
quarticLeft (P.s4 zer neg pos pos) = refl
quarticLeft (P.s4 pos neg pos pos) = refl
quarticLeft (P.s4 neg neg pos pos) = refl
quarticLeft (P.s4 zer zer neg pos) = refl
quarticLeft (P.s4 pos zer neg pos) = refl
quarticLeft (P.s4 neg zer neg pos) = refl
quarticLeft (P.s4 zer pos neg pos) = refl
quarticLeft (P.s4 pos pos neg pos) = refl
quarticLeft (P.s4 neg pos neg pos) = refl
quarticLeft (P.s4 zer neg neg pos) = refl
quarticLeft (P.s4 pos neg neg pos) = refl
quarticLeft (P.s4 neg neg neg pos) = refl
quarticLeft (P.s4 zer zer zer neg) = refl
quarticLeft (P.s4 pos zer zer neg) = refl
quarticLeft (P.s4 neg zer zer neg) = refl
quarticLeft (P.s4 zer pos zer neg) = refl
quarticLeft (P.s4 pos pos zer neg) = refl
quarticLeft (P.s4 neg pos zer neg) = refl
quarticLeft (P.s4 zer neg zer neg) = refl
quarticLeft (P.s4 pos neg zer neg) = refl
quarticLeft (P.s4 neg neg zer neg) = refl
quarticLeft (P.s4 zer zer pos neg) = refl
quarticLeft (P.s4 pos zer pos neg) = refl
quarticLeft (P.s4 neg zer pos neg) = refl
quarticLeft (P.s4 zer pos pos neg) = refl
quarticLeft (P.s4 pos pos pos neg) = refl
quarticLeft (P.s4 neg pos pos neg) = refl
quarticLeft (P.s4 zer neg pos neg) = refl
quarticLeft (P.s4 pos neg pos neg) = refl
quarticLeft (P.s4 neg neg pos neg) = refl
quarticLeft (P.s4 zer zer neg neg) = refl
quarticLeft (P.s4 pos zer neg neg) = refl
quarticLeft (P.s4 neg zer neg neg) = refl
quarticLeft (P.s4 zer pos neg neg) = refl
quarticLeft (P.s4 pos pos neg neg) = refl
quarticLeft (P.s4 neg pos neg neg) = refl
quarticLeft (P.s4 zer neg neg neg) = refl
quarticLeft (P.s4 pos neg neg neg) = refl
quarticLeft (P.s4 neg neg neg neg) = refl

quarticRight : (x : P.Symplectic4) → quarticToQuotient (quotientToQuartic x) ≡ x
quarticRight (P.s4 zer zer zer zer) = refl
quarticRight (P.s4 pos zer zer zer) = refl
quarticRight (P.s4 neg zer zer zer) = refl
quarticRight (P.s4 zer pos zer zer) = refl
quarticRight (P.s4 pos pos zer zer) = refl
quarticRight (P.s4 neg pos zer zer) = refl
quarticRight (P.s4 zer neg zer zer) = refl
quarticRight (P.s4 pos neg zer zer) = refl
quarticRight (P.s4 neg neg zer zer) = refl
quarticRight (P.s4 zer zer pos zer) = refl
quarticRight (P.s4 pos zer pos zer) = refl
quarticRight (P.s4 neg zer pos zer) = refl
quarticRight (P.s4 zer pos pos zer) = refl
quarticRight (P.s4 pos pos pos zer) = refl
quarticRight (P.s4 neg pos pos zer) = refl
quarticRight (P.s4 zer neg pos zer) = refl
quarticRight (P.s4 pos neg pos zer) = refl
quarticRight (P.s4 neg neg pos zer) = refl
quarticRight (P.s4 zer zer neg zer) = refl
quarticRight (P.s4 pos zer neg zer) = refl
quarticRight (P.s4 neg zer neg zer) = refl
quarticRight (P.s4 zer pos neg zer) = refl
quarticRight (P.s4 pos pos neg zer) = refl
quarticRight (P.s4 neg pos neg zer) = refl
quarticRight (P.s4 zer neg neg zer) = refl
quarticRight (P.s4 pos neg neg zer) = refl
quarticRight (P.s4 neg neg neg zer) = refl
quarticRight (P.s4 zer zer zer pos) = refl
quarticRight (P.s4 pos zer zer pos) = refl
quarticRight (P.s4 neg zer zer pos) = refl
quarticRight (P.s4 zer pos zer pos) = refl
quarticRight (P.s4 pos pos zer pos) = refl
quarticRight (P.s4 neg pos zer pos) = refl
quarticRight (P.s4 zer neg zer pos) = refl
quarticRight (P.s4 pos neg zer pos) = refl
quarticRight (P.s4 neg neg zer pos) = refl
quarticRight (P.s4 zer zer pos pos) = refl
quarticRight (P.s4 pos zer pos pos) = refl
quarticRight (P.s4 neg zer pos pos) = refl
quarticRight (P.s4 zer pos pos pos) = refl
quarticRight (P.s4 pos pos pos pos) = refl
quarticRight (P.s4 neg pos pos pos) = refl
quarticRight (P.s4 zer neg pos pos) = refl
quarticRight (P.s4 pos neg pos pos) = refl
quarticRight (P.s4 neg neg pos pos) = refl
quarticRight (P.s4 zer zer neg pos) = refl
quarticRight (P.s4 pos zer neg pos) = refl
quarticRight (P.s4 neg zer neg pos) = refl
quarticRight (P.s4 zer pos neg pos) = refl
quarticRight (P.s4 pos pos neg pos) = refl
quarticRight (P.s4 neg pos neg pos) = refl
quarticRight (P.s4 zer neg neg pos) = refl
quarticRight (P.s4 pos neg neg pos) = refl
quarticRight (P.s4 neg neg neg pos) = refl
quarticRight (P.s4 zer zer zer neg) = refl
quarticRight (P.s4 pos zer zer neg) = refl
quarticRight (P.s4 neg zer zer neg) = refl
quarticRight (P.s4 zer pos zer neg) = refl
quarticRight (P.s4 pos pos zer neg) = refl
quarticRight (P.s4 neg pos zer neg) = refl
quarticRight (P.s4 zer neg zer neg) = refl
quarticRight (P.s4 pos neg zer neg) = refl
quarticRight (P.s4 neg neg zer neg) = refl
quarticRight (P.s4 zer zer pos neg) = refl
quarticRight (P.s4 pos zer pos neg) = refl
quarticRight (P.s4 neg zer pos neg) = refl
quarticRight (P.s4 zer pos pos neg) = refl
quarticRight (P.s4 pos pos pos neg) = refl
quarticRight (P.s4 neg pos pos neg) = refl
quarticRight (P.s4 zer neg pos neg) = refl
quarticRight (P.s4 pos neg pos neg) = refl
quarticRight (P.s4 neg neg pos neg) = refl
quarticRight (P.s4 zer zer neg neg) = refl
quarticRight (P.s4 pos zer neg neg) = refl
quarticRight (P.s4 neg zer neg neg) = refl
quarticRight (P.s4 zer pos neg neg) = refl
quarticRight (P.s4 pos pos neg neg) = refl
quarticRight (P.s4 neg pos neg neg) = refl
quarticRight (P.s4 zer neg neg neg) = refl
quarticRight (P.s4 pos neg neg neg) = refl
quarticRight (P.s4 neg neg neg neg) = refl

sectionRight : (x : P.Symplectic4) → Original.e8Order3Quotient (Original.e8Order3Section x) ≡ x
sectionRight (P.s4 zer zer zer zer) = refl
sectionRight (P.s4 pos zer zer zer) = refl
sectionRight (P.s4 neg zer zer zer) = refl
sectionRight (P.s4 zer pos zer zer) = refl
sectionRight (P.s4 pos pos zer zer) = refl
sectionRight (P.s4 neg pos zer zer) = refl
sectionRight (P.s4 zer neg zer zer) = refl
sectionRight (P.s4 pos neg zer zer) = refl
sectionRight (P.s4 neg neg zer zer) = refl
sectionRight (P.s4 zer zer pos zer) = refl
sectionRight (P.s4 pos zer pos zer) = refl
sectionRight (P.s4 neg zer pos zer) = refl
sectionRight (P.s4 zer pos pos zer) = refl
sectionRight (P.s4 pos pos pos zer) = refl
sectionRight (P.s4 neg pos pos zer) = refl
sectionRight (P.s4 zer neg pos zer) = refl
sectionRight (P.s4 pos neg pos zer) = refl
sectionRight (P.s4 neg neg pos zer) = refl
sectionRight (P.s4 zer zer neg zer) = refl
sectionRight (P.s4 pos zer neg zer) = refl
sectionRight (P.s4 neg zer neg zer) = refl
sectionRight (P.s4 zer pos neg zer) = refl
sectionRight (P.s4 pos pos neg zer) = refl
sectionRight (P.s4 neg pos neg zer) = refl
sectionRight (P.s4 zer neg neg zer) = refl
sectionRight (P.s4 pos neg neg zer) = refl
sectionRight (P.s4 neg neg neg zer) = refl
sectionRight (P.s4 zer zer zer pos) = refl
sectionRight (P.s4 pos zer zer pos) = refl
sectionRight (P.s4 neg zer zer pos) = refl
sectionRight (P.s4 zer pos zer pos) = refl
sectionRight (P.s4 pos pos zer pos) = refl
sectionRight (P.s4 neg pos zer pos) = refl
sectionRight (P.s4 zer neg zer pos) = refl
sectionRight (P.s4 pos neg zer pos) = refl
sectionRight (P.s4 neg neg zer pos) = refl
sectionRight (P.s4 zer zer pos pos) = refl
sectionRight (P.s4 pos zer pos pos) = refl
sectionRight (P.s4 neg zer pos pos) = refl
sectionRight (P.s4 zer pos pos pos) = refl
sectionRight (P.s4 pos pos pos pos) = refl
sectionRight (P.s4 neg pos pos pos) = refl
sectionRight (P.s4 zer neg pos pos) = refl
sectionRight (P.s4 pos neg pos pos) = refl
sectionRight (P.s4 neg neg pos pos) = refl
sectionRight (P.s4 zer zer neg pos) = refl
sectionRight (P.s4 pos zer neg pos) = refl
sectionRight (P.s4 neg zer neg pos) = refl
sectionRight (P.s4 zer pos neg pos) = refl
sectionRight (P.s4 pos pos neg pos) = refl
sectionRight (P.s4 neg pos neg pos) = refl
sectionRight (P.s4 zer neg neg pos) = refl
sectionRight (P.s4 pos neg neg pos) = refl
sectionRight (P.s4 neg neg neg pos) = refl
sectionRight (P.s4 zer zer zer neg) = refl
sectionRight (P.s4 pos zer zer neg) = refl
sectionRight (P.s4 neg zer zer neg) = refl
sectionRight (P.s4 zer pos zer neg) = refl
sectionRight (P.s4 pos pos zer neg) = refl
sectionRight (P.s4 neg pos zer neg) = refl
sectionRight (P.s4 zer neg zer neg) = refl
sectionRight (P.s4 pos neg zer neg) = refl
sectionRight (P.s4 neg neg zer neg) = refl
sectionRight (P.s4 zer zer pos neg) = refl
sectionRight (P.s4 pos zer pos neg) = refl
sectionRight (P.s4 neg zer pos neg) = refl
sectionRight (P.s4 zer pos pos neg) = refl
sectionRight (P.s4 pos pos pos neg) = refl
sectionRight (P.s4 neg pos pos neg) = refl
sectionRight (P.s4 zer neg pos neg) = refl
sectionRight (P.s4 pos neg pos neg) = refl
sectionRight (P.s4 neg neg pos neg) = refl
sectionRight (P.s4 zer zer neg neg) = refl
sectionRight (P.s4 pos zer neg neg) = refl
sectionRight (P.s4 neg zer neg neg) = refl
sectionRight (P.s4 zer pos neg neg) = refl
sectionRight (P.s4 pos pos neg neg) = refl
sectionRight (P.s4 neg pos neg neg) = refl
sectionRight (P.s4 zer neg neg neg) = refl
sectionRight (P.s4 pos neg neg neg) = refl
sectionRight (P.s4 neg neg neg neg) = refl

goldenFourth : (x : P.Symplectic4) → golden (golden (golden (golden x))) ≡ antipode x
goldenFourth (P.s4 zer zer zer zer) = refl
goldenFourth (P.s4 pos zer zer zer) = refl
goldenFourth (P.s4 neg zer zer zer) = refl
goldenFourth (P.s4 zer pos zer zer) = refl
goldenFourth (P.s4 pos pos zer zer) = refl
goldenFourth (P.s4 neg pos zer zer) = refl
goldenFourth (P.s4 zer neg zer zer) = refl
goldenFourth (P.s4 pos neg zer zer) = refl
goldenFourth (P.s4 neg neg zer zer) = refl
goldenFourth (P.s4 zer zer pos zer) = refl
goldenFourth (P.s4 pos zer pos zer) = refl
goldenFourth (P.s4 neg zer pos zer) = refl
goldenFourth (P.s4 zer pos pos zer) = refl
goldenFourth (P.s4 pos pos pos zer) = refl
goldenFourth (P.s4 neg pos pos zer) = refl
goldenFourth (P.s4 zer neg pos zer) = refl
goldenFourth (P.s4 pos neg pos zer) = refl
goldenFourth (P.s4 neg neg pos zer) = refl
goldenFourth (P.s4 zer zer neg zer) = refl
goldenFourth (P.s4 pos zer neg zer) = refl
goldenFourth (P.s4 neg zer neg zer) = refl
goldenFourth (P.s4 zer pos neg zer) = refl
goldenFourth (P.s4 pos pos neg zer) = refl
goldenFourth (P.s4 neg pos neg zer) = refl
goldenFourth (P.s4 zer neg neg zer) = refl
goldenFourth (P.s4 pos neg neg zer) = refl
goldenFourth (P.s4 neg neg neg zer) = refl
goldenFourth (P.s4 zer zer zer pos) = refl
goldenFourth (P.s4 pos zer zer pos) = refl
goldenFourth (P.s4 neg zer zer pos) = refl
goldenFourth (P.s4 zer pos zer pos) = refl
goldenFourth (P.s4 pos pos zer pos) = refl
goldenFourth (P.s4 neg pos zer pos) = refl
goldenFourth (P.s4 zer neg zer pos) = refl
goldenFourth (P.s4 pos neg zer pos) = refl
goldenFourth (P.s4 neg neg zer pos) = refl
goldenFourth (P.s4 zer zer pos pos) = refl
goldenFourth (P.s4 pos zer pos pos) = refl
goldenFourth (P.s4 neg zer pos pos) = refl
goldenFourth (P.s4 zer pos pos pos) = refl
goldenFourth (P.s4 pos pos pos pos) = refl
goldenFourth (P.s4 neg pos pos pos) = refl
goldenFourth (P.s4 zer neg pos pos) = refl
goldenFourth (P.s4 pos neg pos pos) = refl
goldenFourth (P.s4 neg neg pos pos) = refl
goldenFourth (P.s4 zer zer neg pos) = refl
goldenFourth (P.s4 pos zer neg pos) = refl
goldenFourth (P.s4 neg zer neg pos) = refl
goldenFourth (P.s4 zer pos neg pos) = refl
goldenFourth (P.s4 pos pos neg pos) = refl
goldenFourth (P.s4 neg pos neg pos) = refl
goldenFourth (P.s4 zer neg neg pos) = refl
goldenFourth (P.s4 pos neg neg pos) = refl
goldenFourth (P.s4 neg neg neg pos) = refl
goldenFourth (P.s4 zer zer zer neg) = refl
goldenFourth (P.s4 pos zer zer neg) = refl
goldenFourth (P.s4 neg zer zer neg) = refl
goldenFourth (P.s4 zer pos zer neg) = refl
goldenFourth (P.s4 pos pos zer neg) = refl
goldenFourth (P.s4 neg pos zer neg) = refl
goldenFourth (P.s4 zer neg zer neg) = refl
goldenFourth (P.s4 pos neg zer neg) = refl
goldenFourth (P.s4 neg neg zer neg) = refl
goldenFourth (P.s4 zer zer pos neg) = refl
goldenFourth (P.s4 pos zer pos neg) = refl
goldenFourth (P.s4 neg zer pos neg) = refl
goldenFourth (P.s4 zer pos pos neg) = refl
goldenFourth (P.s4 pos pos pos neg) = refl
goldenFourth (P.s4 neg pos pos neg) = refl
goldenFourth (P.s4 zer neg pos neg) = refl
goldenFourth (P.s4 pos neg pos neg) = refl
goldenFourth (P.s4 neg neg pos neg) = refl
goldenFourth (P.s4 zer zer neg neg) = refl
goldenFourth (P.s4 pos zer neg neg) = refl
goldenFourth (P.s4 neg zer neg neg) = refl
goldenFourth (P.s4 zer pos neg neg) = refl
goldenFourth (P.s4 pos pos neg neg) = refl
goldenFourth (P.s4 neg pos neg neg) = refl
goldenFourth (P.s4 zer neg neg neg) = refl
goldenFourth (P.s4 pos neg neg neg) = refl
goldenFourth (P.s4 neg neg neg neg) = refl

pentadicFifth : (x : P.Symplectic4) → pentadic (pentadic (pentadic (pentadic (pentadic x)))) ≡ x
pentadicFifth (P.s4 zer zer zer zer) = refl
pentadicFifth (P.s4 pos zer zer zer) = refl
pentadicFifth (P.s4 neg zer zer zer) = refl
pentadicFifth (P.s4 zer pos zer zer) = refl
pentadicFifth (P.s4 pos pos zer zer) = refl
pentadicFifth (P.s4 neg pos zer zer) = refl
pentadicFifth (P.s4 zer neg zer zer) = refl
pentadicFifth (P.s4 pos neg zer zer) = refl
pentadicFifth (P.s4 neg neg zer zer) = refl
pentadicFifth (P.s4 zer zer pos zer) = refl
pentadicFifth (P.s4 pos zer pos zer) = refl
pentadicFifth (P.s4 neg zer pos zer) = refl
pentadicFifth (P.s4 zer pos pos zer) = refl
pentadicFifth (P.s4 pos pos pos zer) = refl
pentadicFifth (P.s4 neg pos pos zer) = refl
pentadicFifth (P.s4 zer neg pos zer) = refl
pentadicFifth (P.s4 pos neg pos zer) = refl
pentadicFifth (P.s4 neg neg pos zer) = refl
pentadicFifth (P.s4 zer zer neg zer) = refl
pentadicFifth (P.s4 pos zer neg zer) = refl
pentadicFifth (P.s4 neg zer neg zer) = refl
pentadicFifth (P.s4 zer pos neg zer) = refl
pentadicFifth (P.s4 pos pos neg zer) = refl
pentadicFifth (P.s4 neg pos neg zer) = refl
pentadicFifth (P.s4 zer neg neg zer) = refl
pentadicFifth (P.s4 pos neg neg zer) = refl
pentadicFifth (P.s4 neg neg neg zer) = refl
pentadicFifth (P.s4 zer zer zer pos) = refl
pentadicFifth (P.s4 pos zer zer pos) = refl
pentadicFifth (P.s4 neg zer zer pos) = refl
pentadicFifth (P.s4 zer pos zer pos) = refl
pentadicFifth (P.s4 pos pos zer pos) = refl
pentadicFifth (P.s4 neg pos zer pos) = refl
pentadicFifth (P.s4 zer neg zer pos) = refl
pentadicFifth (P.s4 pos neg zer pos) = refl
pentadicFifth (P.s4 neg neg zer pos) = refl
pentadicFifth (P.s4 zer zer pos pos) = refl
pentadicFifth (P.s4 pos zer pos pos) = refl
pentadicFifth (P.s4 neg zer pos pos) = refl
pentadicFifth (P.s4 zer pos pos pos) = refl
pentadicFifth (P.s4 pos pos pos pos) = refl
pentadicFifth (P.s4 neg pos pos pos) = refl
pentadicFifth (P.s4 zer neg pos pos) = refl
pentadicFifth (P.s4 pos neg pos pos) = refl
pentadicFifth (P.s4 neg neg pos pos) = refl
pentadicFifth (P.s4 zer zer neg pos) = refl
pentadicFifth (P.s4 pos zer neg pos) = refl
pentadicFifth (P.s4 neg zer neg pos) = refl
pentadicFifth (P.s4 zer pos neg pos) = refl
pentadicFifth (P.s4 pos pos neg pos) = refl
pentadicFifth (P.s4 neg pos neg pos) = refl
pentadicFifth (P.s4 zer neg neg pos) = refl
pentadicFifth (P.s4 pos neg neg pos) = refl
pentadicFifth (P.s4 neg neg neg pos) = refl
pentadicFifth (P.s4 zer zer zer neg) = refl
pentadicFifth (P.s4 pos zer zer neg) = refl
pentadicFifth (P.s4 neg zer zer neg) = refl
pentadicFifth (P.s4 zer pos zer neg) = refl
pentadicFifth (P.s4 pos pos zer neg) = refl
pentadicFifth (P.s4 neg pos zer neg) = refl
pentadicFifth (P.s4 zer neg zer neg) = refl
pentadicFifth (P.s4 pos neg zer neg) = refl
pentadicFifth (P.s4 neg neg zer neg) = refl
pentadicFifth (P.s4 zer zer pos neg) = refl
pentadicFifth (P.s4 pos zer pos neg) = refl
pentadicFifth (P.s4 neg zer pos neg) = refl
pentadicFifth (P.s4 zer pos pos neg) = refl
pentadicFifth (P.s4 pos pos pos neg) = refl
pentadicFifth (P.s4 neg pos pos neg) = refl
pentadicFifth (P.s4 zer neg pos neg) = refl
pentadicFifth (P.s4 pos neg pos neg) = refl
pentadicFifth (P.s4 neg neg pos neg) = refl
pentadicFifth (P.s4 zer zer neg neg) = refl
pentadicFifth (P.s4 pos zer neg neg) = refl
pentadicFifth (P.s4 neg zer neg neg) = refl
pentadicFifth (P.s4 zer pos neg neg) = refl
pentadicFifth (P.s4 pos pos neg neg) = refl
pentadicFifth (P.s4 neg pos neg neg) = refl
pentadicFifth (P.s4 zer neg neg neg) = refl
pentadicFifth (P.s4 pos neg neg neg) = refl
pentadicFifth (P.s4 neg neg neg neg) = refl

commute : (x : P.Symplectic4) → golden (pentadic x) ≡ pentadic (golden x)
commute (P.s4 zer zer zer zer) = refl
commute (P.s4 pos zer zer zer) = refl
commute (P.s4 neg zer zer zer) = refl
commute (P.s4 zer pos zer zer) = refl
commute (P.s4 pos pos zer zer) = refl
commute (P.s4 neg pos zer zer) = refl
commute (P.s4 zer neg zer zer) = refl
commute (P.s4 pos neg zer zer) = refl
commute (P.s4 neg neg zer zer) = refl
commute (P.s4 zer zer pos zer) = refl
commute (P.s4 pos zer pos zer) = refl
commute (P.s4 neg zer pos zer) = refl
commute (P.s4 zer pos pos zer) = refl
commute (P.s4 pos pos pos zer) = refl
commute (P.s4 neg pos pos zer) = refl
commute (P.s4 zer neg pos zer) = refl
commute (P.s4 pos neg pos zer) = refl
commute (P.s4 neg neg pos zer) = refl
commute (P.s4 zer zer neg zer) = refl
commute (P.s4 pos zer neg zer) = refl
commute (P.s4 neg zer neg zer) = refl
commute (P.s4 zer pos neg zer) = refl
commute (P.s4 pos pos neg zer) = refl
commute (P.s4 neg pos neg zer) = refl
commute (P.s4 zer neg neg zer) = refl
commute (P.s4 pos neg neg zer) = refl
commute (P.s4 neg neg neg zer) = refl
commute (P.s4 zer zer zer pos) = refl
commute (P.s4 pos zer zer pos) = refl
commute (P.s4 neg zer zer pos) = refl
commute (P.s4 zer pos zer pos) = refl
commute (P.s4 pos pos zer pos) = refl
commute (P.s4 neg pos zer pos) = refl
commute (P.s4 zer neg zer pos) = refl
commute (P.s4 pos neg zer pos) = refl
commute (P.s4 neg neg zer pos) = refl
commute (P.s4 zer zer pos pos) = refl
commute (P.s4 pos zer pos pos) = refl
commute (P.s4 neg zer pos pos) = refl
commute (P.s4 zer pos pos pos) = refl
commute (P.s4 pos pos pos pos) = refl
commute (P.s4 neg pos pos pos) = refl
commute (P.s4 zer neg pos pos) = refl
commute (P.s4 pos neg pos pos) = refl
commute (P.s4 neg neg pos pos) = refl
commute (P.s4 zer zer neg pos) = refl
commute (P.s4 pos zer neg pos) = refl
commute (P.s4 neg zer neg pos) = refl
commute (P.s4 zer pos neg pos) = refl
commute (P.s4 pos pos neg pos) = refl
commute (P.s4 neg pos neg pos) = refl
commute (P.s4 zer neg neg pos) = refl
commute (P.s4 pos neg neg pos) = refl
commute (P.s4 neg neg neg pos) = refl
commute (P.s4 zer zer zer neg) = refl
commute (P.s4 pos zer zer neg) = refl
commute (P.s4 neg zer zer neg) = refl
commute (P.s4 zer pos zer neg) = refl
commute (P.s4 pos pos zer neg) = refl
commute (P.s4 neg pos zer neg) = refl
commute (P.s4 zer neg zer neg) = refl
commute (P.s4 pos neg zer neg) = refl
commute (P.s4 neg neg zer neg) = refl
commute (P.s4 zer zer pos neg) = refl
commute (P.s4 pos zer pos neg) = refl
commute (P.s4 neg zer pos neg) = refl
commute (P.s4 zer pos pos neg) = refl
commute (P.s4 pos pos pos neg) = refl
commute (P.s4 neg pos pos neg) = refl
commute (P.s4 zer neg pos neg) = refl
commute (P.s4 pos neg pos neg) = refl
commute (P.s4 neg neg pos neg) = refl
commute (P.s4 zer zer neg neg) = refl
commute (P.s4 pos zer neg neg) = refl
commute (P.s4 neg zer neg neg) = refl
commute (P.s4 zer pos neg neg) = refl
commute (P.s4 pos pos neg neg) = refl
commute (P.s4 neg pos neg neg) = refl
commute (P.s4 zer neg neg neg) = refl
commute (P.s4 pos neg neg neg) = refl
commute (P.s4 neg neg neg neg) = refl

noGoldenMultiplier1 :
  ((a b : P.Symplectic4) → P.symplectic (golden a) (golden b) ≡ P.symplectic a b) → ⊥
noGoldenMultiplier1 law with law (P.s4 pos zer zer zer) (P.s4 zer pos zer zer)
... | ()

noGoldenMultiplier2 :
  ((a b : P.Symplectic4) → P.symplectic (golden a) (golden b) ≡ P.neg3 (P.symplectic a b)) → ⊥
noGoldenMultiplier2 law with law (P.s4 pos zer zer zer) (P.s4 zer zer pos zer)
... | ()


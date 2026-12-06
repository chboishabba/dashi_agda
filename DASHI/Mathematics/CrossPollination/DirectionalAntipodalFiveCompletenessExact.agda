module DASHI.Mathematics.CrossPollination.DirectionalAntipodalFiveCompletenessExact where

-- Basrak (2010), Eq. 4, doi:10.1239/jap/1294170525; Golden's
-- PolySign as analysed by Hagen von Eitzen (2009), Theorems 1 and 2;
-- Aliaga-Rojas, Landero-Sepulveda, Inostroza-Ponta, arXiv:2512.05421v3.
-- This consumer uses the existing directional rational chart and the
-- original balanced SSP antipodal quotient. The selected integral
-- representative is not an intrinsic ordered observer on F3 or Z3.

open import DASHI.Core.Prelude using
  (_≡_; refl; cong; cong₂; sym; trans; _×_; _,_; _⊎_; inj₁; inj₂; ⊥; ⊤; tt)
open import Data.Rational.Base using (ℚ; 0ℚ)
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as D
import DASHI.Foundations.SSPTritCarrier as S
import DASHI.Foundations.BalancedTernaryAntipodalOrbitExact as O
import DASHI.Foundations.BalancedTernaryAntipodal369OrbitHierarchyExact as H
import DASHI.Core.QueryFactorisationSufficiency as Q
import DASHI.Mathematics.CrossPollination.BasrakPolySignThreeExact as Source

Nine : Set
Nine = S.SSPTrit × S.SSPTrit

anti : Nine → Nine
anti (a , b) = O.strictAntipode a , O.strictAntipode b

antiTwice : ∀ x → anti (anti x) ≡ x
antiTwice (a , b) = cong₂ _,_ (O.strictAntipodeInvolutive a) (O.strictAntipodeInvolutive b)

orbit : Nine → O.AntipodalClass9
orbit (a , b) = O.classifyAntipodal9 a b

orbitInvariant : ∀ x → orbit (anti x) ≡ orbit x
orbitInvariant (a , b) = O.antipodal9Invariant a b

q : S.SSPTrit → ℚ
q S.sspNegOne = E.qMinusOne
q S.sspZero = 0ℚ
q S.sspPosOne = E.qOne

qInjective : ∀ {a b} → q a ≡ q b → a ≡ b
qInjective {S.sspNegOne} {S.sspNegOne} refl = refl
qInjective {S.sspNegOne} {S.sspZero} ()
qInjective {S.sspNegOne} {S.sspPosOne} ()
qInjective {S.sspZero} {S.sspNegOne} ()
qInjective {S.sspZero} {S.sspZero} refl = refl
qInjective {S.sspZero} {S.sspPosOne} ()
qInjective {S.sspPosOne} {S.sspNegOne} ()
qInjective {S.sspPosOne} {S.sspZero} ()
qInjective {S.sspPosOne} {S.sspPosOne} refl = refl

embed : Nine → E.Eisenstein
embed (a , b) = E.eisenstein (q a) (q b)

embedInjective : ∀ {x y} → embed x ≡ embed y → x ≡ y
embedInjective {a , b} {c , d} eq =
  cong₂ _,_ (qInjective (cong E.realCoordinate eq))
            (qInjective (cong E.omegaCoordinate eq))

Pair : Set
Pair = E.Eisenstein × E.Eisenstein

probes : Nine → Pair
probes x = D.coarse (embed x) , D.coarse (embed (anti x))

swap : Pair → Pair
swap (a , b) = b , a

probeSwap : ∀ x → probes (anti x) ≡ swap (probes x)
probeSwap x rewrite antiTwice x = refl

reopen : Pair → E.Eisenstein
reopen (a , b) = D.sub a b

embedAnti : ∀ x → embed (anti x) ≡ Source.anti (embed x)
embedAnti (S.sspNegOne , S.sspNegOne) = refl
embedAnti (S.sspNegOne , S.sspZero) = refl
embedAnti (S.sspNegOne , S.sspPosOne) = refl
embedAnti (S.sspZero , S.sspNegOne) = refl
embedAnti (S.sspZero , S.sspZero) = refl
embedAnti (S.sspZero , S.sspPosOne) = refl
embedAnti (S.sspPosOne , S.sspNegOne) = refl
embedAnti (S.sspPosOne , S.sspZero) = refl
embedAnti (S.sspPosOne , S.sspPosOne) = refl

probeExact : ∀ x → reopen (probes x) ≡ embed x
probeExact x = trans
  (cong (D.sub (D.coarse (embed x))) (cong D.coarse (embedAnti x)))
  (Source.antipodalExact (embed x))

probeInjective : ∀ {x y} → probes x ≡ probes y → x ≡ y
probeInjective {x} {y} eq = embedInjective
  (trans (sym (probeExact x)) (trans (cong reopen eq) (probeExact y)))

-- Literal original five-class classifier; no new five-state datatype.
orbitFibres : ∀ x y → orbit x ≡ orbit y → (x ≡ y) ⊎ (anti x ≡ y)
orbitFibres (S.sspNegOne , S.sspNegOne) (S.sspNegOne , S.sspNegOne) refl = inj₁ refl
orbitFibres (S.sspNegOne , S.sspNegOne) (S.sspNegOne , S.sspZero) ()
orbitFibres (S.sspNegOne , S.sspNegOne) (S.sspNegOne , S.sspPosOne) ()
orbitFibres (S.sspNegOne , S.sspNegOne) (S.sspZero , S.sspNegOne) ()
orbitFibres (S.sspNegOne , S.sspNegOne) (S.sspZero , S.sspZero) ()
orbitFibres (S.sspNegOne , S.sspNegOne) (S.sspZero , S.sspPosOne) ()
orbitFibres (S.sspNegOne , S.sspNegOne) (S.sspPosOne , S.sspNegOne) ()
orbitFibres (S.sspNegOne , S.sspNegOne) (S.sspPosOne , S.sspZero) ()
orbitFibres (S.sspNegOne , S.sspNegOne) (S.sspPosOne , S.sspPosOne) refl = inj₂ refl
orbitFibres (S.sspNegOne , S.sspZero) (S.sspNegOne , S.sspNegOne) ()
orbitFibres (S.sspNegOne , S.sspZero) (S.sspNegOne , S.sspZero) refl = inj₁ refl
orbitFibres (S.sspNegOne , S.sspZero) (S.sspNegOne , S.sspPosOne) ()
orbitFibres (S.sspNegOne , S.sspZero) (S.sspZero , S.sspNegOne) ()
orbitFibres (S.sspNegOne , S.sspZero) (S.sspZero , S.sspZero) ()
orbitFibres (S.sspNegOne , S.sspZero) (S.sspZero , S.sspPosOne) ()
orbitFibres (S.sspNegOne , S.sspZero) (S.sspPosOne , S.sspNegOne) ()
orbitFibres (S.sspNegOne , S.sspZero) (S.sspPosOne , S.sspZero) refl = inj₂ refl
orbitFibres (S.sspNegOne , S.sspZero) (S.sspPosOne , S.sspPosOne) ()
orbitFibres (S.sspNegOne , S.sspPosOne) (S.sspNegOne , S.sspNegOne) ()
orbitFibres (S.sspNegOne , S.sspPosOne) (S.sspNegOne , S.sspZero) ()
orbitFibres (S.sspNegOne , S.sspPosOne) (S.sspNegOne , S.sspPosOne) refl = inj₁ refl
orbitFibres (S.sspNegOne , S.sspPosOne) (S.sspZero , S.sspNegOne) ()
orbitFibres (S.sspNegOne , S.sspPosOne) (S.sspZero , S.sspZero) ()
orbitFibres (S.sspNegOne , S.sspPosOne) (S.sspZero , S.sspPosOne) ()
orbitFibres (S.sspNegOne , S.sspPosOne) (S.sspPosOne , S.sspNegOne) refl = inj₂ refl
orbitFibres (S.sspNegOne , S.sspPosOne) (S.sspPosOne , S.sspZero) ()
orbitFibres (S.sspNegOne , S.sspPosOne) (S.sspPosOne , S.sspPosOne) ()
orbitFibres (S.sspZero , S.sspNegOne) (S.sspNegOne , S.sspNegOne) ()
orbitFibres (S.sspZero , S.sspNegOne) (S.sspNegOne , S.sspZero) ()
orbitFibres (S.sspZero , S.sspNegOne) (S.sspNegOne , S.sspPosOne) ()
orbitFibres (S.sspZero , S.sspNegOne) (S.sspZero , S.sspNegOne) refl = inj₁ refl
orbitFibres (S.sspZero , S.sspNegOne) (S.sspZero , S.sspZero) ()
orbitFibres (S.sspZero , S.sspNegOne) (S.sspZero , S.sspPosOne) refl = inj₂ refl
orbitFibres (S.sspZero , S.sspNegOne) (S.sspPosOne , S.sspNegOne) ()
orbitFibres (S.sspZero , S.sspNegOne) (S.sspPosOne , S.sspZero) ()
orbitFibres (S.sspZero , S.sspNegOne) (S.sspPosOne , S.sspPosOne) ()
orbitFibres (S.sspZero , S.sspZero) (S.sspNegOne , S.sspNegOne) ()
orbitFibres (S.sspZero , S.sspZero) (S.sspNegOne , S.sspZero) ()
orbitFibres (S.sspZero , S.sspZero) (S.sspNegOne , S.sspPosOne) ()
orbitFibres (S.sspZero , S.sspZero) (S.sspZero , S.sspNegOne) ()
orbitFibres (S.sspZero , S.sspZero) (S.sspZero , S.sspZero) refl = inj₁ refl
orbitFibres (S.sspZero , S.sspZero) (S.sspZero , S.sspPosOne) ()
orbitFibres (S.sspZero , S.sspZero) (S.sspPosOne , S.sspNegOne) ()
orbitFibres (S.sspZero , S.sspZero) (S.sspPosOne , S.sspZero) ()
orbitFibres (S.sspZero , S.sspZero) (S.sspPosOne , S.sspPosOne) ()
orbitFibres (S.sspZero , S.sspPosOne) (S.sspNegOne , S.sspNegOne) ()
orbitFibres (S.sspZero , S.sspPosOne) (S.sspNegOne , S.sspZero) ()
orbitFibres (S.sspZero , S.sspPosOne) (S.sspNegOne , S.sspPosOne) ()
orbitFibres (S.sspZero , S.sspPosOne) (S.sspZero , S.sspNegOne) refl = inj₂ refl
orbitFibres (S.sspZero , S.sspPosOne) (S.sspZero , S.sspZero) ()
orbitFibres (S.sspZero , S.sspPosOne) (S.sspZero , S.sspPosOne) refl = inj₁ refl
orbitFibres (S.sspZero , S.sspPosOne) (S.sspPosOne , S.sspNegOne) ()
orbitFibres (S.sspZero , S.sspPosOne) (S.sspPosOne , S.sspZero) ()
orbitFibres (S.sspZero , S.sspPosOne) (S.sspPosOne , S.sspPosOne) ()
orbitFibres (S.sspPosOne , S.sspNegOne) (S.sspNegOne , S.sspNegOne) ()
orbitFibres (S.sspPosOne , S.sspNegOne) (S.sspNegOne , S.sspZero) ()
orbitFibres (S.sspPosOne , S.sspNegOne) (S.sspNegOne , S.sspPosOne) refl = inj₂ refl
orbitFibres (S.sspPosOne , S.sspNegOne) (S.sspZero , S.sspNegOne) ()
orbitFibres (S.sspPosOne , S.sspNegOne) (S.sspZero , S.sspZero) ()
orbitFibres (S.sspPosOne , S.sspNegOne) (S.sspZero , S.sspPosOne) ()
orbitFibres (S.sspPosOne , S.sspNegOne) (S.sspPosOne , S.sspNegOne) refl = inj₁ refl
orbitFibres (S.sspPosOne , S.sspNegOne) (S.sspPosOne , S.sspZero) ()
orbitFibres (S.sspPosOne , S.sspNegOne) (S.sspPosOne , S.sspPosOne) ()
orbitFibres (S.sspPosOne , S.sspZero) (S.sspNegOne , S.sspNegOne) ()
orbitFibres (S.sspPosOne , S.sspZero) (S.sspNegOne , S.sspZero) refl = inj₂ refl
orbitFibres (S.sspPosOne , S.sspZero) (S.sspNegOne , S.sspPosOne) ()
orbitFibres (S.sspPosOne , S.sspZero) (S.sspZero , S.sspNegOne) ()
orbitFibres (S.sspPosOne , S.sspZero) (S.sspZero , S.sspZero) ()
orbitFibres (S.sspPosOne , S.sspZero) (S.sspZero , S.sspPosOne) ()
orbitFibres (S.sspPosOne , S.sspZero) (S.sspPosOne , S.sspNegOne) ()
orbitFibres (S.sspPosOne , S.sspZero) (S.sspPosOne , S.sspZero) refl = inj₁ refl
orbitFibres (S.sspPosOne , S.sspZero) (S.sspPosOne , S.sspPosOne) ()
orbitFibres (S.sspPosOne , S.sspPosOne) (S.sspNegOne , S.sspNegOne) refl = inj₂ refl
orbitFibres (S.sspPosOne , S.sspPosOne) (S.sspNegOne , S.sspZero) ()
orbitFibres (S.sspPosOne , S.sspPosOne) (S.sspNegOne , S.sspPosOne) ()
orbitFibres (S.sspPosOne , S.sspPosOne) (S.sspZero , S.sspNegOne) ()
orbitFibres (S.sspPosOne , S.sspPosOne) (S.sspZero , S.sspZero) ()
orbitFibres (S.sspPosOne , S.sspPosOne) (S.sspZero , S.sspPosOne) ()
orbitFibres (S.sspPosOne , S.sspPosOne) (S.sspPosOne , S.sspNegOne) ()
orbitFibres (S.sspPosOne , S.sspPosOne) (S.sspPosOne , S.sspZero) ()
orbitFibres (S.sspPosOne , S.sspPosOne) (S.sspPosOne , S.sspPosOne) refl = inj₁ refl

UnorderedEq : Nine → Nine → Set
UnorderedEq x y = (probes x ≡ probes y) ⊎ (swap (probes x) ≡ probes y)

orbitToUnordered : ∀ x y → orbit x ≡ orbit y → UnorderedEq x y
orbitToUnordered x y eq with orbitFibres x y eq
... | inj₁ same = inj₁ (cong probes same)
... | inj₂ opposite = inj₂ (trans (sym (probeSwap x)) (cong probes opposite))

unorderedToOrbit : ∀ x y → UnorderedEq x y → orbit x ≡ orbit y
unorderedToOrbit x y (inj₁ same) = cong orbit (probeInjective same)
unorderedToOrbit x y (inj₂ opposite) =
  trans (sym (orbitInvariant x))
    (cong orbit (probeInjective (trans (probeSwap x) opposite)))

Support : Set
Support = H.AntipodalClass3 × H.AntipodalClass3

support : Nine → Support
support (a , b) = H.classifyAntipodal3 a , H.classifyAntipodal3 b

supportFromFive : O.AntipodalClass9 → Support
supportFromFive O.centre9 = H.centre3 , H.centre3
supportFromFive O.firstAxis9 = H.nonzero3 , H.centre3
supportFromFive O.secondAxis9 = H.centre3 , H.nonzero3
supportFromFive O.sameSignDiagonal9 = H.nonzero3 , H.nonzero3
supportFromFive O.oppositeSignDiagonal9 = H.nonzero3 , H.nonzero3

supportFactors : ∀ x → support x ≡ supportFromFive (orbit x)
supportFactors (S.sspNegOne , S.sspNegOne) = refl
supportFactors (S.sspNegOne , S.sspZero) = refl
supportFactors (S.sspNegOne , S.sspPosOne) = refl
supportFactors (S.sspZero , S.sspNegOne) = refl
supportFactors (S.sspZero , S.sspZero) = refl
supportFactors (S.sspZero , S.sspPosOne) = refl
supportFactors (S.sspPosOne , S.sspNegOne) = refl
supportFactors (S.sspPosOne , S.sspZero) = refl
supportFactors (S.sspPosOne , S.sspPosOne) = refl

supportQuestions : Q.InquiryQuestionFamily Nine ⊤
supportQuestions = Q.inquiryQuestionFamily (λ _ → Support) (λ _ → support)

supportFactorsThroughFive : Q.FactorsThrough supportQuestions orbit tt
supportFactorsThroughFive = Q.factorsThrough supportFromFive supportFactors

fineQuestions : Q.InquiryQuestionFamily Nine ⊤
fineQuestions = Q.inquiryQuestionFamily (λ _ → E.Eisenstein) (λ _ → embed)

fineFactorsThroughProbes : Q.FactorsThrough fineQuestions probes tt
fineFactorsThroughProbes = Q.factorsThrough reopen (λ x → sym (probeExact x))

diagonalsDistinct : O.sameSignDiagonal9 ≡ O.oppositeSignDiagonal9 → ⊥
diagonalsDistinct ()

orbitQuestions : Q.InquiryQuestionFamily Nine ⊤
orbitQuestions = Q.inquiryQuestionFamily (λ _ → O.AntipodalClass9) (λ _ → orbit)

fiveDoesNotFactorThroughSupport : Q.FactorsThrough orbitQuestions support tt → ⊥
fiveDoesNotFactorThroughSupport f = diagonalsDistinct
  (trans (Q.factorisation f (S.sspPosOne , S.sspPosOne))
         (sym (Q.factorisation f (S.sspPosOne , S.sspNegOne))))

module DASHI.Cognition.Teleodynamics.E8SignedReferenceQueryExact where

-- Johl Brown / DASHI, ChatGPT-assisted. Classical polarization and
-- Eisenstein arithmetic, original C3/ambient E8 receiver, Theodosiadis
-- and the #1582 stationary reflection result retain distinct credit.
-- Actual query on originalMarked, not a new Fourier transform.
-- Source-written, no physical availability of coherent references assumed.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; _+_; _-_; _*_; normalize)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as C
import DASHI.Cognition.Teleodynamics.E8AmbientSpectralReopeningExact as A
import DASHI.Cognition.Teleodynamics.E8AmbientOriginalChartExact as O
import DASHI.Cognition.Teleodynamics.E8RamifiedWaveRefinementExact as W
import DASHI.Core.ConsumerDescentMinimalObserverExact as D

subtract : C.Cyclotomic3 → C.Cyclotomic3 → C.Cyclotomic3
subtract (C.cyc a b) (C.cyc c d) = C.cyc (a - c) (b - d)

contrast : C.Cyclotomic3 → C.Cyclotomic3 → ℚ
contrast z r = A.norm (z C.+C r) - A.norm (subtract z r)

observe : C.Cyclotomic3 → ℚ × ℚ
observe z = contrast z C.oneC , contrast z C.omega

oneContrast : (a b : ℚ) → contrast (C.cyc a b) C.oneC ≡ 4 * a - 2 * b
oneContrast a b = Ring.solve-∀

omegaContrast : (a b : ℚ) → contrast (C.cyc a b) C.omega ≡ 4 * b - 2 * a
omegaContrast a b = Ring.solve-∀

sixth : ℚ
sixth = normalize 1 6

decode : ℚ × ℚ → C.Cyclotomic3
decode (p , q) = C.cyc (sixth * (2 * p + q)) (sixth * (p + 2 * q))

decodeExact : (z : C.Cyclotomic3) → decode (observe z) ≡ z
decodeExact (C.cyc a b)
  rewrite oneContrast a b | omegaContrast a b =
  C.cyc-ext Ring.solve-∀ Ring.solve-∀

-- Norm and the real reference cannot distinguish conjugate states.
normConjugate : (z : C.Cyclotomic3) → A.norm (C.conjC z) ≡ A.norm z
normConjugate (C.cyc a b) = Ring.solve-∀

oneConjugate : (z : C.Cyclotomic3) → contrast (C.conjC z) C.oneC ≡ contrast z C.oneC
oneConjugate (C.cyc a b) = Ring.solve-∀

-- The second reference is sufficient, even on the reflection-fixed
-- locus; no branch on an undecidable constructive real sign.
sufficient : ∀ {Y : Set} (q : C.Cyclotomic3 → Y) → D.ConsumerSufficient observe q
sufficient q x y eq =
  cong q (trans (sym (decodeExact x)) (trans (cong decode eq) (decodeExact y)))

query : A.Ambient → W.Word 4 → ℚ × ℚ
query f p = observe (O.originalMarked f p)

queryExact : (f : A.Ambient) (p : W.Word 4) →
  decode (query f p) ≡ O.originalMarked f p
queryExact f p = decodeExact (O.originalMarked f p)

querySufficient : (p : W.Word 4) →
  D.ConsumerSufficient (λ f → query f p) (λ f → O.originalMarked f p)
querySufficient p x y eq =
  trans (sym (queryExact x p)) (trans (cong decode eq) (queryExact y p))

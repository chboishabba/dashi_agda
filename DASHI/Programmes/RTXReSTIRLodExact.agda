module DASHI.Programmes.RTXReSTIRLodExact where

-- Source-bound finite algebraic receiver. No claim of continuous GRIS
-- measure theory, physical mesh correspondence, or unbiased renderer.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import DASHI.Core.AttributedSourceCore as S
import DASHI.Codec.IndexedCubeGeometryChartExact as G

restirSource : S.AttributedSource
restirSource = S.mkDOISource
  "Benedikt Bitterli et al." "Spatiotemporal reservoir resampling for real-time ray tracing with dynamic direct lighting"
  "ACM Transactions on Graphics" "2020" "10.1145/3386569.3392481"
  "https://doi.org/10.1145/3386569.3392481" S.academicArticleSource
  "Original ReSTIR; finite conditional estimator receiver only." S.publicAttribution

grisSource : S.AttributedSource
grisSource = S.mkDOISource
  "Daqi Lin et al." "Generalized Resampled Importance Sampling: Foundations of ReSTIR"
  "ACM Transactions on Graphics" "2022" "10.1145/3528223.3530158"
  "https://doi.org/10.1145/3528223.3530158" S.academicArticleSource
  "Original GRIS and shift weight; no imported proof authority." S.publicAttribution

lodSource : S.AttributedSource
lodSource = S.mkDOISource
  "Yu-Chen Wang; Markus Kettunen; Daqi Lin; Chris Wyman; Lifan Wu; Shuang Zhao"
  "Real-Time Level-of-Detail Rendering with ReSTIR"
  "SIGGRAPH Conference Papers" "2026" "10.1145/3799902.3811100"
  "https://doi.org/10.1145/3799902.3811100" S.academicArticleSource
  "Section 4 partial UV matching and differential area ratio; separate DASHI canonical-sheet comparison."
  S.publicAttribution

-- U is a common admitted sheet domain; unmatched regions are outside U.
-- Reuse the original reversible Chart, not an additional identity ontology.
shift : ∀ {U : Set} (a b : G.Chart U) → G.Coordinates a → G.Coordinates b
shift a b x = G.encode b (G.decode a x)

shiftInverse : ∀ {U : Set} (a b : G.Chart U) (x : G.Coordinates a) →
  shift b a (shift a b x) ≡ x
shiftInverse a b x rewrite G.decodeEncode b (G.decode a x) =
  G.encodeDecode a x

shiftCompose : ∀ {U : Set} (a b c : G.Chart U) (x : G.Coordinates a) →
  shift b c (shift a b x) ≡ shift a c x
shiftCompose a b c x rewrite G.decodeEncode b (G.decode a x) = refl

-- Conditional on a candidate list, P*W = target*factor, target*inverse=1.
-- Factor is the already MIS/UCW/Jacobian-corrected contribution factor.
-- Positivity, sampling law, coverage and input UCW are separate premises.
reassociate : ∀ (p w inv f : ℚ) →
  p * (w * inv * f) ≡ (p * w) * inv * f
reassociate p w inv f = solve-∀

targetReassociate : ∀ (t a inv f : ℚ) →
  (t * a) * inv * f ≡ a * (t * inv) * f
targetReassociate t a inv f = solve-∀

oneEliminate : ∀ (a f : ℚ) → a * 1ℚ * f ≡ a * f
oneEliminate a f = solve-∀

conditionalTerm : ∀ (p w t a inv f : ℚ) →
  p * w ≡ t * a → t * inv ≡ 1ℚ →
  p * (w * inv * f) ≡ a * f
conditionalTerm p w t a inv f pw ti =
  trans (reassociate p w inv f)
    (trans (cong (λ z → z * inv * f) pw)
      (trans (targetReassociate t a inv f)
        (trans (cong (λ z → a * z * f) ti) (oneEliminate a f))))

record ConditionalCandidate (w : ℚ) : Set where
  field
    probability target factor reciprocal integrand : ℚ
    probabilityLaw : probability * w ≡ target * factor
    reciprocalLaw : target * reciprocal ≡ 1ℚ

open ConditionalCandidate

expected : ∀ {w} → List (ConditionalCandidate w) → ℚ
expected [] = 0ℚ
expected {w} (c ∷ cs) =
  probability c * (w * reciprocal c * integrand c) + expected cs

complete : ∀ {w} → List (ConditionalCandidate w) → ℚ
complete [] = 0ℚ
complete (c ∷ cs) = factor c * integrand c + complete cs

conditionalExpectation : ∀ {w} (cs : List (ConditionalCandidate w)) →
  expected cs ≡ complete cs
conditionalExpectation [] = refl
conditionalExpectation {w} (c ∷ cs) =
  cong₂ _+_
    (conditionalTerm (probability c) w (target c) (factor c)
      (reciprocal c) (integrand c) (probabilityLaw c) (reciprocalLaw c))
    (conditionalExpectation cs)

-- Deterministic baseline plus signed residual. Weighted conditional
-- expectation above applies to integrand (f-b), not a positive radiance
-- assumption. Common denominator and continuous physical weld separate.
residualSplit : ∀ (a f b : ℚ) → a * b + a * (f - b) ≡ a * f
residualSplit a f b = solve-∀

-- Scalar surface area density ratio cancellation, expressed without a
-- division operator. The actual geometric area producer remains separate.
areaAssoc : ∀ (old j f : ℚ) → old * (j * f) ≡ (old * j) * f
areaAssoc old j f = solve-∀

areaTransport : ∀ (old new j f : ℚ) →
  old * j ≡ new → old * (j * f) ≡ new * f
areaTransport old new j f eq = trans (areaAssoc old j f) (cong (λ z → z * f) eq)


-- Kern, Brüll, Kastning, Grosch, Guided ReSTIR FG+ (EGSR 2026,
-- 10.2312/SR20261001); Hong, Duan, Wang, Yuksel, Zeltner, Lin
-- Sample Space Partitioning and Spatiotemporal Resampling for
-- Specular Manifold Sampling (SIGGRAPH Asia 2025). Retain proposals
-- separately from current physical contribution factors.
-- Neither source is claimed to prove this DASHI finite adapter.
guidedExpectation :
  ∀ (w w′ : ℚ) (old : List (ConditionalCandidate w))
    (new : List (ConditionalCandidate w′)) →
    complete old ≡ complete new → expected old ≡ expected new
guidedExpectation w w′ old new sameComplete =
  trans (conditionalExpectation old)
    (trans sameComplete (sym (conditionalExpectation new)))

guidedFGSource : S.AttributedSource
guidedFGSource = S.mkDOISource
  "René Kern; Felix Brüll; Jonas Kastning; Thorsten Grosch"
  "Guided ReSTIR FG+: Photon Resampling for Large Scenes and Many Lights"
  "EGSR" "2026" "10.2312/SR20261001"
  "https://doi.org/10.2312/SR20261001" S.academicArticleSource
  "Guided photon proposals, backprojection and replay. Conditional finite proposal adapter only." S.publicAttribution

partitionedSMSSource : S.AttributedSource
partitionedSMSSource = S.mkDOISource
  "Pengpei Hong; Meng Duan; Beibei Wang; Cem Yuksel; Tizian Zeltner; Daqi Lin"
  "Sample Space Partitioning and Spatiotemporal Resampling for Specular Manifold Sampling"
  "SIGGRAPH Asia" "2025" "10.1145/3757377.3763927"
  "https://doi.org/10.1145/3757377.3763927" S.academicArticleSource
  "Partitioned Newton walks and spatiotemporal sample reuse; no implemented manifold solver." S.publicAttribution

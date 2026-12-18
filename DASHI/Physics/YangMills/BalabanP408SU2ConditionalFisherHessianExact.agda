{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408SU2ConditionalFisherHessianExact where

------------------------------------------------------------------------
-- P.408 SU(2) CONDITIONAL FISHER/HESSIAN WELD
--
-- Source calibration:
--   K. G. Wilson, "Confinement of Quarks", Phys. Rev. D 10 (1974),
--   2445--2459, DOI: 10.1103/PhysRevD.10.2445.
--   B. C. Hall, Lie Groups, Lie Algebras, and Representations, 2nd ed.,
--   DOI: 10.1007/978-3-319-13467-3.
--
-- DASHI reconstruction:
--   On one SU(2) Haar conditional, the divergence-free tangent field
--   X_i = q0*d_i - qi*d_0 applied to qi*exp(kappa*q0) gives
--
--       kappa E[qi^2] = E[q0].
--
--   Hence the literal Wilson score variance kappa^2 E[qi^2] equals the
--   expected Wilson second variation kappa E[q0].  This is a local source
--   weld.  It does not assert the simultaneous-link martingale assembly,
--   the P.33 projected cutoff-uniform floor, or the Clay completion.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using (map)
open import Data.Rational.Base using (ℚ; 0ℚ; _*_; _≤_; _<_)
import Data.Rational.Properties as ℚP
import Data.Rational.Tactic.RingSolver as ℚRing
open import Relation.Binary.PropositionalEquality using
  (cong; sym; trans; subst)

------------------------------------------------------------------------
-- Local Haar/Fisher/Hessian certificate.
------------------------------------------------------------------------

record SU2ConditionalFisherHessianCertificate : Set₁ where
  field
    kappa qiSquared q0 fisher hessian : ℚ

    kappaPositive : 0ℚ < kappa
    qiSquaredNonnegative : 0ℚ ≤ qiSquared

    -- Haar integration by parts for X_i(q_i exp(kappa q_0)).
    haarTangentIdentity : kappa * qiSquared ≡ q0

    -- Literal score and Wilson second-variation interpretations.
    fisherIsLiteralScoreVariance :
      fisher ≡ kappa * kappa * qiSquared
    hessianIsWilsonSecondVariation :
      hessian ≡ kappa * q0

open SU2ConditionalFisherHessianCertificate public

conditionalFisherEqualsWilsonHessian :
  (data : SU2ConditionalFisherHessianCertificate) →
  fisher data ≡ hessian data
conditionalFisherEqualsWilsonHessian data =
  let
    associate :
      fisher data ≡ data.kappa * (data.kappa * qiSquared data)
    associate =
      trans
        (fisherIsLiteralScoreVariance data)
        (ℚRing.solve [])

    integrate :
      data.kappa * (data.kappa * qiSquared data)
      ≡ data.kappa * q0 data
    integrate = cong (λ value → data.kappa * value)
      (haarTangentIdentity data)
  in
  trans associate
    (trans integrate (sym (hessianIsWilsonSecondVariation data)))

conditionalFisherComponentwiseEqualsWilsonHessian :
  (data : SU2ConditionalFisherHessianCertificate) →
  (coefficient : ℚ) →
  coefficient * coefficient * fisher data
  ≡ coefficient * coefficient * hessian data
conditionalFisherComponentwiseEqualsWilsonHessian data coefficient =
  cong (λ value → coefficient * coefficient * value)
    (conditionalFisherEqualsWilsonHessian data)

------------------------------------------------------------------------
-- Direct local reserve transport.
------------------------------------------------------------------------

record SU2ConditionalPhysicalReserve : Set₁ where
  field
    fisherCertificate : SU2ConditionalFisherHessianCertificate
    delta D : ℚ
    physicalFloor : delta * D ≤ hessian fisherCertificate

open SU2ConditionalPhysicalReserve public

conditionalFisherReserve :
  (data : SU2ConditionalPhysicalReserve) →
  delta data * D data ≤ fisher (fisherCertificate data)
conditionalFisherReserve data =
  subst
    (λ value → delta data * D data ≤ value)
    (conditionalFisherEqualsWilsonHessian (fisherCertificate data))
    (physicalFloor data)

conditionalFisherHessianLevel : Set₁
conditionalFisherHessianLevel = SU2ConditionalPhysicalReserve

------------------------------------------------------------------------
-- Finite simultaneous-link assembly.
------------------------------------------------------------------------
--
-- The local certificate is indexed by one conditional SU(2) fibre.  The
-- original Wilson transfer uses a finite family of such fibres, so the
-- first global transport is the literal sum over that same family.  This
-- theorem does not replace the interacting conditional law or assert a
-- cutoff-uniform floor; it removes the purely combinatorial gap between the
-- component Fisher costs and the component Wilson Hessians.

sumℚ : List ℚ → ℚ
sumℚ [] = 0ℚ
sumℚ (value ∷ values) = value + sumℚ values

sumConditionalFisherEqualsWilsonHessian :
  (certificates : List SU2ConditionalFisherHessianCertificate) →
  sumℚ (map fisher certificates)
  ≡ sumℚ (map hessian certificates)
sumConditionalFisherEqualsWilsonHessian [] = refl
sumConditionalFisherEqualsWilsonHessian (certificate ∷ certificates) =
  trans
    (cong (λ value → fisher certificate + value)
      (sumConditionalFisherEqualsWilsonHessian certificates))
    (cong (_+ sumℚ (map hessian certificates))
      (conditionalFisherEqualsWilsonHessian certificate))

sumConditionalFisherEqualsWilsonHessianLevel : ProofLevel
sumConditionalFisherEqualsWilsonHessianLevel = machineChecked

------------------------------------------------------------------------
-- Indexed weighted family assembly.
------------------------------------------------------------------------
--
-- The unweighted list theorem above is not the object used by the original
-- Wilson transfer: link fibres carry cutoff- and witness-dependent weights.
-- This is the exact finite-family transport needed before any uniform
-- estimate is attempted.  It deliberately keeps the physical floor as an
-- input; no independent-fibre or product-law assumption is introduced.
------------------------------------------------------------------------

weightedFisher : List (ℚ × SU2ConditionalFisherHessianCertificate) → ℚ
weightedFisher [] = 0ℚ
weightedFisher ((weight , certificate) ∷ entries) =
  weight * fisher certificate + weightedFisher entries

weightedHessian : List (ℚ × SU2ConditionalFisherHessianCertificate) → ℚ
weightedHessian [] = 0ℚ
weightedHessian ((weight , certificate) ∷ entries) =
  weight * hessian certificate + weightedHessian entries

weightedConditionalFisherEqualsWilsonHessian :
  (entries : List (ℚ × SU2ConditionalFisherHessianCertificate)) →
  weightedFisher entries ≡ weightedHessian entries
weightedConditionalFisherEqualsWilsonHessian [] = refl
weightedConditionalFisherEqualsWilsonHessian
  ((weight , certificate) ∷ entries) =
  trans
    (cong (λ value → weight * value + weightedFisher entries)
      (conditionalFisherEqualsWilsonHessian certificate))
    (cong (λ value → weight * hessian certificate + value)
      (weightedConditionalFisherEqualsWilsonHessian entries))

-- A global floor may now be stated against the weighted Wilson Hessian and
-- transported to the weighted Fisher/Gram side on the identical finite
-- family.  This is the bidi middle consumed by a later original-transfer
-- producer: the producer must still inhabit `physicalWeightedFloor`.
record WeightedSU2ConditionalPhysicalFamily : Set₁ where
  field
    entries : List (ℚ × SU2ConditionalFisherHessianCertificate)
    physicalWeightedFloor : ℚ
    floorAtWilsonHessian : physicalWeightedFloor ≤ weightedHessian entries

open WeightedSU2ConditionalPhysicalFamily public

weightedConditionalFisherFloor :
  (data : WeightedSU2ConditionalPhysicalFamily) →
  physicalWeightedFloor data ≤ weightedFisher (entries data)
weightedConditionalFisherFloor data =
  subst
    (λ value → physicalWeightedFloor data ≤ value)
    (weightedConditionalFisherEqualsWilsonHessian (entries data))
    (floorAtWilsonHessian data)

weightedConditionalFisherHessianAssemblyLevel : ProofLevel
weightedConditionalFisherHessianAssemblyLevel = machineChecked

-- The cutoff-uniform shape is just the indexed version of the same middle.
-- It is intentionally a producer interface: `floorAt` must be proved on the
-- original Wilson witness with one fixed `physicalWeightedFloor`.
record IndexedWeightedSU2ConditionalPhysicalFamily : Set₁ where
  field
    entriesAt : Nat → List (ℚ × SU2ConditionalFisherHessianCertificate)
    physicalWeightedFloor : ℚ
    floorAt : ∀ cutoff →
      physicalWeightedFloor ≤ weightedHessian (entriesAt cutoff)

open IndexedWeightedSU2ConditionalPhysicalFamily public

indexedWeightedConditionalFisherFloor :
  (data : IndexedWeightedSU2ConditionalPhysicalFamily) → ∀ cutoff →
  physicalWeightedFloor data ≤ weightedFisher (entriesAt data cutoff)
indexedWeightedConditionalFisherFloor data cutoff =
  subst
    (λ value → physicalWeightedFloor data ≤ value)
    (weightedConditionalFisherEqualsWilsonHessian (entriesAt data cutoff))
    (floorAt data cutoff)

indexedWeightedConditionalFisherHessianAssemblyLevel : ProofLevel
indexedWeightedConditionalFisherHessianAssemblyLevel = machineChecked


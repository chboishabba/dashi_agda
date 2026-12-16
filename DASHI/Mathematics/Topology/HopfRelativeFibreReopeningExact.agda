module DASHI.Mathematics.Topology.HopfRelativeFibreReopeningExact where

-- JMD/DASHI: actual relative phase, not an assumed global section.
-- Anchor is a selected point of one witnessed fibre. Reuse the
-- original coarse/fine kernel and U1 transition owner.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
import DASHI.Physics.YangMills.BalabanSU2QuaternionCarrier as Q
import DASHI.Physics.Electromagnetism.U1SU2GroupTorusExact as U
import DASHI.Mathematics.Topology.HopfQuaternionAxisProjectionExact as H
import DASHI.Mathematics.Topology.HopfU1CosetOrbitExact as O
import DASHI.Mathematics.Topology.HopfU1TransitionCocycleExact as T
import DASHI.Mathematics.Topology.HopfAxisRelativeCompletionExact as C
import DASHI.Core.CoarseFineRelativeFibreExact as F

cancelPhase : (g : O.Total) (u : O.Phase) →
  Q.su2Multiply (Q.su2Inverse g) (O.rightPhase g u) ≡ O.phase u
cancelPhase g u =
  trans (sym (Q.su2MultiplyAssociative (Q.su2Inverse g) g (O.phase u)))
    (trans (cong (λ x → Q.su2Multiply x (O.phase u)) (Q.su2InverseLeft g))
      (Q.su2IdentityLeft (O.phase u)))

phaseUnique : (g : O.Total) (u v : O.Phase) →
  O.rightPhase g u ≡ O.rightPhase g v → u ≡ v
phaseUnique g u v e =
  O.phaseInclusionInjective u v
    (trans (sym (cancelPhase g u))
      (trans (cong (Q.su2Multiply (Q.su2Inverse g)) e) (cancelPhase g v)))

relativePhase : (g h : O.Total) → H.axisMap g ≡ H.axisMap h → O.Phase
relativePhase = H.axisFibreWitness C.canonicalAxisClassification

relativePaid : (g h : O.Total) (e : H.axisMap g ≡ H.axisMap h) →
  O.rightPhase g (relativePhase g h e) ≡ h
relativePaid = H.axisFibreWitnessPaid C.canonicalAxisClassification

relativeComposition : (g h k : O.Total) →
  (e : H.axisMap g ≡ H.axisMap h) →
  (f : H.axisMap h ≡ H.axisMap k) →
  U.u1Multiply (relativePhase g h e) (relativePhase h k f) ≡
    relativePhase g k (trans e f)
relativeComposition g h k e f =
  phaseUnique g _ _
    (trans (sym (O.rightComposition g (relativePhase g h e) (relativePhase h k f)))
      (trans (cong (λ x → O.rightPhase x (relativePhase h k f)) (relativePaid g h e))
        (trans (relativePaid h k f) (sym (relativePaid g k (trans e f))))))

-- The transition in a common anchored chart is exactly the existing
-- T.transition, not a parallel phase difference.
anchoredTransition : (g h k : O.Total) →
  (e : H.axisMap g ≡ H.axisMap h) →
  (f : H.axisMap h ≡ H.axisMap k) →
  relativePhase h k f ≡ T.transition (relativePhase g h e) (relativePhase g k (trans e f))
anchoredTransition g h k e f =
  let a = relativePhase g h e
      b = relativePhase h k f
      c = relativePhase g k (trans e f)
  in trans (sym (U.u1IdentityLeft b))
    (trans (cong (λ x → U.u1Multiply x b) (sym (U.u1InverseLeft a)))
      (trans (U.u1MultiplyAssociative (U.u1Inverse a) a b)
        (cong (U.u1Multiply (U.u1Inverse a)) (relativeComposition g h k e f))))

module Anchored (g : O.Total) where
  Fibre : Set
  Fibre = Σ O.Total (λ h → H.axisMap g ≡ H.axisMap h)

  encode : Fibre → O.Phase
  encode (h , e) = relativePhase g h e

  decode : O.Phase → Fibre
  decode u = O.rightPhase g u , sym (H.canonicalAxisPhaseInvariant g u)

  fibreExt : (x y : Fibre) → proj₁ x ≡ proj₁ y → x ≡ y
  fibreExt (h , e) (.h , f) refl =
    cong (λ p → h , p) (Q.unitNormProofIrrelevance e f)

  decodeEncode : (x : Fibre) → decode (encode x) ≡ x
  decodeEncode (h , e) = fibreExt (decode (relativePhase g h e)) (h , e) (relativePaid g h e)

  encodeDecode : (u : O.Phase) → encode (decode u) ≡ u
  encodeDecode u = phaseUnique g _ u (relativePaid g (O.rightPhase g u) (proj₂ (decode u)))

  reopening : F.CoarseFineReopening Fibre
  reopening = F.coarseFineReopening ⊤ O.Phase (λ _ → tt) encode
    (λ _ → decode) decodeEncode

-- A global continuous section is NOT asserted. This is a local/anchored
-- fibre code with exact inverse; a chart atlas supplies compatible anchors.

module DASHI.Mathematics.Topology.HopfAxisRelativeCompletionExact where

-- Classical SU(2)/U(1) centralizer, on the actual DASHI real carrier.
-- No new real axioms. Smooth atlas and surjectivity onto a sphere
-- are distinct from the existing witnessed fibre record.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans; subst)
open import Data.List.Base using ([]; _∷_)
open import Data.Sum using (inj₁; inj₂)
open import DASHI.Foundations.RealAnalysisAxioms as R using
  (ℝ; _≤ℝ_; ≤ℝ-total; ≤ℝ-antisym; negℝ-order)
open import DASHI.Physics.YangMills.BalabanSU2QuaternionCarrier as Q using
  (_*q_; -R_; zeroR)
import Tactic.RingSolver as Solver
import DASHI.Mathematics.Topology.HopfQuaternionAxisProjectionExact as H
import DASHI.Mathematics.Topology.HopfU1PrincipalBundleObligationsExact as B
import DASHI.Mathematics.Topology.HopfU1CosetOrbitExact as O

k : Q.Quaternion
k = H.axisQuaternion

assoc : (a b c : Q.Quaternion) → (a *q b) *q c ≡ a *q (b *q c)
assoc = Q.quaternionMultiplyAssociative

negFixedZero : (x : ℝ) → x ≡ -R x → x ≡ zeroR
negFixedZero x e with ≤ℝ-total x zeroR
... | inj₁ p = ≤ℝ-antisym p
  (subst (λ t → zeroR ≤ℝ t) (sym e)
    (subst (λ t → t ≤ℝ (-R x)) Q.-0#≈0# (negℝ-order p)))
... | inj₂ p = ≤ℝ-antisym
  (subst (λ t → t ≤ℝ zeroR) (sym e)
    (subst (λ t → (-R x) ≤ℝ t) Q.-0#≈0# (negℝ-order p))) p

axisTimes : (g : O.Total) →
  H.axisMap g *q Q.quaternion g ≡ Q.quaternion g *q k
axisTimes g =
  trans (assoc (Q.quaternion g *q k) (Q.quaternion (Q.su2Inverse g)) (Q.quaternion g))
    (trans (cong ((Q.quaternion g *q k) *q_) (cong Q.quaternion (Q.su2InverseLeft g)))
      (Q.quaternionOneRight (Q.quaternion g *q k)))

inverseAxis : (g : O.Total) →
  Q.quaternion (Q.su2Inverse g) *q H.axisMap g ≡ k *q Q.quaternion (Q.su2Inverse g)
inverseAxis g =
  trans (sym (assoc (Q.quaternion (Q.su2Inverse g)) (Q.quaternion g *q k) (Q.quaternion (Q.su2Inverse g))))
    (cong (λ a → a *q Q.quaternion (Q.su2Inverse g))
      (trans (sym (assoc (Q.quaternion (Q.su2Inverse g)) (Q.quaternion g) k))
        (trans (cong (_*q k) (cong Q.quaternion (Q.su2InverseLeft g)))
          (Q.quaternionOneLeft k))))

relative : O.Total → O.Total → Q.Quaternion
relative g h = Q.quaternion (Q.su2Inverse g) *q Q.quaternion h

relativeProduct : (g h : O.Total) →
  Q.quaternion (Q.su2Multiply (Q.su2Inverse g) h) ≡ relative g h
relativeProduct (Q.su2q g gu) (Q.su2q h hu) = refl

relativeCommutes : (g h : O.Total) → H.axisMap g ≡ H.axisMap h →
  relative g h *q k ≡ k *q relative g h
relativeCommutes g h e =
  let gi = Q.quaternion (Q.su2Inverse g)
      hv = Q.quaternion h
  in
  trans (assoc gi hv k)
    (trans (cong (gi *q_) (sym (axisTimes h)))
      (trans (cong (λ a → gi *q (a *q hv)) (sym e))
        (trans (sym (assoc gi (H.axisMap g) hv))
          (trans (cong (_*q hv) (inverseAxis g))
            (assoc k gi hv)))))

commutesTransverseOne : (q : Q.Quaternion) → q *q k ≡ k *q q → Q.q1 q ≡ zeroR
commutesTransverseOne (Q.quat a b c d) e =
  let left : Q.q2 (k *q Q.quat a b c d) ≡ b
      left = Solver.solve (a ∷ b ∷ c ∷ d ∷ []) Q.realSolverRing
      right : Q.q2 (Q.quat a b c d *q k) ≡ -R b
      right = Solver.solve (a ∷ b ∷ c ∷ d ∷ []) Q.realSolverRing
  in negFixedZero b (trans (sym left) (trans (cong Q.q2 (sym e)) right))

commutesTransverseTwo : (q : Q.Quaternion) → q *q k ≡ k *q q → Q.q2 q ≡ zeroR
commutesTransverseTwo (Q.quat a b c d) e =
  let left : Q.q1 (Q.quat a b c d *q k) ≡ c
      left = Solver.solve (a ∷ b ∷ c ∷ d ∷ []) Q.realSolverRing
      right : Q.q1 (k *q Q.quat a b c d) ≡ -R c
      right = Solver.solve (a ∷ b ∷ c ∷ d ∷ []) Q.realSolverRing
  in negFixedZero c (trans (sym left) (trans (cong Q.q1 e) right))

canonicalTransverseCancellation : H.RelativeAxisTransverseCancellation
canonicalTransverseCancellation = record
  { transverseOne = λ g h e →
      trans (cong Q.q1 (relativeProduct g h))
        (commutesTransverseOne (relative g h) (relativeCommutes g h e))
  ; transverseTwo = λ g h e →
      trans (cong Q.q2 (relativeProduct g h))
        (commutesTransverseTwo (relative g h) (relativeCommutes g h e))
  }

canonicalAxisClassification : H.AxisOrbitClassification
canonicalAxisClassification = H.axisClassificationFromTransverseCancellation canonicalTransverseCancellation

canonicalAxisNaturality : H.AxisFibreNaturality
canonicalAxisNaturality = H.axisNaturalityFromClassification canonicalAxisClassification

canonicalAxisPrincipal : B.CirclePrincipalBundle
canonicalAxisPrincipal = H.axisPrincipalBundleFromClassification canonicalAxisClassification

sameOrbitImpliesAxis : (g h : O.Total) → O.SameOrbit g h → H.axisMap g ≡ H.axisMap h
sameOrbitImpliesAxis g h (O.sameOrbit u e) =
  trans (sym (H.canonicalAxisPhaseInvariant g u)) (cong H.axisMap e)

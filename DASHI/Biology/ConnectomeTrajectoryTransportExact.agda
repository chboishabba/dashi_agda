module DASHI.Biology.ConnectomeTrajectoryTransportExact where

open import DASHI.Core.Prelude using (Nat; zero; suc; _≡_; refl; trans; cong)
open import DASHI.Biology.SpectralMemoryCausalConeExact using (Cone; retainedState)

-- A source-to-recipient chart is not assumed to be a biological identity.
-- Pointwise commuting dynamics suffice for arbitrary initial states and
-- time-varying drives, including across separately executed episode segments.

record Transport (S L U V : Set) : Set where
  field
    chart : S → L
    encode : U → V
    sourceStep : S → U → S
    latentStep : L → V → L
    commute : (s : S) (u : U) →
      chart (sourceStep s u) ≡ latentStep (chart s) (encode u)

data Drives (U : Set) : Set where
  done : Drives U
  more : U → Drives U → Drives U

run : {S U : Set} → (S → U → S) → S → Drives U → S
run f s done = s
run f s (more u us) = run f (f s u) us

encodeDrives : {U V : Set} → (U → V) → Drives U → Drives V
encodeDrives e done = done
encodeDrives e (more u us) = more (e u) (encodeDrives e us)

trajectory : {S L U V : Set} (p : Transport S L U V)
  (s : S) (us : Drives U) →
  Transport.chart p (run (Transport.sourceStep p) s us) ≡
  run (Transport.latentStep p) (Transport.chart p s)
      (encodeDrives (Transport.encode p) us)
trajectory p s done = refl
trajectory p s (more u us) =
  trans (trajectory p (Transport.sourceStep p s u) us)
    (cong (λ z → run (Transport.latentStep p) z
       (encodeDrives (Transport.encode p) us)) (Transport.commute p s u))

append : {U : Set} → Drives U → Drives U → Drives U
append done ys = ys
append (more u xs) ys = more u (append xs ys)

segmentLaw : {S U : Set} (f : S → U → S) (s : S)
  (xs ys : Drives U) →
  run f s (append xs ys) ≡ run f (run f s xs) ys
segmentLaw f s done ys = refl
segmentLaw f s (more u xs) ys = segmentLaw f (f s u) xs ys

-- Existing cone proof already accommodates arbitrary initial state,
-- provided demanded zero coordinates match; no zero-reset assumption.
carriedCone : {I X : Set} (c : Cone I X) (t : Nat) (i : I) →
  Cone.demanded c t i → Cone.source c t i ≡ Cone.reduced c t i
carriedCone = retainedState

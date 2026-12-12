module DASHI.Music.ChordJointMarginalReadbackExact where

-- JMD/DASHI: exact joint-cell recovery from the literal C3 x C4 carrier.
-- Classical CRT, contingency-table geometry and Fourier retain credit.
-- Reuse the existing Triple and Quad array owners. Source-written.

open import DASHI.Core.Prelude using (_≡_; refl; cong; sym)
open import Data.Product using (_×_; _,_)
open import Data.Rational.Base using (ℚ; _+_; _-_)
import Data.Rational.Tactic.RingSolver as Q
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as C3
import DASHI.Physics.Closure.R2P2C4GaussianSampledFourierBidiExact as C4
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverFactorizedRefinementExact as Factor

Grid : Set
Grid = C3.Triple (C4.Quad ℚ)

sum4 : C4.Quad ℚ → ℚ
sum4 (C4.quad a b c d) = a + b + c + d

rows : Grid → C3.Triple ℚ
rows = C3.mapTriple sum4

cols : Grid → C4.Quad ℚ
cols (C3.triple a b c) = C4.zipQuad _+_ (C4.zipQuad _+_ a b) c

record Interior : Set where
  constructor interior
  field a11 a12 a13 a21 a22 a23 : ℚ

inside : Grid → Interior
inside (C3.triple _ (C4.quad _ a b c) (C4.quad _ d e f)) =
  interior a b c d e f

record Code : Set where
  constructor code
  field rowSums : C3.Triple ℚ
        colSums : C4.Quad ℚ
        detail : Interior

encode : Grid → Code
encode f = code (rows f) (cols f) (inside f)

decode : Code → Grid
decode (code (C3.triple r0 r1 r2) (C4.quad c0 c1 c2 c3)
             (interior a b c d e f)) =
  let u = r1 - (a + b + c)
      v = r2 - (d + e + f)
  in C3.triple
       (C4.quad (c0 - u - v) (c1 - a - d) (c2 - b - e) (c3 - c - f))
       (C4.quad u a b c)
       (C4.quad v d e f)

recover00 : (a b c d e f g h i j k l : ℚ) →
  (a + e + i) - ((e + f + g + h) - (f + g + h)) -
    ((i + j + k + l) - (j + k + l)) ≡ a
recover00 = Q.solve-∀

recover0s : (a b c : ℚ) → (a + b + c) - b - c ≡ a
recover0s = Q.solve-∀

recoverr0 : (a b c d : ℚ) → (a + b + c + d) - (b + c + d) ≡ a
recoverr0 = Q.solve-∀

readback : (f : Grid) → decode (encode f) ≡ f
readback (C3.triple (C4.quad a b c d) (C4.quad e f g h) (C4.quad i j k l)) =
  C3.triple-ext
    (C4.quad-ext (recover00 a b c d e f g h i j k l)
      (recover0s b f j) (recover0s c g k) (recover0s d h l))
    (C4.quad-ext (recoverr0 e f g h) refl refl refl)
    (C4.quad-ext (recoverr0 i j k l) refl refl refl)

identityFactor : D.FactorsThrough encode (λ f → f)
identityFactor = Factor.factorizedRefinement decode (λ f → sym (readback f))

everyConsumerFactors : ∀ {Y : Set} (q : Grid → Y) → D.FactorsThrough encode q
everyConsumerFactors q =
  Factor.factorizedRefinement (λ c → q (decode c)) (λ f → cong q (sym (readback f)))

-- Redundant r0 is retained for source compatibility; actual independent
-- marginal coordinates are six. The six interior cells pay the full
-- residual for arbitrary rational fields. No cost bound on nonlinear probes.

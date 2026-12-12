module DASHI.Mathematics.CrossPollination.PleccativeCyclotomicFourierExact where

-- JMD/DASHI: same actual cyclotomic scalar used by E8 marked fibres.
-- The original Fourier transform and original antipodal decoder own
-- the two inverses; no identification of Hopf fibres with field fibres.
-- Source-written; sibling E8 marked receiver integration after merge.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as C
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as D
import DASHI.Mathematics.CrossPollination.PleccativeHopfDiagonalExact as P
import DASHI.Core.CoarseFineRelativeFibreExact as F

toE : C.Cyclotomic3 → E.Eisenstein
toE (C.cyc a b) = E.eisenstein a b

fromE : E.Eisenstein → C.Cyclotomic3
fromE (E.eisenstein a b) = C.cyc a b

scalarReadback : ∀ x → fromE (toE x) ≡ x
scalarReadback (C.cyc a b) = refl

scalarMultiply : ∀ x y → toE (x C.*C y) ≡ E.multiply (toE x) (toE y)
scalarMultiply (C.cyc a b) (C.cyc c d) = refl

encode : C.Cyclotomic3 → P.Probes
encode x = P.probe (toE x)

decode : P.Probes → C.Cyclotomic3
decode p = fromE (P.decode p)

decodeExact : ∀ x → decode (encode x) ≡ x
decodeExact x = trans (cong fromE (P.decodeProbe (toE x))) (scalarReadback x)

-- Apply to any actual marked spectral row, before its existing
-- dephasing and inverse. The exact coefficient is retained.
transport : C.Cyclotomic3 → C.Cyclotomic3 → P.Probes → P.Probes
transport u v p = encode ((u C.*C decode p) C.*C C.conjC v)

transportExact : ∀ u v x → decode (transport u v (encode x)) ≡
  (u C.*C x) C.*C C.conjC v
transportExact u v x rewrite decodeExact x = decodeExact ((u C.*C x) C.*C C.conjC v)

Signal : Set
Signal = C.Triple C.Cyclotomic3

Code : Set
Code = C.Triple P.Probes

encodeSpectrum : Signal → Code
encodeSpectrum = C.mapTriple encode

decodeSpectrum : Code → Signal
decodeSpectrum = C.mapTriple decode

spectrumExact : ∀ s → decodeSpectrum (encodeSpectrum s) ≡ s
spectrumExact (C.triple a b c) = C.triple-ext (decodeExact a) (decodeExact b) (decodeExact c)

forward : Signal → Code
forward f = encodeSpectrum (C.forward1 f)

inverse : Code → Signal
inverse p = C.inverse1 (decodeSpectrum p)

forwardInverse : ∀ f → inverse (forward f) ≡ f
forwardInverse f =
  trans (cong C.inverse1 (spectrumExact (C.forward1 f)))
    (C.oneDimensionalFourierInversion f)

-- Actual one-branch information-loss control on the Fourier carrier.
-- Distinct exact spectra with the same DC and same pleccative rows.
leftSpectrum rightSpectrum : Signal
leftSpectrum = C.triple C.zeroC (fromE (D.sub D.zero E.one)) C.zeroC
rightSpectrum = C.triple C.zeroC (fromE (D.sub D.zero E.omega)) C.zeroC

oneSide : Signal → C.Triple E.Eisenstein
oneSide f = C.mapTriple (λ x → D.coarse (toE x)) (C.forward1 f)

leftField rightField : Signal
leftField = C.inverse1 leftSpectrum
rightField = C.inverse1 rightSpectrum

sameCoarseSpectrum : oneSide leftField ≡ oneSide rightField
sameCoarseSpectrum rewrite C.oneDimensionalFourierForwardInverse leftSpectrum
  | C.oneDimensionalFourierForwardInverse rightSpectrum = refl

differentSpectrum : leftSpectrum ≡ rightSpectrum → ⊥
differentSpectrum ()

differentField : leftField ≡ rightField → ⊥
differentField eq = differentSpectrum
  (trans (sym (C.oneDimensionalFourierForwardInverse leftSpectrum))
    (trans (cong C.forward1 eq) (C.oneDimensionalFourierForwardInverse rightSpectrum)))

module DASHI.Music.ChordC3C4FourierWeldExact where

-- JMD/DASHI. Good-Thomas CRT and classical Fourier retain attribution.
-- Literally reuse the original C3 and C4 transforms on scalar components.
-- Q(omega,i) represented by real/imaginary Q(omega) pairs.
-- No assertion of a physical RH/NS or musical-acoustic correspondence.
-- Source-written; kernel pending.

open import DASHI.Core.Prelude using (_≡_; refl; cong)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as C3
import DASHI.Physics.Closure.R2P2C4GaussianFourierCharacterExact as G
import DASHI.Physics.Closure.R2P2C4GaussianSampledFourierBidiExact as C4

Scalar : Set
Scalar = C3.Cyclotomic3 × C3.Cyclotomic3

join3 : C3.Triple C3.Cyclotomic3 → C3.Triple C3.Cyclotomic3 → C3.Triple Scalar
join3 = C3.zipTriple _,_

split3a split3b : C3.Triple Scalar → C3.Triple C3.Cyclotomic3
split3a = C3.mapTriple proj₁
split3b = C3.mapTriple proj₂

split3aJoin : ∀ a b → split3a (join3 a b) ≡ a
split3aJoin (C3.triple a b c) (C3.triple d e f) = refl

split3bJoin : ∀ a b → split3b (join3 a b) ≡ b
split3bJoin (C3.triple a b c) (C3.triple d e f) = refl

join3Split : ∀ a → join3 (split3a a) (split3b a) ≡ a
join3Split (C3.triple (a , b) (c , d) (e , f)) = refl

forward3 inverse3 : C3.Triple Scalar → C3.Triple Scalar
forward3 a = join3 (C3.forward1 (split3a a)) (C3.forward1 (split3b a))
inverse3 a = join3 (C3.inverse1 (split3a a)) (C3.inverse1 (split3b a))

round3 : ∀ a → inverse3 (forward3 a) ≡ a
round3 a
  rewrite split3aJoin (C3.forward1 (split3a a)) (C3.forward1 (split3b a))
        | split3bJoin (C3.forward1 (split3a a)) (C3.forward1 (split3b a))
        | C3.oneDimensionalFourierInversion (split3a a)
        | C3.oneDimensionalFourierInversion (split3b a) = join3Split a

back3 : ∀ a → forward3 (inverse3 a) ≡ a
back3 a
  rewrite split3aJoin (C3.inverse1 (split3a a)) (C3.inverse1 (split3b a))
        | split3bJoin (C3.inverse1 (split3a a)) (C3.inverse1 (split3b a))
        | C3.oneDimensionalFourierForwardInverse (split3a a)
        | C3.oneDimensionalFourierForwardInverse (split3b a) = join3Split a

component0 component1 : Scalar → G.Gaussian4
component0 (C3.cyc a b , C3.cyc c d) = G.gauss a c
component1 (C3.cyc a b , C3.cyc c d) = G.gauss b d

joinScalar : G.Gaussian4 → G.Gaussian4 → Scalar
joinScalar (G.gauss a c) (G.gauss b d) = C3.cyc a b , C3.cyc c d

join4 : C4.Quad G.Gaussian4 → C4.Quad G.Gaussian4 → C4.Quad Scalar
join4 = C4.zipQuad joinScalar

split4a split4b : C4.Quad Scalar → C4.Quad G.Gaussian4
split4a = C4.mapQuad component0
split4b = C4.mapQuad component1

component0Join : ∀ a b → component0 (joinScalar a b) ≡ a
component0Join (G.gauss a b) (G.gauss c d) = refl

component1Join : ∀ a b → component1 (joinScalar a b) ≡ b
component1Join (G.gauss a b) (G.gauss c d) = refl

scalarRejoin : ∀ a → joinScalar (component0 a) (component1 a) ≡ a
scalarRejoin (C3.cyc a b , C3.cyc c d) = refl

split4aJoin : ∀ a b → split4a (join4 a b) ≡ a
split4aJoin (C4.quad a b c d) (C4.quad e f g h) =
  C4.quad-ext (component0Join a e) (component0Join b f)
              (component0Join c g) (component0Join d h)

split4bJoin : ∀ a b → split4b (join4 a b) ≡ b
split4bJoin (C4.quad a b c d) (C4.quad e f g h) =
  C4.quad-ext (component1Join a e) (component1Join b f)
              (component1Join c g) (component1Join d h)

join4Split : ∀ a → join4 (split4a a) (split4b a) ≡ a
join4Split (C4.quad a b c d) =
  C4.quad-ext (scalarRejoin a) (scalarRejoin b) (scalarRejoin c) (scalarRejoin d)

forward4 inverse4 : C4.Quad Scalar → C4.Quad Scalar
forward4 a = join4 (C4.forward1 (split4a a)) (C4.forward1 (split4b a))
inverse4 a = join4 (C4.inverse1 (split4a a)) (C4.inverse1 (split4b a))

round4 : ∀ a → inverse4 (forward4 a) ≡ a
round4 a
  rewrite split4aJoin (C4.forward1 (split4a a)) (C4.forward1 (split4b a))
        | split4bJoin (C4.forward1 (split4a a)) (C4.forward1 (split4b a))
        | C4.oneDimensionalFourierInversion (split4a a)
        | C4.oneDimensionalFourierInversion (split4b a) = join4Split a

back4 : ∀ a → forward4 (inverse4 a) ≡ a
back4 a
  rewrite split4aJoin (C4.inverse1 (split4a a)) (C4.inverse1 (split4b a))
        | split4bJoin (C4.inverse1 (split4a a)) (C4.inverse1 (split4b a))
        | C4.oneDimensionalFourierForwardInverse (split4a a)
        | C4.oneDimensionalFourierForwardInverse (split4b a) = join4Split a

Grid : Set
Grid = C3.Triple (C4.Quad Scalar)

Other : Set
Other = C4.Quad (C3.Triple Scalar)

transpose : Grid → Other
transpose (C3.triple (C4.quad a b c d) (C4.quad e f g h) (C4.quad i j k l)) =
  C4.quad (C3.triple a e i) (C3.triple b f j) (C3.triple c g k) (C3.triple d h l)

untranspose : Other → Grid
untranspose (C4.quad (C3.triple a e i) (C3.triple b f j)
                     (C3.triple c g k) (C3.triple d h l)) =
  C3.triple (C4.quad a b c d) (C4.quad e f g h) (C4.quad i j k l)

untransposeTranspose : ∀ a → untranspose (transpose a) ≡ a
untransposeTranspose (C3.triple (C4.quad a b c d) (C4.quad e f g h) (C4.quad i j k l)) = refl

transposeUntranspose : ∀ a → transpose (untranspose a) ≡ a
transposeUntranspose (C4.quad (C3.triple a e i) (C3.triple b f j)
                              (C3.triple c g k) (C3.triple d h l)) = refl

forward inverse : Grid → Grid
forward a = untranspose (C4.mapQuad forward3 (transpose (C3.mapTriple forward4 a)))
inverse a = C3.mapTriple inverse4 (untranspose (C4.mapQuad inverse3 (transpose a)))

roundTrip : ∀ a → inverse (forward a) ≡ a
roundTrip a
  rewrite transposeUntranspose (C4.mapQuad forward3 (transpose (C3.mapTriple forward4 a)))
        | C4.mapQuadRoundTrip forward3 inverse3 round3 (transpose (C3.mapTriple forward4 a))
        | untransposeTranspose (C3.mapTriple forward4 a)
        | C3.mapTripleRoundTrip forward4 inverse4 round4 a = refl

forwardInverse : ∀ a → forward (inverse a) ≡ a
forwardInverse a
  rewrite C3.mapTripleRoundTrip inverse4 forward4 back4
    (untranspose (C4.mapQuad inverse3 (transpose a)))
        | transposeUntranspose (C4.mapQuad inverse3 (transpose a))
        | C4.mapQuadRoundTrip inverse3 forward3 back3 (transpose a)
        | untransposeTranspose a = refl

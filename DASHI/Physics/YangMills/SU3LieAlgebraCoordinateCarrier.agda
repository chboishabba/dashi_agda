module DASHI.Physics.YangMills.SU3LieAlgebraCoordinateCarrier where

------------------------------------------------------------------------
-- Concrete SU(3) Lie-algebra coordinate chart.
--
-- Existing DASHI ownership is deliberately reused as the surrounding
-- interface: `SUNMatrixLieAlgebra` defines the abstract traceless
-- anti-Hermitian matrix carrier, while `SUNMatrixCarrier` keeps the
-- finite-matrix operations parameterised.  This module is the first
-- concrete 3-by-3 coordinate reconstruction.  It does not assert that
-- these matrices have already been connected to a certified group theory,
-- topology, or Haar measure.
--
-- The eight-coordinate chart is the standard real dimension count for
-- su(3).  The chart and its injectivity theorem are DASHI mathematics;
-- they are not attributed to the existing abstract carrier as if that
-- carrier already supplied the construction.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)

open import DASHI.Analysis.ConcreteComplex
open import DASHI.Analysis.ConstructiveRealSpine

------------------------------------------------------------------------
-- A concrete 3-by-3 complex matrix.  The named entries make the carrier
-- finite and give coordinate projection proofs without assuming function
-- extensionality or a pre-existing matrix library.
------------------------------------------------------------------------

record Matrix3 (R : ConstructedOrderedCompleteReal) : Set where
  constructor matrix3
  field
    m00 m01 m02 : ComplexPair R
    m10 m11 m12 : ComplexPair R
    m20 m21 m22 : ComplexPair R

open Matrix3 public

record SU3LieCoordinates
    (R : ConstructedOrderedCompleteReal) : Set where
  constructor coordinates
  field
    x0 x1 x2 x3 x4 x5 x6 x7 : Real R

open SU3LieCoordinates public

------------------------------------------------------------------------
-- The literal eight-real-coordinate anti-Hermitian traceless chart:
--
--   [ ia       z       w  ]
--   [-z*      ib       v  ]
--   [-w*     -v*   -i(a+b)]
--
-- with z=x2+i*x3, w=x4+i*x5 and v=x6+i*x7.
-- The construction uses only the existing concrete complex pair and real
-- operations; no abstract matrix or Lie-algebra operation is postulated.
------------------------------------------------------------------------

imaginaryScale :
  ∀ {R : ConstructedOrderedCompleteReal} →
  Real R → ComplexPair R
imaginaryScale {R} a = complex (zero R) a

realScale :
  ∀ {R : ConstructedOrderedCompleteReal} →
  Real R → ComplexPair R
realScale {R} a = complex a (zero R)

negateComplex :
  ∀ {R : ConstructedOrderedCompleteReal} →
  ComplexPair R → ComplexPair R
negateComplex {R} (complex a b) = complex (neg R a) (neg R b)

coordinateMatrix :
  ∀ {R : ConstructedOrderedCompleteReal} →
  SU3LieCoordinates R → Matrix3 R
coordinateMatrix {R} (coordinates a b c d e f g h) =
  matrix3
    (imaginaryScale a)
    (complex c d)
    (complex e f)
    (negateComplex (conjugateC (complex c d)))
    (imaginaryScale b)
    (complex g h)
    (negateComplex (conjugateC (complex e f)))
    (negateComplex (conjugateC (complex g h)))
    (imaginaryScale (neg R (_+_ R a b)))

------------------------------------------------------------------------
-- The squared Frobenius/Hilbert--Schmidt norm is defined on the concrete
-- matrix carrier.  It is a definition only at this layer: no positivity or
-- coordinate formula is claimed until the real-algebra laws and the matrix
-- inner-product transport are supplied.
------------------------------------------------------------------------

sum9 :
  (R : ConstructedOrderedCompleteReal) →
  Real R → Real R → Real R → Real R → Real R → Real R → Real R → Real R → Real R → Real R
sum9 R a b c d e f g h i =
  _+_ R (_+_ R (_+_ R (_+_ R (_+_ R (_+_ R (_+_ R (_+_ R a b) c) d) e) f) g) h) i

frobeniusSquared :
  (R : ConstructedOrderedCompleteReal) → Matrix3 R → Real R
frobeniusSquared R (matrix3 a b c d e f g h i) =
  sum9 R (normSqC a) (normSqC b) (normSqC c) (normSqC d)
    (normSqC e) (normSqC f) (normSqC g) (normSqC h) (normSqC i)

------------------------------------------------------------------------
-- The chart is injective.  We use the diagonal imaginary parts and the
-- three upper-triangular entries; all eight coordinates are recoverable by
-- definitional projections from the matrix equality.
------------------------------------------------------------------------

extractCoordinates :
  ∀ {R : ConstructedOrderedCompleteReal} →
  Matrix3 R → SU3LieCoordinates R
extractCoordinates (matrix3 a b c d e f g h i) =
  coordinates (im a) (im e) (re b) (im b) (re c) (im c) (re f) (im f)

extractCoordinatesChart :
  (R : ConstructedOrderedCompleteReal)
    (u : SU3LieCoordinates R) →
  extractCoordinates (coordinateMatrix u) ≡ u
extractCoordinatesChart R (coordinates a b c d e f g h) = refl

coordinateMatrixInjective :
  (R : ConstructedOrderedCompleteReal)
    (u v : SU3LieCoordinates R) →
  coordinateMatrix u ≡ coordinateMatrix v → u ≡ v
coordinateMatrixInjective R u v eq =
  trans (sym (extractCoordinatesChart R u))
    (trans (cong extractCoordinates eq) (extractCoordinatesChart R v))

coordinateMatrixInjectionWitness :
  ∀ {R : ConstructedOrderedCompleteReal} →
  (u v : SU3LieCoordinates R) →
  coordinateMatrix u ≡ coordinateMatrix v → u ≡ v
coordinateMatrixInjectionWitness {R} u v eq =
  coordinateMatrixInjective R u v eq


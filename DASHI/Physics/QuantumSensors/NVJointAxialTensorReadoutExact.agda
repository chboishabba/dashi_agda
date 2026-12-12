module DASHI.Physics.QuantumSensors.NVJointAxialTensorReadoutExact where

-- Laboratory calibration of the original axial spin-one source.
-- A shared perturbation of the two labelled transition frequencies
-- represents a calibrated axial shift only. Transverse mixing, line
-- assignment, pulse response and photon shot noise are NOT assumed away
-- in a physical device. No remote human sensing or range claim.
-- Standard Zeeman/common-mode separation and covariance propagation.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer using (+_)
import Data.Rational as Rat
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Data.Product using (_×_; _,_)
import DASHI.Physics.QuantumSensors.NVSpinOneAxialExact as NV
import DASHI.Physics.QuantumSensors.NVFiniteResonanceReadoutExact as R
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
import DASHI.Mathematics.Symmetry.DiamondNVFourAxisPermutationExact as Ax
import DASHI.Physics.YangMills.BalabanConstructiveRationalMatrixInverseExact as Mat
import DASHI.Physics.QuantumSensors.DiamondMCGFiniteCovarianceCarrierWeldExact as MCG

half quarter : ℚ
half = (+ 1) Rat./ 2
quarter = (+ 1) Rat./ 4

record Pair : Set where
  constructor pair
  field
    plus minus : ℚ
open Pair

readPair : R.FiniteResonance → Pair
readPair r = pair (R.transitionPlus r) (R.transitionMinus r)

shift : ℚ → NV.AxialNV → NV.AxialNV
shift q (NV.axial-nv d g b) = NV.axial-nv (d + q) g b

joint : NV.AxialNV → ℚ → ℚ → Pair
joint p shiftEnergy reference =
  readPair (R.finite-resonance (shift shiftEnergy p) reference)

odd even : Pair → ℚ
odd (pair p m) = half * (p - m)
even (pair p m) = half * (p + m)

decode : ℚ → ℚ → Pair
decode a s = pair (s + a) (s - a)

roundPlus : (p : Pair) → plus (decode (odd p) (even p)) ≡ plus p
roundPlus (pair p m) = solve (p ∷ m ∷ [])

roundMinus : (p : Pair) → minus (decode (odd p) (even p)) ≡ minus p
roundMinus (pair p m) = solve (p ∷ m ∷ [])

oddDecode : (a s : ℚ) → odd (decode a s) ≡ a
oddDecode a s = solve (a ∷ s ∷ [])

evenDecode : (a s : ℚ) → even (decode a s) ≡ s
evenDecode a s = solve (a ∷ s ∷ [])

magneticReadout : (p : NV.AxialNV) (q ref : ℚ) →
  odd (joint p q ref) ≡ NV.gyromagneticRatio p * NV.axialMagneticField p
magneticReadout (NV.axial-nv d g b) q ref = solve (d ∷ g ∷ b ∷ q ∷ [])

sharedReadout : (p : NV.AxialNV) (q ref : ℚ) →
  even (joint p q ref) ≡ NV.zeroFieldSplitting p + q
sharedReadout (NV.axial-nv d g b) q ref = solve (d ∷ g ∷ b ∷ q ∷ [])

tensorPair : NV.AxialNV → H.Tensor5 → Ax.Axis → ℚ → ℚ → Pair
tensorPair p Q axis coupling ref = joint p (coupling * H.observe Q axis) ref

tensorOdd : (p : NV.AxialNV) (Q : H.Tensor5) (axis : Ax.Axis) (c ref : ℚ) →
  odd (tensorPair p Q axis c ref) ≡ NV.gyromagneticRatio p * NV.axialMagneticField p
tensorOdd p Q axis c ref = magneticReadout p (c * H.observe Q axis) ref

tensorEven : (p : NV.AxialNV) (Q : H.Tensor5) (axis : Ax.Axis) (c ref : ℚ) →
  even (tensorPair p Q axis c ref) ≡ NV.zeroFieldSplitting p + c * H.observe Q axis
tensorEven p Q axis c ref = sharedReadout p (c * H.observe Q axis) ref

-- Original finite rational matrix carrier: all pair covariance entries
-- are transformed, not just an assumed independent variance.
data Branch : Set where
  plusBranch minusBranch : Branch

data Channel : Set where
  oddChannel evenChannel : Channel

transform : Channel → Branch → ℚ
transform oddChannel plusBranch = half
transform oddChannel minusBranch = 0ℚ - half
transform evenChannel plusBranch = half
transform evenChannel minusBranch = half

covariance : ℚ → ℚ → ℚ → Mat.RationalMatrix Branch
covariance a b c plusBranch plusBranch = a
covariance a b c minusBranch minusBranch = b
covariance a b c plusBranch minusBranch = c
covariance a b c minusBranch plusBranch = c

push : Mat.RationalMatrix Branch → Mat.RationalMatrix Channel
push C i j =
  transform i plusBranch *
    (C plusBranch plusBranch * transform j plusBranch +
     C plusBranch minusBranch * transform j minusBranch) +
  transform i minusBranch *
    (C minusBranch plusBranch * transform j plusBranch +
     C minusBranch minusBranch * transform j minusBranch)

oddVariance : (a b c : ℚ) →
  push (covariance a b c) oddChannel oddChannel ≡ quarter * (a + b - H.two * c)
oddVariance a b c = solve (a ∷ b ∷ c ∷ [])

evenVariance : (a b c : ℚ) →
  push (covariance a b c) evenChannel evenChannel ≡ quarter * (a + b + H.two * c)
evenVariance a b c = solve (a ∷ b ∷ c ∷ [])

crossCovariance : (a b c : ℚ) →
  push (covariance a b c) oddChannel evenChannel ≡ quarter * (a - b)
crossCovariance a b c = solve (a ∷ b ∷ c ∷ [])

-- A fully shared perturbation cancels in the odd channel, but a
-- branch-antisymmetric perturbation is not removed by this operation.
commonModeControl : (a : ℚ) →
  push (covariance a a a) oddChannel oddChannel ≡ 0ℚ
commonModeControl a = solve (a ∷ [])

antisymmetricControl : (a : ℚ) →
  push (covariance a a (0ℚ - a)) oddChannel oddChannel ≡ a
antisymmetricControl a = solve (a ∷ [])

-- The old MCG inverse-covariance producer remains the source of the
-- calibrated current response; no new propagation law is introduced.
originalResponse : ∀ {Index} → MCG.FiniteDiamondCovarianceModel Index → Mat.RationalVector Index
originalResponse = MCG.cardiacArrayResponse

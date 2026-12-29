module DASHI.Crypto.WorldIrisHyperformalMaskedComparisonExact where

-- External prior art: Daugman, How Iris Recognition Works (2004).
-- Bloemen, Gillespie, Kales, Sippl, Walch, Large-Scale MPC,
-- arXiv:2405.04463v2, sections 3, 4.1.1, 5 and appendix B.
-- Masked trits and the inner-product threshold are THEIR published method.
-- DASHI contribution: transport into existing SSP/27/729/19683 carriers,
-- exact additive observer, orientation non-descent and refinement boundary.
-- JMD 3C centralizer/North Star and DASHI residual-54 are separate prior
-- owners; no Monster, elliptic or cryptographic-security identity asserted.

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Empty using (⊥)
open import Data.Integer using (ℤ; +_; _+_; _*_; _<_)
open import Data.Integer.Properties using (+-assoc; +-comm)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import DASHI.Foundations.SSPTritCarrier using
  (SSPTrit; sspNegOne; sspZero; sspPosOne)
import DASHI.ComputerScience.BinaryBalancedTernarySubcarrierExact as B
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as V
import DASHI.Foundations.Base369InteractionAntipodalFibreExact as I

record MaskedBit : Set where
  constructor masked
  field valid bit : Bool

-- World polarity false -> +1, true -> -1; existing DASHI binary
-- polarity is reversed. Reuse its Boolean complement and embedding.
encode : MaskedBit → SSPTrit
encode (masked false b) = sspZero
encode (masked true b) = B.embedBit (B.boolComplement b)

canonical : SSPTrit → MaskedBit
canonical sspNegOne = masked true true
canonical sspZero = masked false false
canonical sspPosOne = masked true false

encodeCanonical : (t : SSPTrit) → encode (canonical t) ≡ t
encodeCanonical sspNegOne = refl
encodeCanonical sspZero = refl
encodeCanonical sspPosOne = refl

-- Masked-away bit information is deliberately not recoverable.
maskedCollision : encode (masked false false) ≡ encode (masked false true)
maskedCollision = refl

rawBitsDistinct : masked false false ≡ masked false true → ⊥
rawBitsDistinct ()

record Score : Set where
  constructor score
  field
    overlap mismatch dot : ℤ
open Score public

zeroScore : Score
zeroScore = score (+ 0) (+ 0) (+ 0)

_⊕_ : Score → Score → Score
score m d s ⊕ score n e t = score (m + n) (d + e) (s + t)

support : SSPTrit → SSPTrit → ℤ
support sspZero y = + 0
support sspNegOne sspZero = + 0
support sspPosOne sspZero = + 0
support sspNegOne sspNegOne = + 1
support sspNegOne sspPosOne = + 1
support sspPosOne sspNegOne = + 1
support sspPosOne sspPosOne = + 1

disagree : SSPTrit → SSPTrit → ℤ
disagree sspNegOne sspPosOne = + 1
disagree sspPosOne sspNegOne = + 1
disagree sspNegOne sspNegOne = + 0
disagree sspNegOne sspZero = + 0
disagree sspZero y = + 0
disagree sspPosOne sspZero = + 0
disagree sspPosOne sspPosOne = + 0

local : SSPTrit → SSPTrit → Score
local x y = score (support x y) (disagree x y)
                  (I.sspInteger x * I.sspInteger y)

-- Independent masked XOR and AND specification.
rawOverlap : MaskedBit → MaskedBit → ℤ
rawOverlap (masked false b) y = + 0
rawOverlap (masked true b) (masked false c) = + 0
rawOverlap (masked true b) (masked true c) = + 1

rawMismatch : MaskedBit → MaskedBit → ℤ
rawMismatch (masked false b) y = + 0
rawMismatch (masked true b) (masked false c) = + 0
rawMismatch (masked true false) (masked true false) = + 0
rawMismatch (masked true false) (masked true true) = + 1
rawMismatch (masked true true) (masked true false) = + 1
rawMismatch (masked true true) (masked true true) = + 0

raw : MaskedBit → MaskedBit → Score
raw x y = score (rawOverlap x y) (rawMismatch x y)
                (I.sspInteger (encode x) * I.sspInteger (encode y))

localTransport : (x y : MaskedBit) → local (encode x) (encode y) ≡ raw x y
localTransport (masked false b) (masked false c) = refl
localTransport (masked false b) (masked true false) = refl
localTransport (masked false b) (masked true true) = refl
localTransport (masked true false) (masked false c) = refl
localTransport (masked true true) (masked false c) = refl
localTransport (masked true false) (masked true false) = refl
localTransport (masked true false) (masked true true) = refl
localTransport (masked true true) (masked true false) = refl
localTransport (masked true true) (masked true true) = refl

-- Integer equality S + 2D = M; no division and no modular wraparound.
Sound : Score → Set
Sound t = dot t + (mismatch t + mismatch t) ≡ overlap t

localSound : (x y : SSPTrit) → Sound (local x y)
localSound sspNegOne sspNegOne = refl
localSound sspNegOne sspZero = refl
localSound sspNegOne sspPosOne = refl
localSound sspZero sspNegOne = refl
localSound sspZero sspZero = refl
localSound sspZero sspPosOne = refl
localSound sspPosOne sspNegOne = refl
localSound sspPosOne sspZero = refl
localSound sspPosOne sspPosOne = refl

shuffle : (a b c d : ℤ) → (a + b) + (c + d) ≡ (a + c) + (b + d)
shuffle a b c d =
  trans (+-assoc a b (c + d))
    (trans (cong (a +_)
      (trans (sym (+-assoc b c d))
        (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d))))
      (sym (+-assoc a c (b + d))))

combineSound : (u v : Score) → Sound u → Sound v → Sound (u ⊕ v)
combineSound (score m d s) (score n e t) p q =
  trans (cong ((s + t) +_) (shuffle d e d e))
    (trans (shuffle s t (d + d) (e + e)) (cong₂ _+_ p q))

-- Paired streams require aligned equal-length coordinates by construction.
scoreStream : List (SSPTrit × SSPTrit) → Score
scoreStream [] = zeroScore
scoreStream ((x , y) ∷ rest) = local x y ⊕ scoreStream rest

streamSound : (xs : List (SSPTrit × SSPTrit)) → Sound (scoreStream xs)
streamSound [] = refl
streamSound ((x , y) ∷ rest) =
  combineSound (local x y) (scoreStream rest) (localSound x y) (streamSound rest)

encodePairs : List (MaskedBit × MaskedBit) → List (SSPTrit × SSPTrit)
encodePairs [] = []
encodePairs ((x , y) ∷ rest) = (encode x , encode y) ∷ encodePairs rest

rawStream : List (MaskedBit × MaskedBit) → Score
rawStream [] = zeroScore
rawStream ((x , y) ∷ rest) = raw x y ⊕ rawStream rest

streamTransport : (xs : List (MaskedBit × MaskedBit)) →
  scoreStream (encodePairs xs) ≡ rawStream xs
streamTransport [] = refl
streamTransport ((x , y) ∷ rest) =
  cong₂ _⊕_ (localTransport x y) (streamTransport rest)

voxelScore : V.Ternary27Point → V.Ternary27Point → Score
voxelScore (V.ternary27Point a b c) (V.ternary27Point x y z) =
  local a x ⊕ (local b y ⊕ local c z)

voxelSound : (x y : V.Ternary27Point) → Sound (voxelScore x y)
voxelSound (V.ternary27Point a b c) (V.ternary27Point x y z) =
  combineSound (local a x) (local b y ⊕ local c z)
    (localSound a x)
    (combineSound (local b y) (local c z) (localSound b y) (localSound c z))

fibreScore : V.AppraisalFibrePoint → V.AppraisalFibrePoint → Score
fibreScore (V.appraisalFibrePoint a b) (V.appraisalFibrePoint x y) =
  voxelScore a x ⊕ voxelScore b y

fibreSound : (x y : V.AppraisalFibrePoint) → Sound (fibreScore x y)
fibreSound (V.appraisalFibrePoint a b) (V.appraisalFibrePoint x y) =
  combineSound (voxelScore a x) (voxelScore b y) (voxelSound a x) (voxelSound b y)

fabricScore : V.TernaryHyperformalPoint → V.TernaryHyperformalPoint → Score
fabricScore x y =
  voxelScore (V.projectInteractionVoxel x) (V.projectInteractionVoxel y) ⊕
  fibreScore (V.projectAppraisalFibre x) (V.projectAppraisalFibre y)

fabricSound : (x y : V.TernaryHyperformalPoint) → Sound (fabricScore x y)
fabricSound x y =
  combineSound
    (voxelScore (V.projectInteractionVoxel x) (V.projectInteractionVoxel y))
    (fibreScore (V.projectAppraisalFibre x) (V.projectAppraisalFibre y))
    (voxelSound (V.projectInteractionVoxel x) (V.projectInteractionVoxel y))
    (fibreSound (V.projectAppraisalFibre x) (V.projectAppraisalFibre y))

-- Strict source convention. Positive overlap and positive denominator
-- are mandatory, not implied by a zero dot product.
StrictMatch : ℤ → ℤ → Score → Set
StrictMatch a b s =
  ((+ 0) < b) × (((+ 0) < overlap s) × ((b * mismatch s) < (a * overlap s)))

-- Actual existing orientation-quotient counterexample, now consumed by
-- the biometric score on the same nine-coordinate chart.
query : V.TernaryHyperformalPoint
query = V.roundToFabric I.allPositiveRound

alternative : V.TernaryHyperformalPoint
alternative = V.roundToFabric I.baseFlipped

sameOrientationQuotient :
  I.forgetBlockOrientation (V.fabricToRound query) ≡
  I.forgetBlockOrientation (V.fabricToRound alternative)
sameOrientationQuotient = refl

querySelfScore : fabricScore query query ≡ score (+ 9) (+ 0) (+ 9)
querySelfScore = refl

queryAlternativeScore : fabricScore query alternative ≡ score (+ 9) (+ 3) (+ 3)
queryAlternativeScore = refl

quotientDoesNotDetermineScore :
  fabricScore query query ≡ fabricScore query alternative → ⊥
quotientDoesNotDetermineScore ()

-- These constructors are source-written. Kernel acceptance, threshold
-- cross-multiplication, permutation transport and MPC security are separate.

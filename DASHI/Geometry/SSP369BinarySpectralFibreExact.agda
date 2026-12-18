module DASHI.Geometry.SSP369BinarySpectralFibreExact where

-- Original strict binary antipodal carrier, transported to the two
-- degenerate eigenmodes of the original nonperiodic path pair.
-- This is a spectral chart, NOT physical endpoint sampling.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Data.Vec using (Vec; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Properties as RP
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import DASHI.ComputerScience.BinaryBalancedTernarySubcarrierExact as B
import DASHI.Reasoning.Trialectic369RubikRefinementExact as R
import DASHI.Foundations.RecursiveRadixHypervoxel as H
open import DASHI.Geometry.SSP369CylinderPathOperatorExact

open H using (Axis3; axis-low; axis-mid; axis-high; address-root; address-refine; block-cons; block-root)

bitAxis : Bool → Axis3
bitAxis b = R.tritToAxis3 (B.embedBit b)

pairFromAxis : Axis3 → Maybe (Site 2)
pairFromAxis axis-low = just (append (append address-root axis-low) axis-mid)
pairFromAxis axis-mid = nothing
pairFromAxis axis-high = just (append (append address-root axis-mid) axis-low)

pairMode : Bool → Site 2
pairMode false = append (append address-root axis-low) axis-mid
pairMode true = append (append address-root axis-mid) axis-low

chartExact : ∀ b → pairFromAxis (bitAxis b) ≡ just (pairMode b)
chartExact false = refl
chartExact true = refl

decodePair : Site 2 → Maybe Bool
decodePair (address-refine (address-refine address-root (block-cons axis-low block-root))
  (block-cons axis-mid block-root)) = just false
decodePair (address-refine (address-refine address-root (block-cons axis-mid block-root))
  (block-cons axis-low block-root)) = just true
decodePair _ = nothing

pairRoundTrip : ∀ b → decodePair (pairMode b) ≡ just b
pairRoundTrip false = refl
pairRoundTrip true = refl

pairShell : ∀ b → shellValue (pairMode b) ≡ 1ℚ
pairShell false = refl
pairShell true = refl

pairWeight : ∀ b → modeWeight (pairMode b) ≡ six
pairWeight false = refl
pairWeight true = refl

pairSwap : Site 2 → Site 2
pairSwap (address-refine (address-refine address-root (block-cons a block-root))
  (block-cons b block-root)) = append (append address-root b) a

complementExact : ∀ b → pairSwap (pairMode b) ≡ pairMode (B.boolComplement b)
complementExact false = refl
complementExact true = refl

pairEigen : ∀ b p → lap (mode (pairMode b)) p ≡ 1ℚ * mode (pairMode b) p
pairEigen b p = trans (modeEigen (pairMode b) p)
  (cong (_* mode (pairMode b) p) (pairShell b))

double : Nat → Nat
double zero = zero
double (suc n) = suc (suc (double n))

appendBit : ∀ {n} → Site n → Bool → Site (suc (suc n))
appendBit p false = append (append p axis-low) axis-mid
appendBit p true = append (append p axis-mid) axis-low

appendBitShell : ∀ {n} (p : Site n) b →
  shellValue (appendBit p b) ≡ shellValue p + 1ℚ
appendBitShell p false = cong (_+ 1ℚ) (RP.+-identityʳ (shellValue p))
appendBitShell p true = RP.+-identityʳ (shellValue p + 1ℚ)

encodeBits : ∀ {n} → Vec Bool n → Site (double n)
encodeBits [] = address-root
encodeBits (b ∷ bs) = appendBit (encodeBits bs) b

shellCount : Nat → ℚ
shellCount zero = 0ℚ
shellCount (suc n) = shellCount n + 1ℚ

encodedShell : ∀ {n} (bs : Vec Bool n) → shellValue (encodeBits bs) ≡ shellCount n
encodedShell [] = refl
encodedShell (b ∷ bs) = trans (appendBitShell (encodeBits bs) b)
  (cong (_+ 1ℚ) (encodedShell bs))

decodeBits : (n : Nat) → Site (double n) → Maybe (Vec Bool n)
decodeBits zero address-root = just []
decodeBits (suc n) (address-refine (address-refine p (block-cons a block-root))
  (block-cons b block-root)) with decodePair (append (append address-root a) b) | decodeBits n p
... | just x | just xs = just (x ∷ xs)
... | _ | _ = nothing

encodedRoundTrip : ∀ {n} (bs : Vec Bool n) → decodeBits n (encodeBits bs) ≡ just bs
encodedRoundTrip [] = refl
encodedRoundTrip (false ∷ bs) rewrite encodedRoundTrip bs = refl
encodedRoundTrip (true ∷ bs) rewrite encodedRoundTrip bs = refl

-- Physical readout uses the actual signed path row, not the bit
-- decoder. The scaled inverse pair weight is 6; after the original
-- inverse scale 6^2 this yields physical amplitude (a r(y)+b r(x))/6.
pairReadout : Bool → Axis3 → Axis3 → ℚ
pairReadout b x y = mode (pairMode b) (append (append address-root x) y) *
  modeWeight (pairMode b)

pairReadoutFalse : ∀ x y → pairReadout false x y ≡ six * row axis-mid y
pairReadoutFalse axis-low axis-low = refl
pairReadoutFalse axis-low axis-mid = refl
pairReadoutFalse axis-low axis-high = refl
pairReadoutFalse axis-mid axis-low = refl
pairReadoutFalse axis-mid axis-mid = refl
pairReadoutFalse axis-mid axis-high = refl
pairReadoutFalse axis-high axis-low = refl
pairReadoutFalse axis-high axis-mid = refl
pairReadoutFalse axis-high axis-high = refl

pairReadoutTrue : ∀ x y → pairReadout true x y ≡ six * row axis-mid x
pairReadoutTrue axis-low axis-low = refl
pairReadoutTrue axis-low axis-mid = refl
pairReadoutTrue axis-low axis-high = refl
pairReadoutTrue axis-mid axis-low = refl
pairReadoutTrue axis-mid axis-mid = refl
pairReadoutTrue axis-mid axis-high = refl
pairReadoutTrue axis-high axis-low = refl
pairReadoutTrue axis-high axis-mid = refl
pairReadoutTrue axis-high axis-high = refl


-- Cut80: all same-length Boolean orientation transformations preserve
-- the original spectral eigenvalue. This is not a claim of physical
-- implementability of an arbitrary Boolean transformation.
encodedOrientationShell : ∀ {n} (g : Vec Bool n → Vec Bool n) bs →
  shellValue (encodeBits (g bs)) ≡ shellValue (encodeBits bs)
encodedOrientationShell g bs =
  trans (encodedShell (g bs)) (sym (encodedShell bs))

-- Logical controlled complement on the existing binary fibre.
-- First bit is control, second is target, remaining orientation retained.
logicalCNOT : ∀ {n} → Vec Bool (suc (suc n)) → Vec Bool (suc (suc n))
logicalCNOT (false ∷ b ∷ bs) = false ∷ b ∷ bs
logicalCNOT (true ∷ b ∷ bs) = true ∷ B.boolComplement b ∷ bs

logicalCNOTInvolutive : ∀ {n} (bs : Vec Bool (suc (suc n))) →
  logicalCNOT (logicalCNOT bs) ≡ bs
logicalCNOTInvolutive (false ∷ b ∷ bs) = refl
logicalCNOTInvolutive (true ∷ false ∷ bs) = refl
logicalCNOTInvolutive (true ∷ true ∷ bs) = refl

encodedCNOTShell : ∀ {n} (bs : Vec Bool (suc (suc n))) →
  shellValue (encodeBits (logicalCNOT bs)) ≡ shellValue (encodeBits bs)
encodedCNOTShell = encodedOrientationShell logicalCNOT

encodedCNOTRoundTrip : ∀ {n} (bs : Vec Bool (suc (suc n))) →
  decodeBits (suc (suc n)) (encodeBits (logicalCNOT (logicalCNOT bs))) ≡ just bs
encodedCNOTRoundTrip bs rewrite logicalCNOTInvolutive bs = encodedRoundTrip bs


-- Cut82: actual nonlinear Boolean orientation within the same shell.
-- This is logical orientation transport, not a hardware gate compiler.
logicalToffoli : ∀ {n} → Vec Bool (suc (suc (suc n))) → Vec Bool (suc (suc (suc n)))
logicalToffoli (false ∷ b ∷ c ∷ bs) = false ∷ b ∷ c ∷ bs
logicalToffoli (true ∷ false ∷ c ∷ bs) = true ∷ false ∷ c ∷ bs
logicalToffoli (true ∷ true ∷ c ∷ bs) = true ∷ true ∷ B.boolComplement c ∷ bs

logicalToffoliInvolutive : ∀ {n} (bs : Vec Bool (suc (suc (suc n)))) →
  logicalToffoli (logicalToffoli bs) ≡ bs
logicalToffoliInvolutive (false ∷ b ∷ c ∷ bs) = refl
logicalToffoliInvolutive (true ∷ false ∷ c ∷ bs) = refl
logicalToffoliInvolutive (true ∷ true ∷ false ∷ bs) = refl
logicalToffoliInvolutive (true ∷ true ∷ true ∷ bs) = refl

encodedToffoliShell : ∀ {n} (bs : Vec Bool (suc (suc (suc n)))) →
  shellValue (encodeBits (logicalToffoli bs)) ≡ shellValue (encodeBits bs)
encodedToffoliShell = encodedOrientationShell logicalToffoli

encodedToffoliRoundTrip : ∀ {n} (bs : Vec Bool (suc (suc (suc n)))) →
  decodeBits (suc (suc (suc n))) (encodeBits (logicalToffoli (logicalToffoli bs))) ≡ just bs
encodedToffoliRoundTrip bs rewrite logicalToffoliInvolutive bs = encodedRoundTrip bs

-- True means the original real amplitude has sign -1. The CCZ label
-- does not move the encoded mode or alter its shell.
logicalCCZSign : ∀ {n} → Vec Bool (suc (suc (suc n))) → Bool
logicalCCZSign (true ∷ true ∷ true ∷ bs) = true
logicalCCZSign _ = false

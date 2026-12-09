module DASHI.Combinatorics.Sona369AccessCircuitInverseExact where

open import DASHI.Core.Prelude
import DASHI.Foundations.SSPTritCarrier as SSP
import DASHI.Combinatorics.Sona369RabbitNarrativeExact as R
import DASHI.Core.CoarseFineRelativeFibreExact as CF

-- DASHI finite inverse on the existing Gerdes/Sona-inspired schematic.
-- Cultural ownership and source limitations are inherited from R.
-- A circuit count is not a route, an authorization, or a historical diagnosis.
open R using (Sites; sites; Access; accessVector)

splitBit : R.T → Bool
splitBit SSP.sspNegOne = true
splitBit _ = false

splitMask : Sites → Access
splitMask (sites b c d e) =
  accessVector (splitBit b) (splitBit c) (splitBit d) (splitBit e)

decodeSite : Bool → Bool → R.T
decodeSite true _ = SSP.sspPosOne
decodeSite false true = SSP.sspNegOne
decodeSite false false = SSP.sspZero

decodeSiteExact : (t : R.T) → decodeSite (R.opens t) (splitBit t) ≡ t
decodeSiteExact SSP.sspNegOne = refl
decodeSiteExact SSP.sspZero = refl
decodeSiteExact SSP.sspPosOne = refl

reopen : Access → Access → Sites
reopen (accessVector b c d e) (accessVector i j k l) =
  sites (decodeSite b i) (decodeSite c j) (decodeSite d k) (decodeSite e l)

reopenExact : (s : Sites) → reopen (R.access s) (splitMask s) ≡ s
reopenExact (sites b c d e)
  rewrite decodeSiteExact b | decodeSiteExact c | decodeSiteExact d | decodeSiteExact e = refl

exactReopening : CF.CoarseFineReopening Sites
exactReopening = CF.coarseFineReopening Access Access R.access splitMask reopen reopenExact

-- Total constructive section for EVERY access demand with one circuit.
monolinear : Access → Sites
monolinear a = reopen a (accessVector false false false false)

monolinearAccess : (a : Access) → R.access (monolinear a) ≡ a
monolinearAccess (accessVector false false false false) = refl
monolinearAccess (accessVector false false false true) = refl
monolinearAccess (accessVector false false true false) = refl
monolinearAccess (accessVector false false true true) = refl
monolinearAccess (accessVector false true false false) = refl
monolinearAccess (accessVector false true false true) = refl
monolinearAccess (accessVector false true true false) = refl
monolinearAccess (accessVector false true true true) = refl
monolinearAccess (accessVector true false false false) = refl
monolinearAccess (accessVector true false false true) = refl
monolinearAccess (accessVector true false true false) = refl
monolinearAccess (accessVector true false true true) = refl
monolinearAccess (accessVector true true false false) = refl
monolinearAccess (accessVector true true false true) = refl
monolinearAccess (accessVector true true true false) = refl
monolinearAccess (accessVector true true true true) = refl

monolinearCircuit : (a : Access) → R.strandCount (monolinear a) ≡ 1
monolinearCircuit (accessVector false false false false) = refl
monolinearCircuit (accessVector false false false true) = refl
monolinearCircuit (accessVector false false true false) = refl
monolinearCircuit (accessVector false false true true) = refl
monolinearCircuit (accessVector false true false false) = refl
monolinearCircuit (accessVector false true false true) = refl
monolinearCircuit (accessVector false true true false) = refl
monolinearCircuit (accessVector false true true true) = refl
monolinearCircuit (accessVector true false false false) = refl
monolinearCircuit (accessVector true false false true) = refl
monolinearCircuit (accessVector true false true false) = refl
monolinearCircuit (accessVector true false true true) = refl
monolinearCircuit (accessVector true true false false) = refl
monolinearCircuit (accessVector true true false true) = refl
monolinearCircuit (accessVector true true true false) = refl
monolinearCircuit (accessVector true true true true) = refl

-- Any one-circuit solution equals the constructive section, for arbitrary demand.
monolinearUnique : (s : Sites) → R.strandCount s ≡ 1 → monolinear (R.access s) ≡ s
monolinearUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspNegOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspNegOne SSP.sspZero) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspNegOne SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspZero SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspZero SSP.sspZero) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspZero SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspPosOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspPosOne SSP.sspZero) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspPosOne SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspNegOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspNegOne SSP.sspZero) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspNegOne SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspZero SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspZero SSP.sspZero) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspZero SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspPosOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspPosOne SSP.sspZero) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspPosOne SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspNegOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspNegOne SSP.sspZero) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspNegOne SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspZero SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspZero SSP.sspZero) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspZero SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspPosOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspPosOne SSP.sspZero) ()
monolinearUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspPosOne SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspNegOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspNegOne SSP.sspZero) ()
monolinearUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspNegOne SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspZero SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspZero SSP.sspZero) ()
monolinearUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspZero SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspPosOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspPosOne SSP.sspZero) ()
monolinearUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspPosOne SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspZero SSP.sspZero SSP.sspNegOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspZero SSP.sspZero SSP.sspNegOne SSP.sspZero) ()
monolinearUnique (sites SSP.sspZero SSP.sspZero SSP.sspNegOne SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspZero SSP.sspZero SSP.sspZero SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspZero SSP.sspZero SSP.sspZero SSP.sspZero) refl = refl
monolinearUnique (sites SSP.sspZero SSP.sspZero SSP.sspZero SSP.sspPosOne) refl = refl
monolinearUnique (sites SSP.sspZero SSP.sspZero SSP.sspPosOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspZero SSP.sspZero SSP.sspPosOne SSP.sspZero) refl = refl
monolinearUnique (sites SSP.sspZero SSP.sspZero SSP.sspPosOne SSP.sspPosOne) refl = refl
monolinearUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspNegOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspNegOne SSP.sspZero) ()
monolinearUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspNegOne SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspZero SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspZero SSP.sspZero) refl = refl
monolinearUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspZero SSP.sspPosOne) refl = refl
monolinearUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspPosOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspPosOne SSP.sspZero) refl = refl
monolinearUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspPosOne SSP.sspPosOne) refl = refl
monolinearUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspNegOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspNegOne SSP.sspZero) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspNegOne SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspZero SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspZero SSP.sspZero) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspZero SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspPosOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspPosOne SSP.sspZero) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspPosOne SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspNegOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspNegOne SSP.sspZero) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspNegOne SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspZero SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspZero SSP.sspZero) refl = refl
monolinearUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspZero SSP.sspPosOne) refl = refl
monolinearUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspPosOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspPosOne SSP.sspZero) refl = refl
monolinearUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspPosOne SSP.sspPosOne) refl = refl
monolinearUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspNegOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspNegOne SSP.sspZero) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspNegOne SSP.sspPosOne) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspZero SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspZero SSP.sspZero) refl = refl
monolinearUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspZero SSP.sspPosOne) refl = refl
monolinearUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspPosOne SSP.sspNegOne) ()
monolinearUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspPosOne SSP.sspZero) refl = refl
monolinearUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspPosOne SSP.sspPosOne) refl = refl

-- Keeping the total circuit count as well as access is still lossy:
-- split position is independent of the total count.
leftSplit rightSplit : Sites
leftSplit = sites SSP.sspNegOne SSP.sspZero SSP.sspZero SSP.sspZero
rightSplit = sites SSP.sspZero SSP.sspNegOne SSP.sspZero SSP.sspZero

accessAndCount : Sites → Access × Nat
accessAndCount s = R.access s , R.strandCount s

sameAccessAndCount : accessAndCount leftSplit ≡ accessAndCount rightSplit
sameAccessAndCount = refl

splitPositionsDiffer : splitMask leftSplit ≡ splitMask rightSplit → ⊥
splitPositionsDiffer ()

-- Exact reopening uses positional split information, not circuit count.

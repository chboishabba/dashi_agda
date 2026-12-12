module DASHI.Physics.BiFractal369AtomicProjectionExact where

open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
import DASHI.Physics.Chemistry.AtomicPeriodicTable369GenerativeExact as Atomic
import DASHI.Physics.Foundations.AtomicFermionShellExact as Shell
import DASHI.Foundations.CubicSO3OrbitalBranchingExact as Branch
import DASHI.Physics.BiFractal369BarycentricC3Exact as Geometry

-- Source-selected orbital *labels* in the magnetic basis, not a
-- claim that isolated atomic eigenfunctions are material Wannier functions.
data FullOrbital : Set where
  s mPlus mMinus mZero : FullOrbital

data RetainedOrbital : Set where
  sMode plusMode minusMode : RetainedOrbital

data Sector : Set where
  retained : RetainedOrbital → Sector
  omittedPz : Sector

split : FullOrbital → Sector
split s = retained sMode
split mPlus = retained plusMode
split mMinus = retained minusMode
split mZero = omittedPz

join : Sector → FullOrbital
join (retained sMode) = s
join (retained plusMode) = mPlus
join (retained minusMode) = mMinus
join omittedPz = mZero

join-split : (x : FullOrbital) → join (split x) ≡ x
join-split s = refl
join-split mPlus = refl
join-split mMinus = refl
join-split mZero = refl

split-join : (x : Sector) → split (join x) ≡ x
split-join (retained sMode) = refl
split-join (retained plusMode) = refl
split-join (retained minusMode) = refl
split-join omittedPz = refl

record FullMode : Set where
  constructor mode
  field
    orbital : FullOrbital
    spin : Shell.SpinState

record SplitMode : Set where
  constructor sectorMode
  field
    sector : Sector
    spin : Shell.SpinState

splitMode : FullMode → SplitMode
splitMode (mode x t) = sectorMode (split x) t

joinMode : SplitMode → FullMode
joinMode (sectorMode x t) = mode (join x) t

join-split-mode : (x : FullMode) → joinMode (splitMode x) ≡ x
join-split-mode (mode x t) rewrite join-split x = refl

split-join-mode : (x : SplitMode) → splitMode (joinMode x) ≡ x
split-join-mode (sectorMode x t) rewrite split-join x = refl

fullShellModes : Atomic.subshellCapacity 0 + Atomic.subshellCapacity 1 ≡ 8
fullShellModes = refl

retainedPlusResidual : 6 + 2 ≡ 8
retainedPlusResidual = refl

orbitalPDimension = Branch.pWaveDimensionIsThree

-- Species is distinct from orbital projection and lattice coordinate.
-- No isotope, ionisation state, electron population or substrate fit inferred.
data MaterialRole : Set where
  bismuth indium antimony : MaterialRole

nuclearCharge : MaterialRole → Nat
nuclearCharge bismuth = 83
nuclearCharge indium = 49
nuclearCharge antimony = 51

speciesAt : MaterialRole → Nat → Nat → Atomic.AtomicIndex
speciesAt r n e = Atomic.atomicIndex (nuclearCharge r) n e

record Site : Set where
  constructor site
  field
    coordinate : Geometry.Bary
    role : MaterialRole
    neutronCount electronCount : Nat

atomAt : Site → Atomic.AtomicIndex
atomAt (site p r n e) = speciesAt r n e

rotateSite : Site → Site
rotateSite (site p r n e) = site (Geometry.rotateB p) r n e

rotationPreservesSpecies : (x : Site) →
  Atomic.ElementEquivalent (atomAt (rotateSite x)) (atomAt x)
rotationPreservesSpecies (site p r n e) = refl

rotationPreservesAtomicIndex : (x : Site) →
  atomAt (rotateSite x) ≡ atomAt x
rotationPreservesAtomicIndex (site p r n e) = refl

rotateSiteCubed : (x : Site) →
  rotateSite (rotateSite (rotateSite x)) ≡ x
rotateSiteCubed (site p r n e) rewrite Geometry.rotateB³ p = refl

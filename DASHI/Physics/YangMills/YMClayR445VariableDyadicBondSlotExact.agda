module DASHI.Physics.YangMills.YMClayR445VariableDyadicBondSlotExact where

------------------------------------------------------------------------
-- Generalize the existing side-four R445 geometric pair/residual codec.
-- Use the actual native block/unblock equivalence M*2, not consecutive
-- positions in the canonical site-major, axis-minor Wilson vector.
-- The slot is the full 4-bit block offset, with bit zero swapped onto
-- the selected positive axis. Slots 0 and 1 are the axial pair; 2..15
-- are all spectator offsets. This is a two-sided source label codec,
-- not an identification of straight paths with historical CMP98 Q.
-- Attribution: Balaban block geometry and original DASHI R445 owners.
------------------------------------------------------------------------

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Empty using (⊥)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)
open import Data.Nat.Properties using (*-comm; *-distribˡ-+)
import Data.Fin.Base as Fin
import DASHI.Physics.YangMills.YMClayNativeCyclicFinIsoSafeExact as Iso
import DASHI.Physics.YangMills.BalabanClayT2PeriodicAdjacencyBFSExact as Adj
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicCoordinateClosureExact as Closure
import Data.Vec.Base as Vec
import DASHI.Physics.YangMills.YMClayNativeC3AdjacentSortProgramExact as Sort
import DASHI.Physics.YangMills.YMClayNativeAllScaleBlockedCoarseGaugeLiftExact as Gauge

import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as T
import DASHI.Physics.YangMills.P06FaceCubeTorusGeometry as Cube
import DASHI.Physics.YangMills.BalabanBlockedPeriodicLattice as Block
import DASHI.Physics.YangMills.YMClayNativeBlockedPeriodicBondWeldExact as Weld
import DASHI.Physics.YangMills.BalabanFiniteEnumerationDistinctExact as Unique
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClayW1ActualVariableWilsonSourceExact as Actual
import DASHI.Physics.YangMills.YMClayNativeBlockedPositiveHolonomyGaugeExact as Native
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bond
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClayNative1024WeightedWilsonReindexExact as Reindex
import DASHI.Physics.YangMills.YMClayNativeC3SingleVectorPermutationCertificateExact as Single
open import DASHI.Foundations.RealAnalysisAxioms using (ℝ)

Slot : Set
Slot = T.CyclicIndex 16

slotOffset : Slot → Cube.Cube4 2
slotOffset T.zeroᵢ = (Cube.cube4 Fin.zero Fin.zero Fin.zero Fin.zero)
slotOffset (T.sucᵢ T.zeroᵢ) = (Cube.cube4 (Fin.suc Fin.zero) Fin.zero Fin.zero Fin.zero)
slotOffset (T.sucᵢ (T.sucᵢ T.zeroᵢ)) = (Cube.cube4 Fin.zero (Fin.suc Fin.zero) Fin.zero Fin.zero)
slotOffset (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) = (Cube.cube4 (Fin.suc Fin.zero) (Fin.suc Fin.zero) Fin.zero Fin.zero)
slotOffset (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))) = (Cube.cube4 Fin.zero Fin.zero (Fin.suc Fin.zero) Fin.zero)
slotOffset (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))) = (Cube.cube4 (Fin.suc Fin.zero) Fin.zero (Fin.suc Fin.zero) Fin.zero)
slotOffset (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))))) = (Cube.cube4 Fin.zero (Fin.suc Fin.zero) (Fin.suc Fin.zero) Fin.zero)
slotOffset (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))))) = (Cube.cube4 (Fin.suc Fin.zero) (Fin.suc Fin.zero) (Fin.suc Fin.zero) Fin.zero)
slotOffset (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))))))) = (Cube.cube4 Fin.zero Fin.zero Fin.zero (Fin.suc Fin.zero))
slotOffset (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))))))) = (Cube.cube4 (Fin.suc Fin.zero) Fin.zero Fin.zero (Fin.suc Fin.zero))
slotOffset (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))))))))) = (Cube.cube4 Fin.zero (Fin.suc Fin.zero) Fin.zero (Fin.suc Fin.zero))
slotOffset (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))))))))) = (Cube.cube4 (Fin.suc Fin.zero) (Fin.suc Fin.zero) Fin.zero (Fin.suc Fin.zero))
slotOffset (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))))))))))) = (Cube.cube4 Fin.zero Fin.zero (Fin.suc Fin.zero) (Fin.suc Fin.zero))
slotOffset (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))))))))))) = (Cube.cube4 (Fin.suc Fin.zero) Fin.zero (Fin.suc Fin.zero) (Fin.suc Fin.zero))
slotOffset (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))))))))))))) = (Cube.cube4 Fin.zero (Fin.suc Fin.zero) (Fin.suc Fin.zero) (Fin.suc Fin.zero))
slotOffset (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))))))))))))) = (Cube.cube4 (Fin.suc Fin.zero) (Fin.suc Fin.zero) (Fin.suc Fin.zero) (Fin.suc Fin.zero))

offsetSlot : Cube.Cube4 2 → Slot
offsetSlot (Cube.cube4 Fin.zero Fin.zero Fin.zero Fin.zero) = T.zeroᵢ
offsetSlot (Cube.cube4 (Fin.suc Fin.zero) Fin.zero Fin.zero Fin.zero) = (T.sucᵢ T.zeroᵢ)
offsetSlot (Cube.cube4 Fin.zero (Fin.suc Fin.zero) Fin.zero Fin.zero) = (T.sucᵢ (T.sucᵢ T.zeroᵢ))
offsetSlot (Cube.cube4 (Fin.suc Fin.zero) (Fin.suc Fin.zero) Fin.zero Fin.zero) = (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))
offsetSlot (Cube.cube4 Fin.zero Fin.zero (Fin.suc Fin.zero) Fin.zero) = (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))
offsetSlot (Cube.cube4 (Fin.suc Fin.zero) Fin.zero (Fin.suc Fin.zero) Fin.zero) = (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))))
offsetSlot (Cube.cube4 Fin.zero (Fin.suc Fin.zero) (Fin.suc Fin.zero) Fin.zero) = (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))))
offsetSlot (Cube.cube4 (Fin.suc Fin.zero) (Fin.suc Fin.zero) (Fin.suc Fin.zero) Fin.zero) = (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))))))
offsetSlot (Cube.cube4 Fin.zero Fin.zero Fin.zero (Fin.suc Fin.zero)) = (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))))))
offsetSlot (Cube.cube4 (Fin.suc Fin.zero) Fin.zero Fin.zero (Fin.suc Fin.zero)) = (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))))))))
offsetSlot (Cube.cube4 Fin.zero (Fin.suc Fin.zero) Fin.zero (Fin.suc Fin.zero)) = (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))))))))
offsetSlot (Cube.cube4 (Fin.suc Fin.zero) (Fin.suc Fin.zero) Fin.zero (Fin.suc Fin.zero)) = (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))))))))))
offsetSlot (Cube.cube4 Fin.zero Fin.zero (Fin.suc Fin.zero) (Fin.suc Fin.zero)) = (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))))))))))
offsetSlot (Cube.cube4 (Fin.suc Fin.zero) Fin.zero (Fin.suc Fin.zero) (Fin.suc Fin.zero)) = (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))))))))))))
offsetSlot (Cube.cube4 Fin.zero (Fin.suc Fin.zero) (Fin.suc Fin.zero) (Fin.suc Fin.zero)) = (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))))))))))))
offsetSlot (Cube.cube4 (Fin.suc Fin.zero) (Fin.suc Fin.zero) (Fin.suc Fin.zero) (Fin.suc Fin.zero)) = (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))))))))))))))

offsetSlotRoundTrip : ∀ slot → offsetSlot (slotOffset slot) ≡ slot
offsetSlotRoundTrip T.zeroᵢ = refl
offsetSlotRoundTrip (T.sucᵢ T.zeroᵢ) = refl
offsetSlotRoundTrip (T.sucᵢ (T.sucᵢ T.zeroᵢ)) = refl
offsetSlotRoundTrip (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) = refl
offsetSlotRoundTrip (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))) = refl
offsetSlotRoundTrip (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))) = refl
offsetSlotRoundTrip (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))))) = refl
offsetSlotRoundTrip (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))))) = refl
offsetSlotRoundTrip (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))))))) = refl
offsetSlotRoundTrip (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))))))) = refl
offsetSlotRoundTrip (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))))))))) = refl
offsetSlotRoundTrip (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))))))))) = refl
offsetSlotRoundTrip (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))))))))))) = refl
offsetSlotRoundTrip (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))))))))))) = refl
offsetSlotRoundTrip (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))))))))))))) = refl
offsetSlotRoundTrip (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))))))))))))) = refl

slotOffsetRoundTrip : ∀ offset → slotOffset (offsetSlot offset) ≡ offset
slotOffsetRoundTrip (Cube.cube4 Fin.zero Fin.zero Fin.zero Fin.zero) = refl
slotOffsetRoundTrip (Cube.cube4 (Fin.suc Fin.zero) Fin.zero Fin.zero Fin.zero) = refl
slotOffsetRoundTrip (Cube.cube4 Fin.zero (Fin.suc Fin.zero) Fin.zero Fin.zero) = refl
slotOffsetRoundTrip (Cube.cube4 (Fin.suc Fin.zero) (Fin.suc Fin.zero) Fin.zero Fin.zero) = refl
slotOffsetRoundTrip (Cube.cube4 Fin.zero Fin.zero (Fin.suc Fin.zero) Fin.zero) = refl
slotOffsetRoundTrip (Cube.cube4 (Fin.suc Fin.zero) Fin.zero (Fin.suc Fin.zero) Fin.zero) = refl
slotOffsetRoundTrip (Cube.cube4 Fin.zero (Fin.suc Fin.zero) (Fin.suc Fin.zero) Fin.zero) = refl
slotOffsetRoundTrip (Cube.cube4 (Fin.suc Fin.zero) (Fin.suc Fin.zero) (Fin.suc Fin.zero) Fin.zero) = refl
slotOffsetRoundTrip (Cube.cube4 Fin.zero Fin.zero Fin.zero (Fin.suc Fin.zero)) = refl
slotOffsetRoundTrip (Cube.cube4 (Fin.suc Fin.zero) Fin.zero Fin.zero (Fin.suc Fin.zero)) = refl
slotOffsetRoundTrip (Cube.cube4 Fin.zero (Fin.suc Fin.zero) Fin.zero (Fin.suc Fin.zero)) = refl
slotOffsetRoundTrip (Cube.cube4 (Fin.suc Fin.zero) (Fin.suc Fin.zero) Fin.zero (Fin.suc Fin.zero)) = refl
slotOffsetRoundTrip (Cube.cube4 Fin.zero Fin.zero (Fin.suc Fin.zero) (Fin.suc Fin.zero)) = refl
slotOffsetRoundTrip (Cube.cube4 (Fin.suc Fin.zero) Fin.zero (Fin.suc Fin.zero) (Fin.suc Fin.zero)) = refl
slotOffsetRoundTrip (Cube.cube4 Fin.zero (Fin.suc Fin.zero) (Fin.suc Fin.zero) (Fin.suc Fin.zero)) = refl
slotOffsetRoundTrip (Cube.cube4 (Fin.suc Fin.zero) (Fin.suc Fin.zero) (Fin.suc Fin.zero) (Fin.suc Fin.zero)) = refl

-- One involution puts the phase bit on the actual axial coordinate.
axisSwap : T.Axis4 → Cube.Cube4 2 → Cube.Cube4 2
axisSwap T.zeroᵢ offset = offset
axisSwap (T.sucᵢ T.zeroᵢ) (Cube.cube4 a b c d) = Cube.cube4 b a c d
axisSwap (T.sucᵢ (T.sucᵢ T.zeroᵢ)) (Cube.cube4 a b c d) = Cube.cube4 c b a d
axisSwap (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) (Cube.cube4 a b c d) = Cube.cube4 d b c a

axisSwapInvolution : ∀ axis offset → axisSwap axis (axisSwap axis offset) ≡ offset
axisSwapInvolution T.zeroᵢ offset = refl
axisSwapInvolution (T.sucᵢ T.zeroᵢ) (Cube.cube4 a b c d) = refl
axisSwapInvolution (T.sucᵢ (T.sucᵢ T.zeroᵢ)) (Cube.cube4 a b c d) = refl
axisSwapInvolution (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) (Cube.cube4 a b c d) = refl

module Geometry (M : Nat) where
  CoarseBond : Set
  CoarseBond = T.PositiveBond M

  FineBond : Set
  FineBond = T.PositiveBond (M * 2)

  Label : Set
  Label = T.Product CoarseBond Slot

  encode : Label → FineBond
  encode (T.pair (T.pair site axis) slot) =
    Weld.unblockNativeBond M 2
      (T.pair (Block.blockedCube4 (Weld.siteToCube site)
        (axisSwap axis (slotOffset slot))) axis)

  decodeBlocked : Weld.BlockedPositiveBond M 2 → Label
  decodeBlocked (T.pair (Block.blockedCube4 coarse offset) axis) =
    T.pair (T.pair (Weld.cubeToSite coarse) axis)
      (offsetSlot (axisSwap axis offset))

  decode : FineBond → Label
  decode fine = decodeBlocked (Weld.blockNativeBond M 2 fine)

  decodeEncode : ∀ label → decode (encode label) ≡ label
  decodeEncode (T.pair (T.pair site axis) slot)
    rewrite Weld.blockNativeBondAfterUnblock M 2
      (T.pair (Block.blockedCube4 (Weld.siteToCube site)
        (axisSwap axis (slotOffset slot))) axis)
      | Weld.siteCubeRoundtrip site
      | axisSwapInvolution axis (slotOffset slot)
      | offsetSlotRoundTrip slot = refl

  encodeDecodedBlocked : ∀ blocked →
    encode (decodeBlocked blocked) ≡ Weld.unblockNativeBond M 2 blocked
  encodeDecodedBlocked (T.pair (Block.blockedCube4 coarse offset) axis)
    rewrite Weld.cubeSiteRoundtrip coarse
      | slotOffsetRoundTrip (axisSwap axis offset)
      | axisSwapInvolution axis offset = refl

  encodeDecode : ∀ fine → encode (decode fine) ≡ fine
  encodeDecode fine =
    trans (encodeDecodedBlocked (Weld.blockNativeBond M 2 fine))
      (Weld.unblockNativeBondAfterBlock M 2 fine)

  encodeInjective : ∀ {left right} → encode left ≡ encode right → left ≡ right
  encodeInjective {left} {right} eq =
    trans (sym (decodeEncode left)) (trans (cong decode eq) (decodeEncode right))

  firstFineBond : CoarseBond → FineBond
  firstFineBond coarse = encode (T.pair coarse T.zeroᵢ)

  secondFineBond : CoarseBond → FineBond
  secondFineBond coarse = encode (T.pair coarse (T.sucᵢ T.zeroᵢ))

  firstSecondDisjoint : ∀ left right → firstFineBond left ≡ secondFineBond right → ⊥
  firstSecondDisjoint left right eq with cong T.second (encodeInjective eq)
  ... | ()

  selectedSlots : List Slot
  selectedSlots = T.zeroᵢ ∷ T.sucᵢ T.zeroᵢ ∷ []

  spectatorSlots : List Slot
  spectatorSlots = T.map T.sucᵢ (T.map T.sucᵢ (T.allCyclicIndices 14))

  selectedSlotsDistinct : Unique.DuplicateFree selectedSlots
  selectedSlotsDistinct = Unique._∷-free_ (λ { (T.there ()) })
    (Unique._∷-free_ (λ ()) Unique.[]-free)

  spectatorSlotsDistinct : Unique.DuplicateFree spectatorSlots
  spectatorSlotsDistinct =
    Unique.sucMapDuplicateFree (Unique.sucMapDuplicateFree (Unique.allCyclicIndicesDuplicateFree 14))

  slotPartition : ∀ slot → (slot T.∈ selectedSlots) ⊎ (slot T.∈ spectatorSlots)
  slotPartition T.zeroᵢ = inj₁ T.here
  slotPartition (T.sucᵢ T.zeroᵢ) = inj₁ (T.there T.here)
  slotPartition (T.sucᵢ (T.sucᵢ slot)) =
    inj₂ (T.mapMembership T.sucᵢ (T.mapMembership T.sucᵢ (T.allCyclicIndicesComplete slot)))

  slotDisjoint : ∀ {slot} → slot T.∈ selectedSlots → slot T.∈ spectatorSlots → ⊥
  slotDisjoint T.here residual = Unique.zeroNotInSucMapGeneric residual
  slotDisjoint (T.there T.here) residual =
    Unique.zeroNotInSucMapGeneric (Unique.sucMapMembershipInverse residual)
  slotDisjoint (T.there (T.there ())) residual

  coarseLabels : List CoarseBond
  coarseLabels = T.elements (Codec.originalPositiveBondFinite M)

  pairLabels : List Label
  pairLabels = T.cartesian coarseLabels selectedSlots

  spectatorLabels : List Label
  spectatorLabels = T.cartesian coarseLabels spectatorSlots

  -- Project membership through the original cartesian enumeration.
  mappedSecondMembership :
    ∀ {fixed : CoarseBond} {value : Label} {slots : List Slot} →
    value T.∈ T.map (λ s → T.pair fixed s) slots → T.second value T.∈ slots
  mappedSecondMembership {slots = s ∷ ss} T.here = T.here
  mappedSecondMembership {slots = s ∷ ss} (T.there inTail) =
    T.there (mappedSecondMembership inTail)

  cartesianSecondMembership :
    ∀ {value : Label} {coarse : List CoarseBond} {slots : List Slot} →
    value T.∈ T.cartesian coarse slots → T.second value T.∈ slots
  cartesianSecondMembership {coarse = []} ()
  cartesianSecondMembership {coarse = c ∷ cs} member
    with Unique.splitAppendMembership member
  ... | inj₁ inHead = mappedSecondMembership inHead
  ... | inj₂ inTail = cartesianSecondMembership inTail

  labelDistinct : Unique.DuplicateFree (T._++_ pairLabels spectatorLabels)
  labelDistinct = Unique.appendDuplicateFree
    (Unique.cartesianDuplicateFree (Codec.originalPositiveBondDistinct M) selectedSlotsDistinct)
    (Unique.cartesianDuplicateFree (Codec.originalPositiveBondDistinct M) spectatorSlotsDistinct)
    (record { disjoint = λ a b →
      slotDisjoint (cartesianSecondMembership a) (cartesianSecondMembership b) })

  labelComplete : ∀ label → label T.∈ T._++_ pairLabels spectatorLabels
  labelComplete (T.pair coarse slot) with slotPartition slot
  ... | inj₁ selected = T.appendMembershipLeft
    (T.cartesianMembership (T.complete (Codec.originalPositiveBondFinite M) coarse) selected)
  ... | inj₂ spectator = T.appendMembershipRight
    (T.cartesianMembership (T.complete (Codec.originalPositiveBondFinite M) coarse) spectator)

  targetLabels : List FineBond
  targetLabels = T.map encode (T._++_ pairLabels spectatorLabels)

  targetDistinct : Unique.DuplicateFree targetLabels
  targetDistinct = Unique.mapDuplicateFree encodeInjective labelDistinct

  targetComplete : ∀ fine → fine T.∈ targetLabels
  targetComplete fine =
    subst (λ b → b T.∈ targetLabels) (encodeDecode fine)
      (T.mapMembership encode (labelComplete (decode fine)))

  targetFinite : T.FiniteEnumeration FineBond
  targetFinite = record { elements = targetLabels ; complete = targetComplete }

  pairLabelCount : Codec.listLength pairLabels ≡ Codec.originalPositiveBondCount M * 2
  pairLabelCount = trans (Codec.listLengthCartesian coarseLabels selectedSlots) refl

  spectatorLabelCount : Codec.listLength spectatorLabels ≡ Codec.originalPositiveBondCount M * 14
  spectatorLabelCount = trans (Codec.listLengthCartesian coarseLabels spectatorSlots) refl

  fineCount : Codec.originalPositiveBondCount (M * 2) ≡ 16 * Codec.originalPositiveBondCount M
  fineCount =
    trans (Codec.originalPositiveBondCountFormula (M * 2))
      (trans (cong (λ side → (side * side) * (side * side) * 4) (*-comm M 2))
        (trans (Actual.sixteenBondCount M)
          (cong (λ n → 16 * n) (sym (Codec.originalPositiveBondCountFormula M)))))

  targetCount : Codec.listLength targetLabels ≡ Codec.originalPositiveBondCount (M * 2)
  targetCount =
    trans (Codec.listLengthMap encode (T._++_ pairLabels spectatorLabels))
      (trans (Codec.listLengthAppend pairLabels spectatorLabels)
        (trans (cong₂ _+_ pairLabelCount spectatorLabelCount)
          (trans (sym (*-distribˡ-+ (Codec.originalPositiveBondCount M) 2 14))
            (trans (*-comm (Codec.originalPositiveBondCount M) 16) (sym fineCount)))))

  -- Round trip on arbitrary value vectors, using the existing native
  -- exact finite enumeration codec. No function extensionality.
  toPairSpectator : ∀ {A : Set} →
    Vec.Vec A (Codec.originalPositiveBondCount (M * 2)) →
    Vec.Vec A (Codec.listLength targetLabels)
  toPairSpectator v = Codec.encodeField targetFinite (Codec.decodeOriginalBonds (M * 2) v)

  toCanonical : ∀ {A : Set} →
    Vec.Vec A (Codec.listLength targetLabels) →
    Vec.Vec A (Codec.originalPositiveBondCount (M * 2))
  toCanonical v = Codec.encodeOriginalBonds (M * 2) (Codec.decodeField targetFinite v)

  canonicalRoundTrip : ∀ {A : Set} (v : Vec.Vec A (Codec.originalPositiveBondCount (M * 2))) →
    toCanonical (toPairSpectator v) ≡ v
  canonicalRoundTrip v =
    trans (Codec.originalBondsEncodePointwise (M * 2) _ _
      (Codec.decodeEncodeAt targetFinite (Codec.decodeOriginalBonds (M * 2) v)))
      (Codec.originalBondsEncodeDecodeExactly (M * 2) v)

  pairSpectatorRoundTrip : ∀ {A : Set} (v : Vec.Vec A (Codec.listLength targetLabels)) →
    toPairSpectator (toCanonical v) ≡ v
  pairSpectatorRoundTrip v =
    trans (Codec.encodeFieldPointwise targetFinite _ _
      (Codec.originalBondsDecodeEncodeAt (M * 2) (Codec.decodeField targetFinite v)))
      (Codec.encodeDecodeExactly targetFinite targetDistinct v)

  targetVector : Vec.Vec FineBond (Codec.originalPositiveBondCount (M * 2))
  targetVector = subst (Vec.Vec FineBond) targetCount (Codec.encodeField targetFinite (λ b → b))

-- General native straight-path selector agreement, first phase.
-- The second-phase and dyadic endpoint proofs are below.
firstSlotIsNativeOrigin : ∀ {m Value} (group : Bond.ExactLinkGroup Value)
  (site : T.periodicTorus4Definition (suc m)) (axis : T.Axis4) →
  Geometry.firstFineBond (suc m) (T.pair site axis)
    ≡ T.pair (Native.fineBlockOrigin {m = m} {l = 1} group site) axis
firstSlotIsNativeOrigin group site T.zeroᵢ = refl
firstSlotIsNativeOrigin group site (T.sucᵢ T.zeroᵢ) = refl
firstSlotIsNativeOrigin group site (T.sucᵢ (T.sucᵢ T.zeroᵢ)) = refl
firstSlotIsNativeOrigin group site (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) = refl

-- Closed negative control: the first two CANONICAL side-four bond
-- labels are different directions from the same site. A concatenated
-- pair vector decoded without the pair permutation is NOT R445.
canonicalSideFourFirstAxis :
  T.second (Codec.listAt (T.elements (Codec.originalPositiveBondFinite 4)) Fin.zero)
    ≡ T.zeroᵢ
canonicalSideFourFirstAxis = refl

canonicalSideFourSecondAxis :
  T.second (Codec.listAt (T.elements (Codec.originalPositiveBondFinite 4)) (Fin.suc Fin.zero))
    ≡ T.sucᵢ T.zeroᵢ
canonicalSideFourSecondAxis = refl

canonicalSideFourPairNotAxial :
  T.second (Codec.listAt (T.elements (Codec.originalPositiveBondFinite 4)) Fin.zero)
    ≡ T.second (Codec.listAt (T.elements (Codec.originalPositiveBondFinite 4)) (Fin.suc Fin.zero))
    → ⊥
canonicalSideFourPairNotAxial ()

------------------------------------------------------------------------
-- Native dyadic cyclic carry, including wrap. Retain both offset phases.
------------------------------------------------------------------------

evenPhase : ∀ {n} → T.CyclicIndex n → T.CyclicIndex (n * 2)
evenPhase T.zeroᵢ = T.zeroᵢ
evenPhase (T.sucᵢ i) = T.sucᵢ (T.sucᵢ (evenPhase i))

oddPhase : ∀ {n} → T.CyclicIndex n → T.CyclicIndex (n * 2)
oddPhase T.zeroᵢ = T.sucᵢ T.zeroᵢ
oddPhase (T.sucᵢ i) = T.sucᵢ (T.sucᵢ (oddPhase i))

evenCombine : ∀ {n} (i : T.CyclicIndex n) →
  Iso.finToCyclic (Fin.combine (Iso.cyclicToFin i) (Fin.zero {n = 1}))
  ≡ evenPhase i
evenCombine T.zeroᵢ = refl
evenCombine (T.sucᵢ i) = cong (λ x → T.sucᵢ (T.sucᵢ x)) (evenCombine i)

oddCombine : ∀ {n} (i : T.CyclicIndex n) →
  Iso.finToCyclic (Fin.combine (Iso.cyclicToFin i) (Fin.suc (Fin.zero {n = 0})))
  ≡ oddPhase i
oddCombine T.zeroᵢ = refl
oddCombine (T.sucᵢ i) = cong (λ x → T.sucᵢ (T.sucᵢ x)) (oddCombine i)

nativeEmptyElim : ∀ {A : Set} → T.Empty → A
nativeEmptyElim ()

evenNotLast : ∀ {n} (i : T.CyclicIndex (suc n)) →
  evenPhase i ≡ Adj.lastCyclic → T.Empty
evenNotLast T.zeroᵢ ()
evenNotLast {suc n} (T.sucᵢ i) eq =
  evenNotLast i (T.sucInjective (T.sucInjective eq))

oddLast : ∀ n → oddPhase (Adj.lastCyclic {n}) ≡ Adj.lastCyclic
oddLast zero = refl
oddLast (suc n) = cong (λ x → T.sucᵢ (T.sucᵢ x)) (oddLast n)

oddReflectLast : ∀ {n} (i : T.CyclicIndex (suc n)) →
  oddPhase i ≡ Adj.lastCyclic → i ≡ Adj.lastCyclic
oddReflectLast {zero} T.zeroᵢ eq = refl
oddReflectLast {suc n} T.zeroᵢ ()
oddReflectLast {suc n} (T.sucᵢ i) eq =
  cong T.sucᵢ (oddReflectLast i (T.sucInjective (T.sucInjective eq)))

successorLift : ∀ {n} (i : T.CyclicIndex (suc n)) →
  (i ≡ Adj.lastCyclic → T.Empty) →
  Adj.cyclicSuccessor (T.sucᵢ i) ≡ T.sucᵢ (Adj.cyclicSuccessor i)
successorLift i notLast with T.cyclicIndexDecidableEquality i Adj.lastCyclic
... | T.yes eq = nativeEmptyElim (notLast eq)
... | T.no _ = refl

successorEven : ∀ {n} (i : T.CyclicIndex (suc n)) →
  Adj.cyclicSuccessor (evenPhase i) ≡ oddPhase i
successorEven T.zeroᵢ = refl
successorEven {suc n} (T.sucᵢ i) =
  trans (successorLift (T.sucᵢ (evenPhase i))
    (λ eq → evenNotLast i (T.sucInjective eq)))
    (cong T.sucᵢ
      (trans (successorLift (evenPhase i) (evenNotLast i))
        (cong T.sucᵢ (successorEven i))))

successorOdd : ∀ {n} (i : T.CyclicIndex (suc n)) →
  Adj.cyclicSuccessor (oddPhase i) ≡ evenPhase (Adj.cyclicSuccessor i)
successorOdd {zero} T.zeroᵢ = refl
successorOdd {suc n} T.zeroᵢ = refl
successorOdd {suc n} (T.sucᵢ i)
  with T.cyclicIndexDecidableEquality i Adj.lastCyclic
... | T.yes eq =
  trans (cong Adj.cyclicSuccessor
    (cong (λ x → T.sucᵢ (T.sucᵢ x))
      (trans (cong oddPhase eq) (oddLast n))))
    Closure.successorLastIsZero
... | T.no notLast =
  trans (successorLift (T.sucᵢ (oddPhase i))
    (λ eq → notLast (oddReflectLast i (T.sucInjective eq))))
    (cong T.sucᵢ
      (trans (successorLift (oddPhase i)
        (λ eq → notLast (oddReflectLast i eq)))
        (cong T.sucᵢ (successorOdd i))))

-- The pair-selector is exactly the original positive-link walk.
secondSlotIsNativeStep : ∀ {m Value} (group : Bond.ExactLinkGroup Value)
  (site : T.periodicTorus4Definition (suc m)) (axis : T.Axis4) →
  Geometry.secondFineBond (suc m) (T.pair site axis)
    ≡ T.pair (Bond.positiveStep (Native.fineBlockOrigin {m = m} {l = 1} group site) axis) axis
secondSlotIsNativeStep group (T.pair (T.pair a b) (T.pair c d)) T.zeroᵢ
  rewrite oddCombine a | evenCombine a
        | evenCombine b
        | evenCombine c
        | evenCombine d
        | successorEven a = refl
secondSlotIsNativeStep group (T.pair (T.pair a b) (T.pair c d)) (T.sucᵢ T.zeroᵢ)
  rewrite evenCombine a
        | oddCombine b | evenCombine b
        | evenCombine c
        | evenCombine d
        | successorEven b = refl
secondSlotIsNativeStep group (T.pair (T.pair a b) (T.pair c d)) (T.sucᵢ (T.sucᵢ T.zeroᵢ))
  rewrite evenCombine a
        | evenCombine b
        | oddCombine c | evenCombine c
        | evenCombine d
        | successorEven c = refl
secondSlotIsNativeStep group (T.pair (T.pair a b) (T.pair c d)) (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))
  rewrite evenCombine a
        | evenCombine b
        | evenCombine c
        | oddCombine d | evenCombine d
        | successorEven d = refl

-- Two positive steps commute with the actual coarse step, including wrap.
nativeDyadicEndpoint : ∀ {m Value} (group : Bond.ExactLinkGroup Value) →
  Native.BlockEndpointCompatibility {m = m} {l = 1} group
nativeDyadicEndpoint group (T.pair (T.pair a b) (T.pair c d)) T.zeroᵢ
  rewrite evenCombine a
        | evenCombine b
        | evenCombine c
        | evenCombine d
        | evenCombine (Adj.cyclicSuccessor a)
        | successorEven a
        | successorOdd a = refl
nativeDyadicEndpoint group (T.pair (T.pair a b) (T.pair c d)) (T.sucᵢ T.zeroᵢ)
  rewrite evenCombine a
        | evenCombine b
        | evenCombine c
        | evenCombine d
        | evenCombine (Adj.cyclicSuccessor b)
        | successorEven b
        | successorOdd b = refl
nativeDyadicEndpoint group (T.pair (T.pair a b) (T.pair c d)) (T.sucᵢ (T.sucᵢ T.zeroᵢ))
  rewrite evenCombine a
        | evenCombine b
        | evenCombine c
        | evenCombine d
        | evenCombine (Adj.cyclicSuccessor c)
        | successorEven c
        | successorOdd c = refl
nativeDyadicEndpoint group (T.pair (T.pair a b) (T.pair c d)) (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))
  rewrite evenCombine a
        | evenCombine b
        | evenCombine c
        | evenCombine d
        | evenCombine (Adj.cyclicSuccessor d)
        | successorEven d
        | successorOdd d = refl

------------------------------------------------------------------------
-- Full arbitrary-size physical reindex. The generic membership-certified
-- native adjacent program, existing universal map law and existing
-- weighted integral congruence are the only ingredients.
------------------------------------------------------------------------

mapCast : ∀ {A B : Set} {n m} (eq : n ≡ m) (f : A → B)
    (v : Vec.Vec A n) →
  Vec.map f (subst (Vec.Vec A) eq v) ≡
  subst (Vec.Vec B) eq (Vec.map f v)
mapCast refl f v = refl

module PhysicalPermutation (M : Nat) where
  open Geometry M

  Count : Nat
  Count = Codec.originalPositiveBondCount (M * 2)

  canonicalLabels : Vec.Vec FineBond Count
  canonicalLabels = Codec.encodeOriginalBonds (M * 2) (λ b → b)

  canonicalListExact :
    Sort.labelsOf canonicalLabels ≡ T.elements (Codec.originalPositiveBondFinite (M * 2))
  canonicalListExact =
    Sort.labelsOfListValues (T.elements (Codec.originalPositiveBondFinite (M * 2)))

  targetListExact : Sort.labelsOf targetVector ≡ targetLabels
  targetListExact = trans
    (Sort.labelsOfCast targetCount (Codec.encodeField targetFinite (λ b → b)))
    (Sort.labelsOfListValues targetLabels)

  targetVectorDistinct : Unique.DuplicateFree (Sort.labelsOf targetVector)
  targetVectorDistinct = subst Unique.DuplicateFree (sym targetListExact) targetDistinct

  targetInCanonical : ∀ {b} → b T.∈ Sort.labelsOf targetVector →
    b T.∈ Sort.labelsOf canonicalLabels
  targetInCanonical {b} member =
    subst (λ labels → b T.∈ labels) (sym canonicalListExact)
      (T.complete (Codec.originalPositiveBondFinite (M * 2)) b)

  certificate : Sort.CertifiedReordering canonicalLabels targetVector
  certificate = Sort.certifiedReorder targetVector canonicalLabels
    targetVectorDistinct targetInCanonical

  physicalProgram : Haar.LinkPermutation Count
  physicalProgram = Sort.reorderProgram certificate

  sortedVector : ∀ {A : Set} → Vec.Vec A Count → Vec.Vec A Count
  sortedVector {A} v = subst (Vec.Vec A) targetCount (toPairSpectator v)

  unsortedVector : ∀ {A : Set} → Vec.Vec A Count → Vec.Vec A Count
  unsortedVector {A} v = toCanonical (subst (Vec.Vec A) (sym targetCount) v)

  sortedRoundTrip : ∀ {A : Set} (v : Vec.Vec A Count) →
    unsortedVector (sortedVector v) ≡ v
  sortedRoundTrip v =
    trans (cong toCanonical (Actual.unsubstThenSubst targetCount (toPairSpectator v)))
      (canonicalRoundTrip v)

  unsortedRoundTrip : ∀ {A : Set} (v : Vec.Vec A Count) →
    sortedVector (unsortedVector v) ≡ v
  unsortedRoundTrip {A} v =
    trans (cong (subst (Vec.Vec A) targetCount)
      (pairSpectatorRoundTrip (subst (Vec.Vec A) (sym targetCount) v)))
      (Actual.substThenUnsubst targetCount v)

  reconstructCanonical : ∀ {A : Set} (v : Vec.Vec A Count) →
    Vec.map (Codec.decodeOriginalBonds (M * 2) v) canonicalLabels ≡ v
  reconstructCanonical v = trans
    (Single.mapListValues (T.elements (Codec.originalPositiveBondFinite (M * 2)))
      (Codec.decodeOriginalBonds (M * 2) v) (λ b → b))
    (Codec.originalBondsEncodeDecodeExactly (M * 2) v)

  reconstructSorted : ∀ {A : Set} (v : Vec.Vec A Count) →
    Vec.map (Codec.decodeOriginalBonds (M * 2) v) targetVector ≡ sortedVector v
  reconstructSorted {A} v = trans
    (mapCast targetCount (Codec.decodeOriginalBonds (M * 2) v)
      (Codec.encodeField targetFinite (λ b → b)))
    (cong (subst (Vec.Vec A) targetCount)
      (Single.mapListValues targetLabels (Codec.decodeOriginalBonds (M * 2) v) (λ b → b)))

  physicalProgramActs : ∀ {A : Set} (v : Vec.Vec A Count) →
    Haar.permuteLinks physicalProgram v ≡ sortedVector v
  physicalProgramActs v = trans
    (cong (Haar.permuteLinks physicalProgram) (sym (reconstructCanonical v)))
    (trans
      (sym (Single.permuteLinksMap (Codec.decodeOriginalBonds (M * 2) v)
        physicalProgram canonicalLabels))
      (trans
        (cong (Vec.map (Codec.decodeOriginalBonds (M * 2) v)) (Sort.reorderExact certificate))
        (reconstructSorted v)))

  -- Arbitrary original interacting or marked integrand: no independence
  -- of Gibbs links, no cancellation of a spectator, no new Haar law.
  physicallySortedWeight : ∀ {A : Set} →
    (Vec.Vec A Count → ℝ) → Vec.Vec A Count → ℝ
  physicallySortedWeight weight sorted = weight (unsortedVector sorted)

  sortedWeightRecovers : ∀ {A : Set} (weight : Vec.Vec A Count → ℝ) v →
    physicallySortedWeight weight (Haar.permuteLinks physicalProgram v) ≡ weight v
  sortedWeightRecovers weight v =
    cong weight (trans (cong unsortedVector (physicalProgramActs v)) (sortedRoundTrip v))

  physicalWeightedHaarReindex : ∀ {A : Set}
    (source : Haar.OneLinkProductHaar A) (weight : Vec.Vec A Count → ℝ) →
    Haar.productIntegral source weight ≡
    Haar.productIntegral source (physicallySortedWeight weight)
  physicalWeightedHaarReindex source weight =
    trans
      (Reindex.productIntegralCongruent source weight
        (λ v → physicallySortedWeight weight (Haar.permuteLinks physicalProgram v))
        (λ v → sym (sortedWeightRecovers weight v)))
      (Haar.productHaarPermutationInvariant source physicalProgram (physicallySortedWeight weight))

------------------------------------------------------------------------
-- Original group-valued consumer and BIDI label readout.
-- No new gauge field or coarse gauge law: instantiate the existing
-- native all-scale conditional receiver at the proved dyadic endpoint.
------------------------------------------------------------------------

module DyadicPath {m : Nat} {Value : Set} (group : Bond.ExactLinkGroup Value) where
  FineField : Set
  FineField = Bond.PeriodicBondField (1 + m * 2) Value

  CoarseField : Set
  CoarseField = Bond.PeriodicBondField m Value

  selectedPairProduct : FineField → CoarseField
  selectedPairProduct fine b =
    Bond.multiply group
      (fine (Geometry.firstFineBond (suc m) b))
      (fine (Geometry.secondFineBond (suc m) b))

  selectedPairIsNativePath : ∀ fine b →
    selectedPairProduct fine b ≡ Native.nativeBlockedPositiveLinks {m = m} {l = 1} group fine b
  selectedPairIsNativePath fine (T.pair site axis)
    rewrite firstSlotIsNativeOrigin group site axis
          | secondSlotIsNativeStep group site axis =
    cong (Bond.multiply group (fine (T.pair (Native.fineBlockOrigin {m = m} {l = 1} group site) axis)))
      (sym (Bond.identityRight group
        (fine (T.pair (Bond.positiveStep (Native.fineBlockOrigin {m = m} {l = 1} group site) axis) axis))))

  dyadicGaugeEquivariance :
    (fine : FineField) (gamma : Bond.PeriodicSiteGauge m Value) →
    ∀ b →
    Native.nativeBlockedPositiveLinks {m = m} {l = 1} group
      (Bond.transformedBondBase group fine (Gauge.liftCoarseSiteGauge {m = m} {l = 1} gamma)) b
    ≡ Bond.transformedBondBase group
      (Native.nativeBlockedPositiveLinks {m = m} {l = 1} group fine) gamma b
  dyadicGaugeEquivariance fine gamma =
    Gauge.allCoarseGaugeEquivarianceFromEndpoint {m = m} {l = 1}
      group (nativeDyadicEndpoint {m = m} group) fine gamma

  -- The sorted target's decoder gives back the literal original link,
  -- hence its selected pair product is the very same physical path.
  sortedLabelReadout : (v : Vec.Vec Value (PhysicalPermutation.Count (suc m))) →
    ∀ b →
    Codec.decodeField (Geometry.targetFinite (suc m))
      (subst (Vec.Vec Value) (sym (Geometry.targetCount (suc m)))
        (PhysicalPermutation.sortedVector (suc m) v)) b
      ≡ Codec.decodeOriginalBonds (suc m * 2) v b
  sortedLabelReadout v b =
    trans
      (cong (λ xs → Codec.decodeField (Geometry.targetFinite (suc m)) xs b)
        (Actual.unsubstThenSubst (Geometry.targetCount (suc m))
          (Geometry.toPairSpectator (suc m) v)))
      (Codec.decodeEncodeAt (Geometry.targetFinite (suc m))
        (Codec.decodeOriginalBonds (suc m * 2) v) b)

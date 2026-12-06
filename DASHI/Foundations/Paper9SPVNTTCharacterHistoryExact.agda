module DASHI.Foundations.Paper9SPVNTTCharacterHistoryExact where

-- Johl Brown / DASHI. Original Paper9 prime residue and spectral owners,
-- no dependency on the unmerged Fourier or portfolio branches.
-- Arbitrary positive period (not restricted to powers of two or three).
-- Root primitivity and word/compiled execution remain distinct receipts.
open import DASHI.Core.Prelude
open import Data.Nat.Primality using (Prime)
open import Data.Nat.DivMod using (_%_)
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as E
import DASHI.Foundations.Paper9SPVNTTPrimeFieldExact as Field

module Character (pPred : Nat) (prime : Prime (suc (suc pPred))) where
  module F = Field.Field pPred prime
  module N = F.NTT

  periodMultiple : ∀ w d q → N.pow w (suc d) ≡ F.oneR →
    N.pow w (q * suc d) ≡ F.oneR
  periodMultiple w d q full =
    trans (cong (N.pow w) (*-comm q (suc d)))
      (trans (sym (N.powIter w (suc d) q))
        (trans (cong (λ v → N.pow v q) full) (N.powOne q)))

  reducePower : ∀ w d k → N.pow w (suc d) ≡ F.oneR →
    N.pow w k ≡ N.pow w (E.rem k d)
  reducePower w d k full =
    trans (cong (N.pow w) (E.decompose k d))
      (trans (N.powAdd w (E.rem k d) (E.quot k d * suc d))
        (trans (cong (F.mulR (N.pow w (E.rem k d)))
                    (periodMultiple w d (E.quot k d) full))
               (N.rightOne (N.pow w (E.rem k d)))))

  act : F.Residue → Nat → F.Residue → F.Residue
  act w k x = F.mulR (N.pow w k) x

  compose : ∀ w i j x → act w i (act w j x) ≡ act w (i + j) x
  compose w i j x =
    trans (sym (F.mulAssoc (N.pow w i) (N.pow w j) x))
      (cong (λ a → F.mulR a x) (sym (N.powAdd w i j)))

  composeReduced : ∀ w d i j x → N.pow w (suc d) ≡ F.oneR →
    act w i (act w j x) ≡ act w (E.rem (i + j) d) x
  composeReduced w d i j x full =
    trans (compose w i j x)
      (cong (λ a → F.mulR a x) (reducePower w d (i + j) full))

  charge : List Nat → Nat
  charge [] = zero
  charge (i ∷ is) = i + charge is

  run : F.Residue → List Nat → F.Residue → F.Residue
  run w [] x = x
  run w (i ∷ is) x = act w i (run w is x)

  runCharge : ∀ w is x → run w is x ≡ act w (charge is) x
  runCharge w [] x = sym (F.mulOne x)
  runCharge w (i ∷ is) x =
    trans (cong (act w i) (runCharge w is x)) (compose w i (charge is) x)

  runReduced : ∀ w d is x → N.pow w (suc d) ≡ F.oneR →
    run w is x ≡ act w (E.rem (charge is) d) x
  runReduced w d is x full =
    trans (runCharge w is x)
      (cong (λ a → F.mulR a x) (reducePower w d (charge is) full))

  -- Reuse the binary-power certificate at the actual selected root.
  -- Full period is enough for phase fusion; minimal period is additionally
  -- needed for character discrimination and Fourier inversion.
  periodFromWords : ∀ w d bs → F.exponent bs ≡ suc d →
    F.raw (F.binaryPow w bs) ≡ F.raw F.oneR →
    N.pow w (suc d) ≡ F.oneR
  periodFromWords w d bs ex checked = F.certPow w F.oneR (suc d) bs ex checked

  -- Exact pair of ordinary/scaled coordinates at a modular word cut.
  -- This invokes the original same-field Montgomery theorem; it does
  -- not assert that a SPIR-V program produced the residue equation.
  wordAction : ∀ R inv a b out w k x →
    F.mulR (F.decode inv) (F.decode R) ≡ F.oneR →
    F.decode a ≡ F.mulR (F.decode R) (N.pow w k) →
    F.decode b ≡ x →
    (a * b) % F.p ≡ (R * out) % F.p →
    F.decode out ≡ act w k x
  wordAction R inv a b out w k x unit ae be eq =
    F.montOrdinary R inv a b out (N.pow w k) x unit ae be eq

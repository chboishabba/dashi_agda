module DASHI.Foundations.BishopPiDecimalValuationDeBruijnExact where

-- SOURCE-WRITTEN / KERNEL PENDING.
-- Reuse the original decimal residue carrier, natural radix codec,
-- uniform bijection transport, and native Paper 9 floor consumer.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_^_; _<_)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (_/_; _%_; [m+kn]%n≡m%n;
  m<n⇒m%n≡m; m<n⇒m/n≡0; m*n/n≡m; +-distrib-/-∣ʳ)
open import Data.Nat.Divisibility using (_∣_; divides)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import Data.Fin.Base as F
import Data.Fin.Properties as FP
import DASHI.Biology.DecimalResidueTowerExact as Decimal
import DASHI.Biology.DecimalCRTResolutionExact as CRT
import DASHI.Foundations.RadixValuationStageBridge as Radix
import DASHI.Foundations.NatRadialTreeCodecExact as NatRadix
import DASHI.Core.FiniteUniformBijectionTransportExact as Uniform
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as Normal

-- The decimal append operation has opposite orientation to the
-- low-to-high valuation-address append. Do not identify the projections.
append : Nat → Nat → Nat
append parent digit = digit + parent * 10

appendRemainder : ∀ parent digit → digit < 10 →
  append parent digit % 10 ≡ digit
appendRemainder parent digit bound =
  trans ([m+kn]%n≡m%n digit parent 10) (m<n⇒m%n≡m bound)

tenDivides : ∀ parent → 10 ∣ (parent * 10)
tenDivides parent = divides parent refl

appendQuotient : ∀ parent digit → digit < 10 →
  append parent digit / 10 ≡ parent
appendQuotient parent digit bound
  rewrite +-distrib-/-∣ʳ digit (tenDivides parent)
        | m<n⇒m/n≡0 bound
        | m*n/n≡m parent 10 = refl

appendRadialQuotient : ∀ parent digit → digit < 10 →
  NatRadix.radixQuotient Radix.decimalChart (append parent digit) ≡ parent
appendRadialQuotient = appendQuotient

Word : Nat → Set
Word = Decimal.Residue10

Digit : Set
Digit = F.Fin 10

-- De Bruijn edge e of width suc m. The SAME edge has two exact
-- coordinate charts. Outgoing splits by quotient 10, incoming
-- splits by remainder 10^m. Cardinality equality alone is not used
-- as a claim of arithmetic CRT.
outSplit : ∀ m → Word (suc m) → Word m × Digit
outSplit m e =
  F.remQuot 10 (F.cast (NP.*-comm 10 (10 ^ m)) e)

outJoin : ∀ m → Word m × Digit → Word (suc m)
outJoin m (w , d) =
  F.cast (NP.*-comm (10 ^ m) 10) (F.combine w d)

outJoinSplit : ∀ m (e : Word (suc m)) → outJoin m (outSplit m e) ≡ e
outJoinSplit m e =
  trans
    (cong (F.cast (NP.*-comm (10 ^ m) 10))
      (FP.combine-remQuot 10 (F.cast (NP.*-comm 10 (10 ^ m)) e)))
    (FP.cast-involutive (NP.*-comm (10 ^ m) 10)
      (NP.*-comm 10 (10 ^ m)) e)

outSplitJoin : ∀ m (p : Word m × Digit) → outSplit m (outJoin m p) ≡ p
outSplitJoin m (w , d) =
  trans
    (cong (F.remQuot 10)
      (FP.cast-involutive (NP.*-comm 10 (10 ^ m))
        (NP.*-comm (10 ^ m) 10) (F.combine w d)))
    (FP.remQuot-combine w d)

inSplit : ∀ m → Word (suc m) → Digit × Word m
inSplit m = F.remQuot (10 ^ m)

inJoin : ∀ m → Digit × Word m → Word (suc m)
inJoin m (d , w) = F.combine d w

inJoinSplit : ∀ m (e : Word (suc m)) → inJoin m (inSplit m e) ≡ e
inJoinSplit m = FP.combine-remQuot (10 ^ m)

inSplitJoin : ∀ m (p : Digit × Word m) → inSplit m (inJoin m p) ≡ p
inSplitJoin m (d , w) = FP.remQuot-combine d w

source target : ∀ m → Word (suc m) → Word m
source m e = proj₁ (outSplit m e)
target m e = proj₂ (inSplit m e)

sourceOfAppend : ∀ m (w : Word m) (d : Digit) →
  source m (outJoin m (w , d)) ≡ w
sourceOfAppend m w d = cong proj₁ (outSplitJoin m (w , d))

targetOfPrepend : ∀ m (d : Digit) (w : Word m) →
  target m (inJoin m (d , w)) ≡ w
targetOfPrepend m d w = cong proj₂ (inSplitJoin m (d , w))

outBijection : ∀ m → Uniform.ExplicitBijection (Word (suc m)) (Word m × Digit)
outBijection m = record
  { to = outSplit m ; from = outJoin m
  ; fromTo = outJoinSplit m ; toFrom = outSplitJoin m }

inBijection : ∀ m → Uniform.ExplicitBijection (Word (suc m)) (Digit × Word m)
inBijection m = record
  { to = inSplit m ; from = inJoin m
  ; fromTo = inJoinSplit m ; toFrom = inSplitJoin m }

-- Uniform reference mass, NOT the empirical mass of the pi orbit.
referenceOutgoing : ∀ m → Uniform.UniformNatMass (Word m × Digit)
referenceOutgoing m = Uniform.transportUnitMass (outBijection m)

referenceIncoming : ∀ m → Uniform.UniformNatMass (Digit × Word m)
referenceIncoming m = Uniform.transportUnitMass (inBijection m)

-- Actual arithmetic CRT forward map, not mixed-radix quotient coordinates.
valuationReadout : ∀ m → Word m → CRT.ProductResidue25 m
valuationReadout = CRT.canonicalCRTForward

-- Reuse the existing stage socket; do not claim a canonical inhabitant
-- of the all-depth arithmetic CRT system has been found.
valuationBijection : ∀ m → CRT.CRTStage m →
  Uniform.ExplicitBijection (Word m) (CRT.ProductResidue25 m)
valuationBijection m stage = record
  { to = CRT.crtForward stage
  ; from = CRT.crtBackward stage
  ; fromTo = CRT.crtBackwardForward stage
  ; toFrom = CRT.crtForwardBackward stage }

valuationReopens : ∀ m (stage : CRT.CRTStage m) (w : Word m) →
  CRT.crtBackward stage (valuationReadout m w) ≡ w
valuationReopens m stage w =
  trans (cong (CRT.crtBackward stage) (sym (CRT.crtForwardIsCanonicalResidues stage w)))
    (CRT.crtBackwardForward stage w)

-- Denominator-free signed mass refinement on a 2^m x 5^m CRT fibre.
-- This is the SAME refinement theorem as the decimal hierarchy,
-- generalized to an arbitrary child count multiplier.
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)

jointBalance : ∀ A B row cell N →
  A * B * cell + (N + A * row) ≡
    (A * row + A * (B * cell)) + N
jointBalance A B row cell N =
  solve 5 (λ a b r c n →
    a :* b :* c :+ (n :+ a :* r)
    := (a :* r :+ a :* (b :* c)) :+ n)
    refl A B row cell N

-- Counterexample: exact uniform 2- and 5-residue marginals
-- but not uniform joint decimal occupancy. This is a signed
-- 2x2 rectangle perturbation of one count in every decimal cell.
biased : Nat → Nat
biased 0 = 2
biased 1 = 2
biased 5 = 0
biased 6 = 0
biased _ = 1

marginalMass : Nat → Nat → Nat
marginalMass modulus w =
  Normal.sum 10 (λ d → biased d * Normal.indicator (Normal.remainder modulus d) w)

binary0 : marginalMass 2 0 ≡ 5
binary0 = refl
binary1 : marginalMass 2 1 ≡ 5
binary1 = refl
five0 : marginalMass 5 0 ≡ 2
five0 = refl
five1 : marginalMass 5 1 ≡ 2
five1 = refl
five2 : marginalMass 5 2 ≡ 2
five2 = refl
five3 : marginalMass 5 3 ≡ 2
five3 = refl
five4 : marginalMass 5 4 ≡ 2
five4 = refl

jointBiased : biased 0 ≡ 2
jointBiased = refl

module DASHI.Foundations.Paper9FiniteEndpointAdmissionExact where

-- Finite proof-producing readout, not the production GMP algorithm.
-- The original checked source and Bishop bucket are the authorities.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Relation.Nullary using (yes; no)
import Data.Integer as I
import Data.Rational.Unnormalised as Q
import DASHI.Foundations.BishopChudnovskyAdaptiveDyadicWindowExact as A
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as C
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as Normal
import DASHI.Foundations.Paper9CompactTraceSourceEndpointExact as E

window : Nat → Nat → CH.PositiveSum → CH.PositiveSum → CH.Interval
window sp r x y = C.Receipt.G.receiptWindow sp r (A.lowBackend x y) (A.highBackend x y)

record Accepted (j floor : Nat) : Set where
  constructor accepted
  field bucket : Normal.Floor.Bucket (Normal.decimalScale j) (I.+ floor)

-- The strict comparisons are decidable finite rational inequalities.
-- Exact coordinate checks and literal byte admission precede them.
checkEndpoint : ∀ n b sp r (p : E.Prefix (suc n)) x y j floor →
  Maybe (Accepted j floor)
checkEndpoint n b sp r p x y j floor
  with E.coordinateCheck (E.value p) x | E.coordinateCheck (E.nextValue p) y
     | A.scale b ≟ suc sp | r * r ≤? A.target b | A.target b <? suc r * suc r
     | Q._<?_ Q.0ℚᵘ (Normal.decimalScale j)
     | C.receiptPrefix sp r x y j ≟ floor
     | Q._≤?_ (Q._/_ (I.+ (C.receiptPrefix sp r x y j)) 1)
         (Normal.decimalScale j Q.* CH.lower (window sp r x y))
     | Q._<?_ (Normal.decimalScale j Q.* CH.upper (window sp r x y))
         (Q._/_ (I._+_ (I.+ (C.receiptPrefix sp r x y j)) (I.+ 1)) 1)
... | just cx | just cy | yes se | yes lo | yes hi | yes pos | yes eq | yes dl | yes du =
  just (accepted (subst (λ k → Normal.Floor.Bucket (Normal.decimalScale j) (I.+ k)) eq
    (E.certifiedBucket n b sp r p x y j cx cy se lo hi pos dl du)))
... | _ | _ | _ | _ | _ | _ | _ | _ | _ = nothing

admit : ∀ n b sp r bytes x y j floor → Maybe (Accepted j floor)
admit n b sp r bytes x y j floor with E.admitPrefix (suc n) bytes
... | nothing = nothing
... | just p = checkEndpoint n b sp r p x y j floor

-- This mathematical checker recomputes the finite quotient; the native
-- shared-residual path must refine these same strict comparisons.
-- It is not an execution-time prescription to rerun the Agda model.

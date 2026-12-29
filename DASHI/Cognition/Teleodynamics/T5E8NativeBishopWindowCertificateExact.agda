module DASHI.Cognition.Teleodynamics.T5E8NativeBishopWindowCertificateExact where

-- Johl Brown / DASHI, ChatGPT-assisted. Literal Elser--Sloane
-- Table-I projector and doubled E8 roots, with classical Farkas
-- soundness. Consume the existing native quadratic/order/Horner guard.
-- The root order is the literal T5E8WindowQuadraticCertificate.lean
-- inventory and executable receiver, not a new geometry. Kernel pending.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Rational.Unnormalised as U using (0ℚᵘ; 1ℚᵘ; _/_)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Nullary using (¬_)
import Data.Fin.Base as Fin
import Data.Vec.Base as V
import Real as R
import RealProperties as RP
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopQuadraticGuardReadExact as Q
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopPolynomialGuardExact as G
open R using (ℝ; _≃_; _≤_; _<_; _+_; _-_; _*_; 0ℝ; 1ℝ)

I : Set
I = Fin.Fin 8

Root : Set
Root = Fin.Fin 240

rootTable : V.Vec (V.Vec ℤ 8) 240
rootTable = (((-[1+ 1 ]) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((-[1+ 1 ]) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 2) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 2) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((-[1+ 1 ]) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 2) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 2) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ V.[]) V.∷ ((-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ V.[]) V.∷ ((-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ V.[]) V.∷ ((-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ V.[]) V.∷ ((+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ V.[]) V.∷ ((+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ V.[]) V.∷ ((+ 0) V.∷ (-[1+ 1 ]) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 2) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 2) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ V.[]) V.∷ ((+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 2) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 2) V.∷ (+ 0) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 0) V.∷ (+ 2) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 0) V.∷ (+ 2) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (-[1+ 1 ]) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (-[1+ 1 ]) V.∷ (+ 2) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (-[1+ 1 ]) V.∷ V.[]) V.∷ ((+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 0) V.∷ (+ 2) V.∷ (+ 2) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (-[1+ 0 ]) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((+ 1) V.∷ (+ 1) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ ((-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ (-[1+ 0 ]) V.∷ V.[]) V.∷ V.[])

rootQ : Root → I → Q.Q5
rootQ r i = Q.rat (V.lookup (V.lookup rootTable r) i / 1)

projectTable : V.Vec (V.Vec Q.Q5 8) 8
projectTable = (((Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ V.[]) V.∷ ((Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 1) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 1) / 10)) V.∷ V.[]) V.∷ ((Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 1) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 1) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ V.[]) V.∷ ((Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 1) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 1) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ V.[]) V.∷ ((Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 1) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 1) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ V.[]) V.∷ ((Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 1) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ V.[]) V.∷ ((Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 1) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ V.[]) V.∷ ((Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 1) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 0) / 2) ((+ 0) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 10)) V.∷ V.[]) V.∷ V.[])

projectQ : I → I → Q.Q5
projectQ i j = V.lookup (V.lookup projectTable i) j

-- Exact rational setoid equality is used, not equality of unreduced
-- denominator encodings.
record EqQ (x y : Q.Q5) : Set where
  constructor eqQ
  field
    reEq : Q.a x U.≃ Q.a y
    imEq : Q.b x U.≃ Q.b y

readEq : ∀ {x y} → EqQ x y → Q.read x ≃ Q.read y
readEq (eqQ a b) = RP.+-cong (RP.⋆-cong a) (RP.*-cong (RP.⋆-cong b) RP.≃-refl)

Poly : Set
Poly = List Q.Q5

data EqP : Poly → Poly → Set where
  nil : EqP [] []
  cons : ∀ {a b p q} → EqQ a b → EqP p q → EqP (a ∷ p) (b ∷ q)

readP : Poly → List ℝ
readP [] = []
readP (a ∷ p) = Q.read a ∷ readP p

evalP : ℝ → Poly → ℝ
evalP t p = G.horner t (readP p)

evalEq : ∀ t {p q} → EqP p q → evalP t p ≃ evalP t q
evalEq t nil = RP.≃-refl
evalEq t (cons h hs) = RP.+-cong (readEq h) (RP.*-cong RP.≃-refl (evalEq t hs))

zeroQ fourQ : Q.Q5
zeroQ = Q.rat 0ℚᵘ
fourQ = Q.rat (+ 4 / 1)

addP : Poly → Poly → Poly
addP [] q = q
addP (a ∷ p) [] = a ∷ p
addP (a ∷ p) (b ∷ q) = Q.add a b ∷ addP p q

scaleP : Q.Q5 → Poly → Poly
scaleP a [] = []
scaleP a (b ∷ p) = Q.mul a b ∷ scaleP a p

evalAdd : ∀ t p q → evalP t (addP p q) ≃ evalP t p + evalP t q
evalAdd t [] q = RP.≃-symm (RP.+-identityˡ (evalP t q))
evalAdd t (a ∷ p) [] = RP.≃-symm (RP.+-identityʳ (evalP t (a ∷ p)))
evalAdd t (a ∷ p) (b ∷ q) =
  RP.≃-trans (RP.+-cong (Q.readAdd a b) (RP.*-cong RP.≃-refl (evalAdd t p q)))
    (let open RP.ℝ-Solver in
      solve 5 (λ a b t x y → (a ⊕ b) ⊕ (t ⊗ (x ⊕ y)) ⊜ (a ⊕ (t ⊗ x)) ⊕ (b ⊕ (t ⊗ y)))
        RP.≃-refl (Q.read a) (Q.read b) t (evalP t p) (evalP t q))

evalScale : ∀ t a p → evalP t (scaleP a p) ≃ Q.read a * evalP t p
evalScale t a [] = RP.≃-symm (RP.*-zeroʳ (Q.read a))
evalScale t a (b ∷ p) =
  RP.≃-trans (RP.+-cong (Q.readMul a b) (RP.*-cong RP.≃-refl (evalScale t a p)))
    (let open RP.ℝ-Solver in
      solve 4 (λ a b t x → (a ⊗ b) ⊕ (t ⊗ (a ⊗ x)) ⊜ a ⊗ (b ⊕ (t ⊗ x)))
        RP.≃-refl (Q.read a) (Q.read b) t (evalP t p))

evalConst : ∀ t a → evalP t (a ∷ []) ≃ Q.read a
evalConst t a = RP.≃-trans (RP.+-cong RP.≃-refl (RP.*-zeroʳ t)) (RP.+-identityʳ (Q.read a))

sumR : ∀ n → (Fin.Fin n → ℝ) → ℝ
sumR zero f = 0ℝ
sumR (suc n) f = f Fin.zero + sumR n (λ i → f (Fin.suc i))

sumCong : ∀ n {f g : Fin.Fin n → ℝ} → (∀ i → f i ≃ g i) → sumR n f ≃ sumR n g
sumCong zero eq = RP.≃-refl
sumCong (suc n) eq = RP.+-cong (eq Fin.zero) (sumCong n (λ i → eq (Fin.suc i)))

sumMono : ∀ n {f g : Fin.Fin n → ℝ} → (∀ i → f i ≤ g i) → sumR n f ≤ sumR n g
sumMono zero eq = RP.≤-refl
sumMono (suc n) eq = RP.+-mono-≤ (eq Fin.zero) (sumMono n (λ i → eq (Fin.suc i)))

sumAdd : ∀ n (f g : Fin.Fin n → ℝ) → sumR n (λ i → f i + g i) ≃ sumR n f + sumR n g
sumAdd zero f g = RP.≃-symm (RP.+-identityˡ 0ℝ)
sumAdd (suc n) f g =
  RP.≃-trans (RP.+-cong RP.≃-refl (sumAdd n (λ i → f (Fin.suc i)) (λ i → g (Fin.suc i))))
    (let open RP.ℝ-Solver in solve 4 (λ a b c d → (a ⊕ b) ⊕ (c ⊕ d) ⊜ (a ⊕ c) ⊕ (b ⊕ d))
      RP.≃-refl (f Fin.zero) (g Fin.zero) (sumR n (λ i → f (Fin.suc i))) (sumR n (λ i → g (Fin.suc i))))

sumMul : ∀ n a (f : Fin.Fin n → ℝ) → a * sumR n f ≃ sumR n (λ i → a * f i)
sumMul zero a f = RP.*-zeroʳ a
sumMul (suc n) a f =
  RP.≃-trans
    (let open RP.ℝ-Solver in solve 3 (λ a b c → a ⊗ (b ⊕ c) ⊜ (a ⊗ b) ⊕ (a ⊗ c))
      RP.≃-refl a (f Fin.zero) (sumR n (λ i → f (Fin.suc i))))
    (RP.+-cong RP.≃-refl (sumMul n a (λ i → f (Fin.suc i))))

sumZero : ∀ n → sumR n (λ _ → 0ℝ) ≃ 0ℝ
sumZero zero = RP.≃-refl
sumZero (suc n) = RP.≃-trans (RP.+-cong RP.≃-refl (sumZero n)) (RP.+-identityˡ 0ℝ)

sumSwap : ∀ n m (f : Fin.Fin n → Fin.Fin m → ℝ) →
  sumR n (λ i → sumR m (f i)) ≃ sumR m (λ j → sumR n (λ i → f i j))
sumSwap zero m f = RP.≃-symm (sumZero m)
sumSwap (suc n) m f =
  RP.≃-trans (RP.+-cong RP.≃-refl (sumSwap n m (λ i → f (Fin.suc i))))
    (RP.≃-symm (sumAdd m (f Fin.zero) (λ j → sumR n (λ i → f (Fin.suc i) j))))

sumP : ∀ n → (Fin.Fin n → Poly) → Poly
sumP zero f = []
sumP (suc n) f = addP (f Fin.zero) (sumP n (λ i → f (Fin.suc i)))

evalSum : ∀ t n f → evalP t (sumP n f) ≃ sumR n (λ i → evalP t (f i))
evalSum t zero f = RP.≃-refl
evalSum t (suc n) f =
  RP.≃-trans (evalAdd t (f Fin.zero) (sumP n (λ i → f (Fin.suc i))))
    (RP.+-cong RP.≃-refl (evalSum t n (λ i → f (Fin.suc i))))

sumQ : ∀ n → (Fin.Fin n → Q.Q5) → Q.Q5
sumQ zero f = zeroQ
sumQ (suc n) f = Q.add (f Fin.zero) (sumQ n (λ i → f (Fin.suc i)))

readSum : ∀ n f → Q.read (sumQ n f) ≃ sumR n (λ i → Q.read (f i))
readSum zero f = Q.readRat 0ℚᵘ
readSum (suc n) f = RP.≃-trans (Q.readAdd (f Fin.zero) (sumQ n (λ i → f (Fin.suc i))))
  (RP.+-cong RP.≃-refl (readSum n (λ i → f (Fin.suc i))))

VecR : Set
VecR = I → ℝ

VecP : Set
VecP = I → Poly

VecQ : Set
VecQ = I → Q.Q5

evalV : ℝ → VecP → VecR
evalV t u i = evalP t (u i)

dot : VecR → VecR → ℝ
dot a b = sumR 8 (λ i → a i * b i)

dotP : VecQ → VecP → Poly
dotP a u = sumP 8 (λ i → scaleP (a i) (u i))

evalDot : ∀ t a u → evalP t (dotP a u) ≃ dot (λ i → Q.read (a i)) (evalV t u)
evalDot t a u = RP.≃-trans (evalSum t 8 (λ i → scaleP (a i) (u i)))
  (sumCong 8 (λ i → evalScale t (a i) (u i)))

project : VecR → VecR
project u i = dot (λ j → Q.read (projectQ i j)) u

projectP : VecP → VecP
projectP u i = dotP (projectQ i) u

evalProject : ∀ t u i → evalP t (projectP u i) ≃ project (evalV t u) i
evalProject t u i = evalDot t (projectQ i) u

four : ℝ
four = R._⋆ (+ 4 / 1)

slackP : VecP → Root → Poly
slackP u r = addP (fourQ ∷ []) (scaleP (Q.rat (-[1+ 0 ] / 1)) (dotP (rootQ r) u))

slackRead : ∀ t u r → evalP t (slackP u r) ≃ four - dot (λ i → Q.read (rootQ r i)) (evalV t u)
slackRead t u r =
  RP.≃-trans (evalAdd t (fourQ ∷ []) (scaleP (Q.rat (-[1+ 0 ] / 1)) (dotP (rootQ r) u)))
    (RP.≃-trans
      (RP.+-cong (RP.≃-trans (evalConst t fourQ) (Q.readRat (+ 4 / 1)))
        (RP.≃-trans (evalScale t (Q.rat (-[1+ 0 ] / 1)) (dotP (rootQ r) u))
          (RP.*-cong (Q.readRat (-[1+ 0 ] / 1)) (evalDot t (rootQ r) u))))
      (let open RP.ℝ-Solver in solve 2 (λ a b → a ⊕ (Κ (-[1+ 0 ] / 1) ⊗ b) ⊜ a ⊖ b)
        RP.≃-refl four (dot (λ i → Q.read (rootQ r i)) (evalV t u))))

zeroPrefixQ : Nat → Poly → Poly
zeroPrefixQ zero p = p
zeroPrefixQ (suc n) p = zeroQ ∷ zeroPrefixQ n p

tailQ : List Q.AbsRow → Poly
tailQ [] = []
tailQ (r ∷ rs) = Q.value r ∷ tailQ rs

tailReadback : ∀ t rs → evalP t (tailQ rs) ≃ G.horner t (Q.tailRead rs)
tailReadback t [] = RP.≃-refl
tailReadback t (r ∷ rs) = RP.+-cong RP.≃-refl (RP.*-cong RP.≃-refl (tailReadback t rs))

prefixRead : ∀ t k a rs → evalP t (zeroPrefixQ k (a ∷ tailQ rs)) ≃
  G.horner t (G.zeroPrefix k (Q.read a ∷ Q.tailRead rs))
prefixRead t zero a rs = RP.+-cong RP.≃-refl (RP.*-cong RP.≃-refl (tailReadback t rs))
prefixRead t (suc k) a rs = RP.+-cong (Q.readRat 0ℚᵘ) (RP.*-cong RP.≃-refl (prefixRead t k a rs))

record Guard (ε : Q.Q5) (p : Poly) : Set where
  constructor guard
  field
    leadingDegree : Nat
    leading : Q.Q5
    tail : List Q.AbsRow
    match : EqP p (zeroPrefixQ leadingDegree (leading ∷ tailQ tail))
    positive : Q.Positive leading
    paid : Q.Nonnegative (Q.sub (Q.mul (Q.rat (+ 1 / 2)) leading) (Q.mul ε (Q.tailBudget tail)))
open Guard public

guardSound : ∀ {ε p} t → Guard ε p → 0ℝ < t → t ≤ Q.read ε →
  Q.Nonnegative (Q.sub (Q.rat 1ℚᵘ) ε) → 0ℝ < evalP t p
guardSound {ε} t g tp te es =
  RP.<-respʳ-≃ (RP.≃-symm (RP.≃-trans (evalEq t (match g))
    (prefixRead t (leadingDegree g) (leading g) (tail g))))
    (Q.encodedGuard (leadingDegree g) (leading g) (tail g) ε t (positive g) tp te es (paid g))

-- Actual source window; the finite root inventory is separately proved
-- exhaustive in the original Lean owner. No membership oracle.
Window : VecR → Set
Window y = Σ VecR (λ u → (∀ i → project u i ≃ y i) ×
  (∀ r → dot (λ i → Q.read (rootQ r i)) u ≤ four))

StrictWindow : VecR → Set
StrictWindow y = Σ VecR (λ u → (∀ i → project u i ≃ y i) ×
  (∀ r → 0ℝ < four - dot (λ i → Q.read (rootQ r i)) u))

record Primal (ε : Q.Q5) (y : VecP) : Set where
  constructor primal
  field
    lift : VecP
    projected : ∀ i → EqP (projectP lift i) (y i)
    slacks : ∀ r → Guard ε (slackP lift r)

primalSound : ∀ {ε y} → Primal ε y → ∀ t → 0ℝ < t → t ≤ Q.read ε →
  Q.Nonnegative (Q.sub (Q.rat 1ℚᵘ) ε) → StrictWindow (evalV t y)
primalSound c t tp te es = evalV t (Primal.lift c) ,
  ((λ i → RP.≃-trans (RP.≃-symm (evalProject t (Primal.lift c) i)) (evalEq t (Primal.projected c i))) ,
   (λ r → RP.<-respʳ-≃ (slackRead t (Primal.lift c) r) (guardSound t (Primal.slacks c r) tp te es)))

normalQ : ∀ n → (Fin.Fin n → Root) → (Fin.Fin n → Q.Q5) → VecQ
normalQ n r w i = sumQ n (λ j → Q.mul (w j) (rootQ (r j) i))

massQ : ∀ n → (Fin.Fin n → Q.Q5) → Q.Q5
massQ = sumQ

normalRead : ∀ n r w i → Q.read (normalQ n r w i) ≃
  sumR n (λ j → Q.read (w j) * Q.read (rootQ (r j) i))
normalRead n r w i = RP.≃-trans (readSum n (λ j → Q.mul (w j) (rootQ (r j) i)))
  (sumCong n (λ j → Q.readMul (w j) (rootQ (r j) i)))

-- Row fixedness is checked literally on the supplied sparse normal.
rowQ : VecQ → I → Q.Q5
rowQ n j = sumQ 8 (λ i → Q.mul (n i) (projectQ i j))

rowRead : ∀ n j → Q.read (rowQ n j) ≃ sumR 8 (λ i → Q.read (n i) * Q.read (projectQ i j))
rowRead n j = RP.≃-trans (readSum 8 (λ i → Q.mul (n i) (projectQ i j)))
  (sumCong 8 (λ i → Q.readMul (n i) (projectQ i j)))

dotProject : ∀ n u → (∀ j → EqQ (rowQ n j) (n j)) →
  dot (λ i → Q.read (n i)) (project u) ≃ dot (λ i → Q.read (n i)) u
dotProject n u fixed =
  RP.≃-trans (sumCong 8 (λ i → sumMul 8 (Q.read (n i)) (λ j → Q.read (projectQ i j) * u j)))
    (RP.≃-trans
      (sumCong 8 (λ i → sumCong 8 (λ j → RP.≃-symm (RP.*-assoc (Q.read (n i)) (Q.read (projectQ i j)) (u j)))))
      (RP.≃-trans (sumSwap 8 8 (λ i j → (Q.read (n i) * Q.read (projectQ i j)) * u j))
        (sumCong 8 (λ j →
          RP.≃-trans (sumCong 8 (λ i → RP.*-comm (Q.read (n i) * Q.read (projectQ i j)) (u j)))
            (RP.≃-trans (RP.≃-symm (sumMul 8 (u j) (λ i → Q.read (n i) * Q.read (projectQ i j))))
              (RP.≃-trans (RP.*-comm (u j) (sumR 8 (λ i → Q.read (n i) * Q.read (projectQ i j))))
                (RP.*-cong (RP.≃-trans (RP.≃-symm (rowRead n j)) (readEq (fixed j))) RP.≃-refl)))))))

dotWeighted : ∀ n r w u → dot (λ i → Q.read (normalQ n r w i)) u ≃
  sumR n (λ j → Q.read (w j) * dot (λ i → Q.read (rootQ (r j) i)) u)
dotWeighted n r w u =
  RP.≃-trans (sumCong 8 (λ i → RP.*-cong (normalRead n r w i) RP.≃-refl))
    (RP.≃-trans
      (sumCong 8 (λ i → RP.≃-trans
        (RP.*-comm (sumR n (λ j → Q.read (w j) * Q.read (rootQ (r j) i))) (u i))
        (RP.≃-trans (sumMul n (u i) (λ j → Q.read (w j) * Q.read (rootQ (r j) i)))
          (sumCong n (λ j → let open RP.ℝ-Solver in solve 3
            (λ u w r → u ⊗ (w ⊗ r) ⊜ w ⊗ (r ⊗ u)) RP.≃-refl (u i) (Q.read (w j)) (Q.read (rootQ (r j) i)))))))
      (RP.≃-trans (sumSwap 8 n (λ i j → Q.read (w j) * (Q.read (rootQ (r j) i) * u i)))
        (sumCong n (λ j → RP.≃-symm (sumMul 8 (Q.read (w j)) (λ i → Q.read (rootQ (r j) i) * u i))))))

weightedBound : ∀ n r w u → (∀ j → Q.Nonnegative (w j)) →
  (∀ r → dot (λ i → Q.read (rootQ r i)) u ≤ four) →
  dot (λ i → Q.read (normalQ n r w i)) u ≤ four * Q.read (massQ n w)
weightedBound n r w u nonneg cell =
  RP.≤-respˡ-≃ (RP.≃-symm (dotWeighted n r w u))
    (RP.≤-respʳ-≃
      (RP.≃-trans (sumCong n (λ j → RP.*-comm (Q.read (w j)) four))
        (RP.≃-trans (RP.≃-symm (sumMul n four (λ j → Q.read (w j))))
          (RP.*-cong RP.≃-refl (RP.≃-symm (readSum n w)))))
      (sumMono n (λ j → RP.*-monoˡ-≤-nonNeg (cell (r j)) (RP.0≤x⇒nonNegx (Q.nonnegativeRead (nonneg j))))))

gapP : ∀ n → (Fin.Fin n → Root) → (Fin.Fin n → Q.Q5) → VecP → Poly
gapP n r w y = addP (dotP (normalQ n r w) y) (Q.neg (Q.mul fourQ (massQ n w)) ∷ [])

gapRead : ∀ t n r w y → evalP t (gapP n r w y) ≃
  dot (λ i → Q.read (normalQ n r w i)) (evalV t y) - four * Q.read (massQ n w)
gapRead t n r w y = RP.≃-trans
  (evalAdd t (dotP (normalQ n r w) y) (Q.neg (Q.mul fourQ (massQ n w)) ∷ []))
  (RP.+-cong (evalDot t (normalQ n r w) y)
    (RP.≃-trans (evalConst t (Q.neg (Q.mul fourQ (massQ n w))))
      (RP.≃-trans (Q.readNeg (Q.mul fourQ (massQ n w)))
        (RP.-‿cong (RP.≃-trans (Q.readMul fourQ (massQ n w))
          (RP.*-cong (Q.readRat (+ 4 / 1)) RP.≃-refl))))))

record Dual (ε : Q.Q5) (y : VecP) : Set where
  constructor dual
  field
    count : Nat
    roots : Fin.Fin count → Root
    weights : Fin.Fin count → Q.Q5
    nonnegative : ∀ j → Q.Nonnegative (weights j)
    fixed : ∀ j → EqQ (rowQ (normalQ count roots weights) j) (normalQ count roots weights j)
    separated : Guard ε (gapP count roots weights y)

dualSound : ∀ {ε y} → Dual ε y → ∀ t → 0ℝ < t → t ≤ Q.read ε →
  Q.Nonnegative (Q.sub (Q.rat 1ℚᵘ) ε) → ¬ Window (evalV t y)
dualSound {y = y} c t tp te es (u , projected , cell) =
  let
    n = Dual.count c
    r = Dual.roots c
    w = Dual.weights c
    normal = normalQ n r w
    equality : dot (λ i → Q.read (normal i)) (evalV t y) ≃ dot (λ i → Q.read (normal i)) u
    equality = RP.≃-trans (sumCong 8 (λ i → RP.*-cong RP.≃-refl (RP.≃-symm (projected i))))
      (dotProject normal u (Dual.fixed c))
    bound = RP.≤-respˡ-≃ (RP.≃-symm equality) (weightedBound n r w u (Dual.nonnegative c) cell)
    gapPositive = RP.<-respʳ-≃ (gapRead t n r w y) (guardSound t (Dual.separated c) tp te es)
    gapNonpositive : dot (λ i → Q.read (normal i)) (evalV t y) - four * Q.read (massQ n w) ≤ 0ℝ
    gapNonpositive = RP.≤-respʳ-≃ (RP.+-inverseʳ (four * Q.read (massQ n w)))
      (RP.+-monoˡ-≤ (R.-_ (four * Q.read (massQ n w))) bound)
  in RP.<-irrefl RP.≃-refl (RP.<-≤-trans gapPositive gapNonpositive)

-- Same original shift, coefficients zero through degree five except
-- the four literal internal columns. No arbitrary y(t) substituted.
shifted : VecQ → VecP
shifted y i = y i ∷ projectQ i Fin.zero ∷ projectQ i (Fin.suc Fin.zero) ∷
  projectQ i (Fin.suc (Fin.suc Fin.zero)) ∷ projectQ i (Fin.suc (Fin.suc (Fin.suc Fin.zero))) ∷ zeroQ ∷ []

data Decision (ε : Q.Q5) (y : VecQ) : Set where
  inside : Primal ε (shifted y) → Decision ε y
  outside : Dual ε (shifted y) → Decision ε y

data Meaning (y : VecR) : Set where
  admitted : StrictWindow y → Meaning y
  excluded : ¬ Window y → Meaning y

decisionSound : ∀ {ε y} → Decision ε y → ∀ t → 0ℝ < t → t ≤ Q.read ε →
  Q.Nonnegative (Q.sub (Q.rat 1ℚᵘ) ε) → Meaning (evalV t (shifted y))
decisionSound (inside p) t tp te es = admitted (primalSound p t tp te es)
decisionSound (outside p) t tp te es = excluded (dualSound p t tp te es)

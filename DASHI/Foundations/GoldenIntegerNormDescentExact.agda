module DASHI.Foundations.GoldenIntegerNormDescentExact where

-- Exact arithmetic obstruction for the original Z[phi] coefficients.
-- No new real-number carrier, prime-factorization premise, irrationality
-- postulate, or finite bound on integer magnitudes.
-- If a²+ab=b² with a,b>0 then b>a and (b-a,a) solves the same equation,
-- strictly decreasing the second natural coordinate.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat using (_<_; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Induction using (Acc; acc; <-wellFounded)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Nat.Tactic.RingSolver using (solve)
import Data.Integer as Z
import Data.Integer.Properties as ZP
import Data.Integer.Tactic.RingSolver as IntRS
import Tactic.RingSolver.NonReflective as NR
import DASHI.Foundations.IcosahedralSO3RestrictionJ0To35Exact as G
import DASHI.Foundations.GoldenIcosahedralAxisActionExact as A
module I = NR IntRS.ring
open I using (Κ; _⊕_; _⊗_; _⊝_; ⊝_)

data Compare (a b : Nat) : Set where
  below : (k : Nat) → b ≡ a + suc k → Compare a b
  aboveOrEqual : (k : Nat) → a ≡ b + k → Compare a b

compare : (a b : Nat) → Compare a b
compare zero zero = aboveOrEqual zero refl
compare zero (suc b) = below b refl
compare (suc a) zero = aboveOrEqual (suc a) refl
compare (suc a) (suc b) with compare a b
... | below k eq = below k (cong suc eq)
... | aboveOrEqual k eq = aboveOrEqual k (cong suc eq)

sucInjective : ∀ {a b : Nat} → suc a ≡ suc b → a ≡ b
sucInjective refl = refl

cancel : (k a b : Nat) → k + a ≡ k + b → a ≡ b
cancel zero a b eq = eq
cancel (suc k) a b eq = cancel k a b (sucInjective eq)

prefixZero : (k a : Nat) → k + a ≡ k → a ≡ zero
prefixZero k a eq = cancel k a zero (trans eq (sym (NP.+-identityʳ k)))

positiveSquareSum : (b k : Nat) →
  (suc b * suc b) + (3 * suc b * k + k * k) ≡ zero → ⊥
positiveSquareSum b k ()

aboveImpossible : (b k : Nat) →
  (suc b + k) * (suc b + k) + (suc b + k) * suc b ≡ suc b * suc b → ⊥
aboveImpossible b k eq =
  positiveSquareSum b k
    (prefixZero (suc b * suc b) _ (trans (sym (expand (suc b) k)) eq))
  where
    expand : (v k : Nat) →
      (v + k) * (v + k) + (v + k) * v ≡ v * v + (v * v + (3 * v * k + k * k))
    expand v k = solve (v ∷ k ∷ [])

rotate : (a c : Nat) →
  a * a + a * (a + c) ≡ (a + c) * (a + c) →
  c * c + c * a ≡ a * a
rotate a c eq = cancel (a * a + a * c) _ _
  (trans (sym (right a c)) (trans (sym eq) (left a c)))
  where
    left : (a c : Nat) →
      a * a + a * (a + c) ≡ (a * a + a * c) + a * a
    left a c = solve (a ∷ c ∷ [])
    right : (a c : Nat) →
      (a + c) * (a + c) ≡ (a * a + a * c) + (c * c + c * a)
    right a c = solve (a ∷ c ∷ [])

strictBelow : (a b k : Nat) → b ≡ a + suc k → a < b
strictBelow a b k eq =
  transport (trans eq (NP.+-suc a k))
  where
    transport : b ≡ suc (a + k) → a < b
    transport refl = s≤s (NP.m≤m+n a k)

naturalZeroAcc : (a b : Nat) → Acc _<_ b →
  a * a + a * b ≡ b * b → (a ≡ zero) × (b ≡ zero)
naturalZeroAcc zero zero access eq = refl , refl
naturalZeroAcc zero (suc b) access ()
naturalZeroAcc (suc a) zero access ()
naturalZeroAcc (suc a) (suc b) (acc wf) eq with compare (suc a) (suc b)
... | aboveOrEqual k e = ⊥-elim (aboveImpossible b k
  (replaceAbove e eq))
  where
    replaceAbove : ∀ {v : Nat} → suc a ≡ v →
      suc a * suc a + suc a * suc b ≡ suc b * suc b →
      v * v + v * suc b ≡ suc b * suc b
    replaceAbove refl q = q
... | below k e with naturalZeroAcc (suc k) (suc a)
  (wf (strictBelow (suc a) (suc b) k e))
  (rotate (suc a) (suc k) (replaceBelow e eq))
  where
    replaceBelow : ∀ {v : Nat} → suc b ≡ v →
      suc a * suc a + suc a * suc b ≡ suc b * suc b →
      suc a * suc a + suc a * v ≡ v * v
    replaceBelow refl q = q
...   | () , _

naturalZero : (a b : Nat) →
  a * a + a * b ≡ b * b → (a ≡ zero) × (b ≡ zero)
naturalZero a b = naturalZeroAcc a b (<-wellFounded b)

norm : Z.ℤ → Z.ℤ → Z.ℤ
norm a b = (a Z.* a Z.+ a Z.* b) Z.- b Z.* b

normProduct : (a b : Z.ℤ) →
  A.mulP (G.phi-int a b) (A.conjugate (G.phi-int a b)) ≡ G.phi-int (norm a b) (Z.+ 0)
normProduct a b = cong₂ G.phi-int
  (I.solve 2 (λ a b → ((a ⊗ (a ⊕ b)) ⊕ (b ⊗ (⊝ b))
    , ((a ⊗ a) ⊕ (a ⊗ b)) ⊝ (b ⊗ b))) refl a b)
  (I.solve 2 (λ a b → (((a ⊗ (⊝ b)) ⊕ (b ⊗ (a ⊕ b))) ⊕
    (b ⊗ (⊝ b)), Κ (Z.+ 0))) refl a b)

clearNorm : (a b : Z.ℤ) → norm a b ≡ Z.+ 0 →
  a Z.* a Z.+ a Z.* b ≡ b Z.* b
clearNorm a b eq = trans
  (I.solve 2 (λ a b → (((a ⊗ a) ⊕ (a ⊗ b)),
    ((((a ⊗ a) ⊕ (a ⊗ b)) ⊝ (b ⊗ b)) ⊕ (b ⊗ b)))) refl a b)
  (trans (cong (λ x → x Z.+ b Z.* b) eq) (ZP.+-identityˡ (b Z.* b)))

positiveInjective : ∀ {a b : Nat} → Z.+ a ≡ Z.+ b → a ≡ b
positiveInjective refl = refl

positiveNormZero : (a b : Nat) → norm (Z.+ a) (Z.+ b) ≡ Z.+ 0 →
  (a ≡ zero) × (b ≡ zero)
positiveNormZero a b eq =
  naturalZero a b (positiveInjective (clearNorm (Z.+ a) (Z.+ b) eq))

negBoth : (a b : Z.ℤ) → norm (Z.- a) (Z.- b) ≡ norm a b
negBoth a b = I.solve 2 (λ a b →
  (((⊝ a) ⊗ (⊝ a)) ⊕ ((⊝ a) ⊗ (⊝ b)) ⊝
    ((⊝ b) ⊗ (⊝ b)),
   ((a ⊗ a) ⊕ (a ⊗ b)) ⊝ (b ⊗ b))) refl a b

turnLeft : (a b : Z.ℤ) → norm (Z.- b) a ≡ Z.- norm a b
turnLeft a b = I.solve 2 (λ a b →
  ((((⊝ b) ⊗ (⊝ b)) ⊕ ((⊝ b) ⊗ a)) ⊝ (a ⊗ a),
    ⊝ (((a ⊗ a) ⊕ (a ⊗ b)) ⊝ (b ⊗ b)))) refl a b

turnRight : (a b : Z.ℤ) → norm b (Z.- a) ≡ Z.- norm a b
turnRight a b = I.solve 2 (λ a b →
  (((b ⊗ b) ⊕ (b ⊗ (⊝ a))) ⊝ ((⊝ a) ⊗ (⊝ a)),
    ⊝ (((a ⊗ a) ⊕ (a ⊗ b)) ⊝ (b ⊗ b)))) refl a b

integerNormZero : (a b : Z.ℤ) → norm a b ≡ Z.+ 0 →
  (a ≡ Z.+ 0) × (b ≡ Z.+ 0)
integerNormZero (Z.+ a) (Z.+ b) eq with positiveNormZero a b eq
... | p , q = cong Z.+_ p , cong Z.+_ q
integerNormZero (Z.-[1+ a ]) (Z.-[1+ b ]) eq
  with positiveNormZero (suc a) (suc b) (trans (negBoth _ _) eq)
... | () , _
integerNormZero (Z.+ a) (Z.-[1+ b ]) eq
  with positiveNormZero (suc b) a (trans (turnLeft _ _) (cong Z.-_ eq))
... | () , _
integerNormZero (Z.-[1+ a ]) (Z.+ b) eq
  with positiveNormZero b (suc a) (trans (turnRight _ _) (cong Z.-_ eq))
... | _ , ()

-- Original coefficient ring norm is zero iff the original pair is zero.
-- A faithful integer real embedding and evalMul then make eval faithful:
-- eval(p)=0 implies eval(p*conjugate(p))=0 implies norm(p)=0.

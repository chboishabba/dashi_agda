module DASHI.Algebra.Quantum.ShorGeneralCyclotomicQuotientCongruenceExact where

-- Quotient relation with an explicit polynomial witness. This is a
-- native setoid-level weld for the actual Cut49 reduced-list operations.
-- It does NOT reflect relation equality to literal list equality, or
-- establish irreducibility, field inversion or primitive roots.
open import DASHI.Core.Prelude
import Data.Maybe.Base as Maybe
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as RP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; :-_; con; _:=_)
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicEvaluationExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicCanonicalCarrierExact

reflRing : ∀ a p → a ≡ a ⊕ p ⊗ 0ℚ
reflRing a p = solve 2 (λ a p → a := a :+ p :* con 0ℚ) refl a p

symRing : ∀ b p q → b ≡ (b ⊕ p ⊗ q) ⊕ p ⊗ (negR 1ℚ ⊗ q)
symRing b p q = solve 3 (λ b p q → b := (b :+ p :* q) :+ p :* (con (negR 1ℚ) :* q)) refl b p q

transRing : ∀ c p q s → (c ⊕ p ⊗ s) ⊕ p ⊗ q ≡ c ⊕ p ⊗ (q ⊕ s)
transRing c p q s = solve 4 (λ c p q s → (c :+ p :* s) :+ p :* q := c :+ p :* (q :+ s)) refl c p q s

plusRing : ∀ b d p q s → (b ⊕ p ⊗ q) ⊕ (d ⊕ p ⊗ s)
  ≡ (b ⊕ d) ⊕ p ⊗ (q ⊕ s)
plusRing b d p q s = solve 5 (λ b d p q s → (b :+ p :* q) :+ (d :+ p :* s) := (b :+ d) :+ p :* (q :+ s)) refl b d p q s

-- Use the unmodified second input c in the witness q*c + b*s.
-- This avoids multiplying two residual corrections separately.
productRing : ∀ b d p q s →
  (b ⊕ p ⊗ q) ⊗ (d ⊕ p ⊗ s) ≡
  b ⊗ d ⊕ p ⊗ (q ⊗ (d ⊕ p ⊗ s) ⊕ b ⊗ s)
productRing b d p q s = solve 5 (λ b d p q s → (b :+ p :* q) :* (d :+ p :* s) := b :* d :+ p :* (q :* (d :+ p :* s) :+ b :* s)) refl b d p q s

module Quotient (ps : Poly) where
  module C = ReducedMonic ps
  module V = VerifiedMonic ps
  p = C.p

  infix 4 _~_
  _~_ : Poly → Poly → Set
  a ~ b = Σ Poly (λ q → ∀ x →
    eval x a ≡ eval x b ⊕ eval x p ⊗ eval x q)

  fromEvaluation : ∀ a b → (∀ x → eval x a ≡ eval x b) → a ~ b
  fromEvaluation a b h = [] , λ x →
    trans (h x) (reflRing (eval x b) (eval x p))

  refl~ : ∀ a → a ~ a
  refl~ a = fromEvaluation a a (λ x → refl)

  sym~ : ∀ {a b} → a ~ b → b ~ a
  sym~ {a} {b} (q , h) = neg q , λ x →
    trans (symRing (eval x b) (eval x p) (eval x q))
      (cong₂ _⊕_ (sym (h x))
        (cong (eval x p ⊗_) (sym (evalScale x (negR 1ℚ) q))))

  trans~ : ∀ {a b c} → a ~ b → b ~ c → a ~ c
  trans~ {a} {b} {c} (q , h) (s , j) = add q s , λ x →
    trans (h x)
      (trans (cong (_⊕ eval x p ⊗ eval x q) (j x))
        (trans (transRing (eval x c) (eval x p) (eval x q) (eval x s))
          (cong (λ t → eval x c ⊕ eval x p ⊗ t) (sym (evalAdd x q s)))))

  add~ : ∀ {a b c d} → a ~ b → c ~ d → add a c ~ add b d
  add~ {a} {b} {c} {d} (q , h) (s , j) = add q s , λ x →
    trans (evalAdd x a c)
      (trans (cong₂ _⊕_ (h x) (j x))
        (trans (plusRing (eval x b) (eval x d) (eval x p) (eval x q) (eval x s))
          (cong₂ _⊕_ (sym (evalAdd x b d))
            (cong (eval x p ⊗_) (sym (evalAdd x q s))))))

  mul~ : ∀ {a b c d} → a ~ b → c ~ d → mul a c ~ mul b d
  mul~ {a} {b} {c} {d} (q , h) (s , j) =
    add (mul q c) (mul b s) , λ x →
      trans (evalMul x a c)
        (trans (cong₂ _⊗_ (h x) (j x))
          (trans (productRing (eval x b) (eval x d) (eval x p) (eval x q) (eval x s))
            (cong₂ _⊕_ (sym (evalMul x b d))
              (cong (eval x p ⊗_)
                (trans (cong₂ _⊕_
                  (cong (eval x q ⊗_) (sym (j x))) refl)
                  (trans (cong₂ _⊕_ (sym (evalMul x q c)) (sym (evalMul x b s)))
                    (sym (evalAdd x (mul q c) (mul b s)))))))))

  -- Every actual successful reduction returns a representative in the
  -- same relation class, with the actual quotient as its witness.
  reduction : ∀ a → a ~ C.coefficients (C.reduce a)
  reduction a with V.verified a
  ... | d , h , small , conserved =
    Division.quotient d , λ x →
      trans (sym (conserved x))
        (trans (RP.+-comm (eval x p ⊗ eval x (Division.quotient d))
          (eval x (Division.remainder d)))
          (cong (_⊕ eval x p ⊗ eval x (Division.quotient d)) (cong (eval x) same)))
    where
      computed : remainder p a ≡ Maybe.just (Division.remainder d)
      computed rewrite h = refl

      same : Division.remainder d ≡ C.coefficients (C.reduce a)
      same = C.justInjective (trans (sym computed) (C.reduceExact a))

  infix 4 _≋_
  _≋_ : C.Reduced → C.Reduced → Set
  a ≋ b = C.coefficients a ~ C.coefficients b

  reducedAdd~ : ∀ {a b c d} → a ≋ b → c ≋ d →
    C.addR a c ≋ C.addR b d
  reducedAdd~ {a} {b} {c} {d} h j =
    trans~ (sym~ (reduction (add (C.coefficients a) (C.coefficients c))))
      (trans~ (add~ h j) (reduction (add (C.coefficients b) (C.coefficients d))))

  reducedMul~ : ∀ {a b c d} → a ≋ b → c ≋ d →
    C.mulR a c ≋ C.mulR b d
  reducedMul~ {a} {b} {c} {d} h j =
    trans~ (sym~ (reduction (mul (C.coefficients a) (C.coefficients c))))
      (trans~ (mul~ h j) (reduction (mul (C.coefficients b) (C.coefficients d))))

  -- Canonical list equality implies setoid equality. The converse is
  -- the outstanding native degree/no-nonzero-small-multiple theorem.
  coordinateImplies : ∀ {a b} → C._≈_ a b → a ≋ b
  coordinateImplies {a} {b} eq =
    fromEvaluation (C.coefficients a) (C.coefficients b) (λ x → cong (eval x) eq)

  representativeUnique : Set
  representativeUnique = ∀ (a b : C.Reduced) → a ≋ b → C._≈_ a b

  module Reflect (unique : representativeUnique) where
    reduceCongruent : ∀ {a b} → a ~ b →
      C._≈_ (C.reduce a) (C.reduce b)
    reduceCongruent {a} {b} h = unique (C.reduce a) (C.reduce b)
      (trans~ (sym~ (reduction a)) (trans~ h (reduction b)))


  -- A single expression interpreter pays all finite ring equations
  -- at the witnessed relation level, including nested reductions.
  -- Atoms retain their original canonical representatives.
  data Expr : Set where
    atom : C.Reduced → Expr
    zeroE oneE : Expr
    addE mulE : Expr → Expr → Expr
    negE : Expr → Expr

  raw : Expr → Poly
  raw (atom a) = C.coefficients a
  raw zeroE = []
  raw oneE = 1ℚ ∷ []
  raw (addE a b) = add (raw a) (raw b)
  raw (mulE a b) = mul (raw a) (raw b)
  raw (negE a) = neg (raw a)

  run : Expr → C.Reduced
  run (atom a) = a
  run zeroE = C.zeroR
  run oneE = C.oneR
  run (addE a b) = C.addR (run a) (run b)
  run (mulE a b) = C.mulR (run a) (run b)
  run (negE a) = C.reduce (neg (C.coefficients (run a)))

  negRing : ∀ b p q → negR 1ℚ ⊗ (b ⊕ p ⊗ q) ≡
    negR 1ℚ ⊗ b ⊕ p ⊗ (negR 1ℚ ⊗ q)
  negRing b p q = solve 3 (λ b p q → con (negR 1ℚ) :* (b :+ p :* q) := con (negR 1ℚ) :* b :+ p :* (con (negR 1ℚ) :* q)) refl b p q

  neg~ : ∀ {a b} → a ~ b → neg a ~ neg b
  neg~ {a} {b} (q , h) = neg q , λ x →
    trans (evalScale x (negR 1ℚ) a)
      (trans (cong (negR 1ℚ ⊗_) (h x))
        (trans (negRing (eval x b) (eval x p) (eval x q))
          (cong₂ _⊕_ (sym (evalScale x (negR 1ℚ) b))
            (cong (eval x p ⊗_) (sym (evalScale x (negR 1ℚ) q))))))

  rawRun : ∀ e → raw e ~ C.coefficients (run e)
  rawRun (atom a) = refl~ (C.coefficients a)
  rawRun zeroE = reduction []
  rawRun oneE = reduction (1ℚ ∷ [])
  rawRun (addE a b) = trans~ (add~ (rawRun a) (rawRun b))
    (reduction (add (C.coefficients (run a)) (C.coefficients (run b))))
  rawRun (mulE a b) = trans~ (mul~ (rawRun a) (rawRun b))
    (reduction (mul (C.coefficients (run a)) (C.coefficients (run b))))
  rawRun (negE a) = trans~ (neg~ (rawRun a))
    (reduction (neg (C.coefficients (run a))))

  equationalTransfer : ∀ a b →
    (∀ x → eval x (raw a) ≡ eval x (raw b)) → run a ≋ run b
  equationalTransfer a b h = trans~ (sym~ (rawRun a))
    (trans~ (fromEvaluation (raw a) (raw b) h) (rawRun b))

  addAssoc : ∀ a b c →
    C.addR (C.addR a b) c ≋ C.addR a (C.addR b c)
  addAssoc a b c = equationalTransfer
    (addE (addE (atom a) (atom b)) (atom c))
    (addE (atom a) (addE (atom b) (atom c))) proof
    where
      proof : ∀ x → eval x (add (add (C.coefficients a) (C.coefficients b)) (C.coefficients c))
        ≡ eval x (add (C.coefficients a) (add (C.coefficients b) (C.coefficients c)))
      proof x rewrite evalAdd x (add (C.coefficients a) (C.coefficients b)) (C.coefficients c)
                    | evalAdd x (C.coefficients a) (C.coefficients b)
                    | evalAdd x (C.coefficients a) (add (C.coefficients b) (C.coefficients c))
                    | evalAdd x (C.coefficients b) (C.coefficients c) =
        RP.+-assoc (eval x (C.coefficients a)) (eval x (C.coefficients b)) (eval x (C.coefficients c))

  mulAssoc : ∀ a b c →
    C.mulR (C.mulR a b) c ≋ C.mulR a (C.mulR b c)
  mulAssoc a b c = equationalTransfer
    (mulE (mulE (atom a) (atom b)) (atom c))
    (mulE (atom a) (mulE (atom b) (atom c))) proof
    where
      proof : ∀ x → eval x (mul (mul (C.coefficients a) (C.coefficients b)) (C.coefficients c))
        ≡ eval x (mul (C.coefficients a) (mul (C.coefficients b) (C.coefficients c)))
      proof x rewrite evalMul x (mul (C.coefficients a) (C.coefficients b)) (C.coefficients c)
                    | evalMul x (C.coefficients a) (C.coefficients b)
                    | evalMul x (C.coefficients a) (mul (C.coefficients b) (C.coefficients c))
                    | evalMul x (C.coefficients b) (C.coefficients c) =
        RP.*-assoc (eval x (C.coefficients a)) (eval x (C.coefficients b)) (eval x (C.coefficients c))

  addComm : ∀ a b → C.addR a b ≋ C.addR b a
  addComm a b = equationalTransfer (addE (atom a) (atom b)) (addE (atom b) (atom a))
    (λ x → trans (evalAdd x (C.coefficients a) (C.coefficients b))
      (trans (RP.+-comm (eval x (C.coefficients a)) (eval x (C.coefficients b)))
        (sym (evalAdd x (C.coefficients b) (C.coefficients a)))))

  mulComm : ∀ a b → C.mulR a b ≋ C.mulR b a
  mulComm a b = equationalTransfer (mulE (atom a) (atom b)) (mulE (atom b) (atom a))
    (λ x → trans (evalMul x (C.coefficients a) (C.coefficients b))
      (trans (RP.*-comm (eval x (C.coefficients a)) (eval x (C.coefficients b)))
        (sym (evalMul x (C.coefficients b) (C.coefficients a)))))

  distrib : ∀ a b c →
    C.mulR a (C.addR b c) ≋ C.addR (C.mulR a b) (C.mulR a c)
  distrib a b c = equationalTransfer
    (mulE (atom a) (addE (atom b) (atom c)))
    (addE (mulE (atom a) (atom b)) (mulE (atom a) (atom c))) proof
    where
      proof : ∀ x → eval x (mul (C.coefficients a) (add (C.coefficients b) (C.coefficients c)))
        ≡ eval x (add (mul (C.coefficients a) (C.coefficients b)) (mul (C.coefficients a) (C.coefficients c)))
      proof x rewrite evalMul x (C.coefficients a) (add (C.coefficients b) (C.coefficients c))
                    | evalAdd x (C.coefficients b) (C.coefficients c)
                    | evalAdd x (mul (C.coefficients a) (C.coefficients b)) (mul (C.coefficients a) (C.coefficients c))
                    | evalMul x (C.coefficients a) (C.coefficients b)
                    | evalMul x (C.coefficients a) (C.coefficients c) =
        RP.*-distribˡ-+ (eval x (C.coefficients a)) (eval x (C.coefficients b)) (eval x (C.coefficients c))

  addZero : ∀ a → C.addR a C.zeroR ≋ a
  addZero a = equationalTransfer (addE (atom a) zeroE) (atom a)
    (λ x → trans (evalAdd x (C.coefficients a) []) (RP.+-identityʳ (eval x (C.coefficients a))))

  mulOne : ∀ a → C.mulR a C.oneR ≋ a
  mulOne a = equationalTransfer (mulE (atom a) oneE) (atom a)
    (λ x → trans (evalMul x (C.coefficients a) (1ℚ ∷ []))
      (trans (cong (eval x (C.coefficients a) ⊗_)
        (trans (cong (_⊕ 0ℚ) (RP.*-identityʳ 1ℚ)) (RP.+-identityʳ 1ℚ)))
        (RP.*-identityʳ (eval x (C.coefficients a)))))

  inverseAddRing : ∀ a → a ⊕ negR 1ℚ ⊗ a ≡ 0ℚ
  inverseAddRing a = solve 1 (λ a → a :+ con (negR 1ℚ) :* a := con 0ℚ) refl a

  addInverse : ∀ a → C.addR a (C.reduce (neg (C.coefficients a))) ≋ C.zeroR
  addInverse a = equationalTransfer (addE (atom a) (negE (atom a))) zeroE
    (λ x → trans (evalAdd x (C.coefficients a) (neg (C.coefficients a)))
      (trans (cong (eval x (C.coefficients a) ⊕_) (evalScale x (negR 1ℚ) (C.coefficients a)))
        (inverseAddRing (eval x (C.coefficients a)))))

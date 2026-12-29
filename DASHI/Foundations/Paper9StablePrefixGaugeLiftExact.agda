module DASHI.Foundations.Paper9StablePrefixGaugeLiftExact where

-- Finite atlas and literal signed integer lift of the scalar normal form.
-- Classical ordered binary splitting / bicyclic normal form; #1559
-- deferred projective scales, existing integer split owner reused.
-- No factor discovery axiom. Each local cut supplies exact division
-- witnesses for the actual signed coordinates. Kernel acceptance pending.
open import DASHI.Core.Prelude
import Data.Vec.Base as V
import Data.Integer as I
import Data.Integer.Properties as IP
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Foundations.Paper9StablePrefixGaugeExact as G
import DASHI.Foundations.HypergeometricBSplitIntegerMergeExact as S
import DASHI.Foundations.PrimorialFactorAddressConcrete as Pow

module Atlas {n : Nat} (bases : V.Vec Nat n) where
  Chart = V.Vec G.Gauge n
  Exponents = V.Vec Nat n
  cross : ∀ {m} → V.Vec G.Gauge m → V.Vec G.Gauge m → V.Vec G.Gauge m
  cross V.[] V.[] = V.[]
  cross (x V.∷ xs) (y V.∷ ys) = G.cross x y V.∷ cross xs ys
  assoc : ∀ {m} (x y z : V.Vec G.Gauge m) →
    cross (cross x y) z ≡ cross x (cross y z)
  assoc V.[] V.[] V.[] = refl
  assoc (x V.∷ xs) (y V.∷ ys) (z V.∷ zs) =
    cong₂ V._∷_ (G.crossAssoc x y z) (assoc xs ys zs)
  local : ∀ {m} → V.Vec G.Gauge m → V.Vec G.Gauge m → V.Vec Nat m
  local V.[] V.[] = V.[]
  local (x V.∷ xs) (y V.∷ ys) = G.localFactor x y V.∷ local xs ys
  add : ∀ {m} → V.Vec Nat m → V.Vec Nat m → V.Vec Nat m
  add V.[] V.[] = V.[]
  add (x V.∷ xs) (y V.∷ ys) = (x + y) V.∷ add xs ys
  rotation : ∀ {m} (x y z : V.Vec G.Gauge m) →
    add (local x y) (local (cross x y) z) ≡
    add (local y z) (local x (cross y z))
  rotation V.[] V.[] V.[] = refl
  rotation (x V.∷ xs) (y V.∷ ys) (z V.∷ zs) =
    cong₂ V._∷_ (G.rotationFactor x y z) (rotation xs ys zs)
  -- Bases are stored as predecessors so every decoded factor is positive.
  value : ∀ {m} → V.Vec Nat m → V.Vec Nat m → Nat
  value V.[] V.[] = 1
  value (b V.∷ bs) (e V.∷ es) = Pow.pow (suc b) e * value bs es
  decode : Exponents → Nat
  decode = value bases
  powAdd : ∀ p a b → Pow.pow p (a + b) ≡ Pow.pow p a * Pow.pow p b
  powAdd p zero b = sym (*-identityˡ (Pow.pow p b))
  powAdd p (suc a) b rewrite powAdd p a b =
    sym (*-assoc p (Pow.pow p a) (Pow.pow p b))
  shuffle : ∀ a b c d → (a * b) * (c * d) ≡ (a * c) * (b * d)
  shuffle a b c d =
    trans (*-assoc a b (c * d))
      (trans (cong (a *_) (sym (*-assoc b c d)))
        (trans (cong (λ k → a * (k * d)) (*-comm b c))
          (trans (cong (a *_) (*-assoc c b d))
            (sym (*-assoc a c (b * d))))))
  valueAdd : ∀ {m} (bs a b : V.Vec Nat m) →
    value bs (add a b) ≡ value bs a * value bs b
  valueAdd V.[] V.[] V.[] = refl
  valueAdd (p V.∷ ps) (a V.∷ as) (b V.∷ bs)
    rewrite powAdd (suc p) a b | valueAdd ps as bs =
      shuffle (Pow.pow (suc p) a) (Pow.pow (suc p) b)
        (value ps as) (value ps bs)
  powPositive : ∀ p e → 1 ≤ Pow.pow (suc p) e
  powPositive p zero = ≤-refl
  powPositive p (suc e) = *-mono-≤ (s≤s z≤n) (powPositive p e)
  positive : ∀ {m} (bs es : V.Vec Nat m) → 1 ≤ value bs es
  positive V.[] V.[] = ≤-refl
  positive (p V.∷ ps) (e V.∷ es) = *-mono-≤ (powPositive p e) (positive ps es)
  factor : Chart → Chart → Nat
  factor x y = decode (local x y)
  factorRotation : (x y z : Chart) →
    factor x y * factor (cross x y) z ≡ factor y z * factor x (cross y z)
  factorRotation x y z =
    trans (sym (valueAdd bases (local x y) (local (cross x y) z)))
      (trans (cong decode (rotation x y z))
        (valueAdd bases (local y z) (local x (cross y z))))

scale : I.ℤ → S.SplitNode → S.SplitNode
scale k (S.node p q b t) = S.node (k I.* p) (k I.* q) b (k I.* t)

inflateL inflateR : I.ℤ → S.SplitNode → S.SplitNode
inflateL k (S.node p q b t) = S.node (k I.* p) q b t
inflateR k (S.node p q b t) = S.node p (k I.* q) b t

crossReopen : (k : I.ℤ) (l r : S.SplitNode) →
  S.merge (inflateL k l) (inflateR k r) ≡ scale k (S.merge l r)
crossReopen k (S.node p q b t) (S.node u v c w) =
  S.nodeExt
    (solve 3 (λ k p u → (k :* p) :* u := k :* (p :* u)) refl k p u)
    (solve 3 (λ k q v → q :* (k :* v) := k :* (q :* v)) refl k q v)
    refl
    (solve 7 (λ k t v c p b w →
      t :* (k :* v) :* c :+ (k :* p) :* b :* w :=
      k :* (t :* v :* c :+ p :* b :* w)) refl k t v c p b w)

mergeScaled : (k l : I.ℤ) (x y : S.SplitNode) →
  S.merge (scale k x) (scale l y) ≡ scale (k I.* l) (S.merge x y)
mergeScaled k l (S.node p q b t) (S.node u v c w) =
  S.nodeExt
    (solve 4 (λ k l p u → (k :* p) :* (l :* u) := (k :* l) :* (p :* u)) refl k l p u)
    (solve 4 (λ k l q v → (k :* q) :* (l :* v) := (k :* l) :* (q :* v)) refl k l q v)
    refl
    (solve 8 (λ k l t v c p b w →
      (k :* t) :* (l :* v) :* c :+ (k :* p) :* b :* (l :* w) :=
      (k :* l) :* (t :* v :* c :+ p :* b :* w)) refl k l t v c p b w)

scaleCompose : ∀ k l x → scale k (scale l x) ≡ scale (k I.* l) x
scaleCompose k l (S.node p q b t) =
  S.nodeExt (sym (IP.*-assoc k l p)) (sym (IP.*-assoc k l q)) refl
    (sym (IP.*-assoc k l t))

record Cut (k : Nat) (l r : S.SplitNode) : Set where
  field left right : S.SplitNode
        leftExact : l ≡ inflateL (I.+ k) left
        rightExact : r ≡ inflateR (I.+ k) right
open Cut public

reduced : ∀ {k l r} → Cut k l r → S.SplitNode
reduced c = S.merge (left c) (right c)

reopen : ∀ {k l r} (c : Cut k l r) →
  S.merge l r ≡ scale (I.+ k) (reduced c)
reopen {k} c = trans (cong₂ S.merge (leftExact c) (rightExact c))
  (crossReopen (I.+ k) (left c) (right c))

scaleCancel : (k : Nat) → 1 ≤ k → (x y : S.SplitNode) →
  scale (I.+ k) x ≡ scale (I.+ k) y → x ≡ y
scaleCancel zero () x y eq
scaleCancel (suc k) pos x y eq =
  S.nodeExt
    (IP.*-cancelˡ-≡ (I.+ (suc k)) (S.P x) (S.P y) (cong S.P eq))
    (IP.*-cancelˡ-≡ (I.+ (suc k)) (S.Q x) (S.Q y) (cong S.Q eq))
    (cong S.B eq)
    (IP.*-cancelˡ-≡ (I.+ (suc k)) (S.T x) (S.T y) (cong S.T eq))

-- One rotation of the actual reduced signed product. Exact division
-- witnesses bind all four joins to their computed finite-atlas factors.
module Rotation {n : Nat} (bases : V.Vec Nat n) where
  open Atlas bases
  exactRotation : (a b c : Chart) (x y z : S.SplitNode)
    (xy : Cut (factor a b) x y)
    (yz : Cut (factor b c) y z)
    (l : Cut (factor (cross a b) c) (reduced xy) z)
    (r : Cut (factor a (cross b c)) x (reduced yz)) →
    reduced l ≡ reduced r
  exactRotation a b c x y z xy yz l r =
    scaleCancel leftFactor leftPositive (reduced l) (reduced r)
      (trans (sym leftReopen) (trans (S.mergeAssociative x y z)
        (trans rightReopen (cong (λ k → scale (I.+ k) (reduced r))
          (sym (factorRotation a b c))))))
    where
    leftFactor = factor a b * factor (cross a b) c
    rightFactor = factor b c * factor a (cross b c)
    leftPositive : 1 ≤ leftFactor
    leftPositive = *-mono-≤ (positive bases (local a b)) (positive bases (local (cross a b) c))
    scaleOne : (u : S.SplitNode) → scale I.1ℤ u ≡ u
    scaleOne (S.node p q b t) = S.nodeExt (IP.*-identityˡ p) (IP.*-identityˡ q) refl (IP.*-identityˡ t)
    leftReopen : S.merge (S.merge x y) z ≡ scale (I.+ leftFactor) (reduced l)
    leftReopen = trans (cong (λ u → S.merge u z) (reopen xy))
      (trans (cong (S.merge (scale (I.+ (factor a b)) (reduced xy)))
        (sym (scaleOne z)))
        (trans (mergeScaled (I.+ (factor a b)) I.1ℤ (reduced xy) z)
          (trans (cong₂ scale (IP.*-identityʳ (I.+ (factor a b))) (reopen l))
            (trans (scaleCompose (I.+ (factor a b)) (I.+ (factor (cross a b) c)) (reduced l))
              (cong (λ k → scale k (reduced l)) (sym (IP.pos-* (factor a b) (factor (cross a b) c))))))))
    rightReopen : S.merge x (S.merge y z) ≡ scale (I.+ rightFactor) (reduced r)
    rightReopen = trans (cong (S.merge x) (reopen yz))
      (trans (cong (λ u → S.merge u (scale (I.+ (factor b c)) (reduced yz))) (sym (scaleOne x)))
        (trans (mergeScaled I.1ℤ (I.+ (factor b c)) x (reduced yz))
          (trans (cong₂ scale (IP.*-identityˡ (I.+ (factor b c))) (reopen r))
            (trans (scaleCompose (I.+ (factor b c)) (I.+ (factor a (cross b c))) (reduced r))
              (cong (λ k → scale k (reduced r)) (sym (IP.pos-* (factor b c) (factor a (cross b c)))))))))

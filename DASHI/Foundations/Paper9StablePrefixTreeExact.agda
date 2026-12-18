module DASHI.Foundations.Paper9StablePrefixTreeExact where

-- Whole-tree association theorem over the actual finite-atlas signed
-- split. Reuses the scalar and integer rotation owners, not a second
-- arithmetic. Classical associative folds and conservation; source
-- proof pending kernel. Local exact division witnesses remain explicit.
open import DASHI.Core.Prelude
import Data.Vec.Base as V
import Data.Integer as I
import Data.Integer.Properties as IP
import DASHI.Foundations.HypergeometricBSplitIntegerMergeExact as S
import DASHI.Foundations.Paper9StablePrefixGaugeExact as G
import DASHI.Foundations.Paper9StablePrefixGaugeLiftExact as L

data Tree (A : Set) : Set where
  atom : A → Tree A
  fork : Tree A → Tree A → Tree A

append : ∀ {A : Set} → List A → List A → List A
append [] ys = ys
append (x ∷ xs) ys = x ∷ append xs ys

leaves : ∀ {A : Set} → Tree A → List A
leaves (atom a) = a ∷ []
leaves (fork l r) = append (leaves l) (leaves r)

module Fold {A M : Set} (source : A → M) (op : M → M → M)
  (unit : M) (assoc : ∀ a b c → op (op a b) c ≡ op a (op b c))
  (leftUnit : ∀ a → op unit a ≡ a) (rightUnit : ∀ a → op a unit ≡ a) where
  tree : Tree A → M
  tree (atom x) = source x
  tree (fork l r) = op (tree l) (tree r)
  word : List A → M
  word [] = unit
  word (a ∷ as) = op (source a) (word as)
  appendLaw : (xs ys : List A) → word (append xs ys) ≡ op (word xs) (word ys)
  appendLaw [] ys = sym (leftUnit (word ys))
  appendLaw (a ∷ as) ys =
    trans (cong (op (source a)) (appendLaw as ys))
      (sym (assoc (source a) (word as) (word ys)))
  treeWord : (t : Tree A) → tree t ≡ word (leaves t)
  treeWord (atom x) = sym (rightUnit (source x))
  treeWord (fork l r) =
    trans (cong₂ op (treeWord l) (treeWord r)) (sym (appendLaw (leaves l) (leaves r)))
  sameLeaves : (l r : Tree A) → leaves l ≡ leaves r → tree l ≡ tree r
  sameLeaves l r eq = trans (treeWord l) (trans (cong word eq) (sym (treeWord r)))

rawLeft : (x : S.SplitNode) → S.merge S.empty x ≡ x
rawLeft (S.node p q b t)
  rewrite IP.*-identityˡ p | IP.*-identityˡ q | IP.*-identityˡ b
        | IP.*-zeroˡ q | IP.*-zeroˡ b | IP.*-identityˡ I.1ℤ
        | IP.*-identityˡ t | IP.+-identityˡ t = refl
rawRight : (x : S.SplitNode) → S.merge x S.empty ≡ x
rawRight (S.node p q b t)
  rewrite IP.*-identityʳ p | IP.*-identityʳ q | IP.*-identityʳ b
        | IP.*-identityʳ t | IP.*-zeroʳ (p I.* b)
        | IP.+-identityʳ t = refl

module AtlasTree {n : Nat} (bases : V.Vec Nat n) where
  open L.Atlas bases

  record Leaf : Set where
    constructor leaf
    field coordinates : Chart
          raw : S.SplitNode
  open Leaf public

  zeroGauge : ∀ m → V.Vec G.Gauge m
  zeroGauge zero = V.[]
  zeroGauge (suc m) = G.gauge zero zero V.∷ zeroGauge m
  zeros : ∀ m → V.Vec Nat m
  zeros zero = V.[]
  zeros (suc m) = zero V.∷ zeros m

  crossLeft : ∀ {m} (x : V.Vec G.Gauge m) → cross (zeroGauge m) x ≡ x
  crossLeft V.[] = refl
  crossLeft (G.gauge q p V.∷ xs) = cong (G.gauge q p V.∷_) (crossLeft xs)
  crossRight : ∀ {m} (x : V.Vec G.Gauge m) → cross x (zeroGauge m) ≡ x
  crossRight V.[] = refl
  crossRight (G.gauge q p V.∷ xs)
    rewrite +-identityʳ q | +-identityʳ p | crossRight xs = refl

  addLeft : ∀ {m} (x : V.Vec Nat m) → add (zeros m) x ≡ x
  addLeft V.[] = refl
  addLeft (x V.∷ xs) = cong (x V.∷_) (addLeft xs)
  addRight : ∀ {m} (x : V.Vec Nat m) → add x (zeros m) ≡ x
  addRight V.[] = refl
  addRight (x V.∷ xs) rewrite +-identityʳ x | addRight xs = refl
  addAssoc : ∀ {m} (x y z : V.Vec Nat m) → add (add x y) z ≡ add x (add y z)
  addAssoc V.[] V.[] V.[] = refl
  addAssoc (x V.∷ xs) (y V.∷ ys) (z V.∷ zs) =
    cong₂ V._∷_ (+-assoc x y z) (addAssoc xs ys zs)
  addComm : ∀ {m} (x y : V.Vec Nat m) → add x y ≡ add y x
  addComm V.[] V.[] = refl
  addComm (x V.∷ xs) (y V.∷ ys) = cong₂ V._∷_ (+-comm x y) (addComm xs ys)

  supply : ∀ {m} → V.Vec G.Gauge m → V.Vec Nat m
  supply V.[] = V.[]
  supply (x V.∷ xs) = G.supplyCount x V.∷ supply xs
  conservation : ∀ {m} (x y : V.Vec G.Gauge m) →
    add (supply x) (supply y) ≡ add (local x y) (supply (cross x y))
  conservation V.[] V.[] = refl
  conservation (x V.∷ xs) (y V.∷ ys) =
    cong₂ V._∷_ (G.supplyConservation x y) (conservation xs ys)

  module GaugeFold = Fold coordinates cross (zeroGauge n) assoc crossLeft crossRight
  module RawFold = Fold raw S.merge S.empty S.mergeAssociative rawLeft rawRight
  module SupplyFold = Fold (λ x → supply (coordinates x)) add (zeros n) addAssoc addLeft addRight

  removed : Tree Leaf → Exponents
  removed (atom x) = zeros n
  removed (fork l r) = add (add (removed l) (removed r)) (local (GaugeFold.tree l) (GaugeFold.tree r))

  addShuffle : ∀ {m} (a b c d : V.Vec Nat m) →
    add (add a b) (add c d) ≡ add (add a c) (add b d)
  addShuffle a b c d =
    trans (addAssoc a b (add c d))
      (trans (cong (add a) (sym (addAssoc b c d)))
        (trans (cong (λ x → add a (add x d)) (addComm b c))
          (trans (cong (add a) (addAssoc c b d))
            (sym (addAssoc a c (add b d))))))

  totalConservation : (t : Tree Leaf) →
    SupplyFold.tree t ≡ add (removed t) (supply (GaugeFold.tree t))
  totalConservation (atom x) = sym (addLeft (supply (coordinates x)))
  totalConservation (fork l r) =
    trans (cong₂ add (totalConservation l) (totalConservation r))
      (trans (addShuffle (removed l) (supply (GaugeFold.tree l)) (removed r) (supply (GaugeFold.tree r)))
        (trans (cong (add (add (removed l) (removed r))) (conservation (GaugeFold.tree l) (GaugeFold.tree r)))
          (sym (addAssoc (add (removed l) (removed r)) (local (GaugeFold.tree l) (GaugeFold.tree r))
            (supply (GaugeFold.tree (fork l r)))))))

  cancelAdd : ∀ {m} (a b c : V.Vec Nat m) → add a c ≡ add b c → a ≡ b
  cancelAdd V.[] V.[] V.[] eq = refl
  cancelAdd (a V.∷ as) (b V.∷ bs) (c V.∷ cs) eq =
    cong₂ V._∷_ (G.cancelSuffix a b c (cong V.head eq)) (cancelAdd as bs cs (cong V.tail eq))

  removedSame : (l r : Tree Leaf) → leaves l ≡ leaves r → removed l ≡ removed r
  removedSame l r eq = cancelAdd (removed l) (removed r) (supply (GaugeFold.tree r))
    (trans (sym (cong (add (removed l)) (cong supply (GaugeFold.sameLeaves l r eq))))
      (trans (sym (totalConservation l))
        (trans (SupplyFold.sameLeaves l r eq) (totalConservation r))))

  zeroValue : ∀ {m} (bs : V.Vec Nat m) → value bs (zeros m) ≡ 1
  zeroValue V.[] = refl
  zeroValue (b V.∷ bs) rewrite zeroValue bs = refl

  data Checked : Tree Leaf → S.SplitNode → Set where
    source : (a : Leaf) → Checked (atom a) (raw a)
    join : ∀ {l r x y} → Checked l x → Checked r y →
      (cut : L.Cut (factor (GaugeFold.tree l) (GaugeFold.tree r)) x y) →
      Checked (fork l r) (L.reduced cut)

  scaleOne : (x : S.SplitNode) → L.scale I.1ℤ x ≡ x
  scaleOne (S.node p q b t) = S.nodeExt (IP.*-identityˡ p) (IP.*-identityˡ q) refl (IP.*-identityˡ t)

  decodeMul : (a b : Exponents) → (I.+ (decode (add a b))) ≡ (I.+ (decode a)) I.* (I.+ (decode b))
  decodeMul a b = trans (cong I.+_ (valueAdd bases a b)) (IP.pos-* (decode a) (decode b))

  reopenTree : ∀ {t x} → Checked t x → RawFold.tree t ≡ L.scale (I.+ (decode (removed t))) x
  reopenTree (source a) rewrite zeroValue bases = sym (scaleOne (raw a))
  reopenTree (join {l} {r} {x} {y} cl cr cut) =
    trans (cong₂ S.merge (reopenTree cl) (reopenTree cr))
      (trans (L.mergeScaled (I.+ (decode (removed l))) (I.+ (decode (removed r))) x y)
        (trans (cong₂ L.scale (sym (decodeMul (removed l) (removed r))) (L.reopen cut))
          (trans (L.scaleCompose (I.+ (decode (add (removed l) (removed r))))
            (I.+ (factor (GaugeFold.tree l) (GaugeFold.tree r))) (L.reduced cut))
            (cong (λ k → L.scale k (L.reduced cut))
              (sym (decodeMul (add (removed l) (removed r)) (local (GaugeFold.tree l) (GaugeFold.tree r))))))))

  exactSameLeaves : ∀ {l r x y} → Checked l x → Checked r y →
    leaves l ≡ leaves r → x ≡ y
  exactSameLeaves {l} {r} {x} {y} cl cr eq =
    L.scaleCancel (decode (removed l)) (positive bases (removed l)) x y
      (trans (sym (reopenTree cl)) (trans (RawFold.sameLeaves l r eq)
        (trans (reopenTree cr)
          (cong (λ es → L.scale (I.+ (decode es)) y) (sym (removedSame l r eq))))))

-- The witness binds signed arithmetic cuts to finite atlas factors.
-- Actual Chudnovsky source leaf prime ledgers and producer receipt
-- interpretation still require their own checked construction.

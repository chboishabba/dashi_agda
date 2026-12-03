module DASHI.Geometry.SSP369CylinderSparseTableExact where

-- Cut72: actual finite sparse coefficient table, with exact signed
-- merging and zero removal. No dictionary runtime or complexity claim.
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Properties as RP
open import Relation.Nullary using (yes; no)
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import DASHI.Foundations.RecursiveRadixHypervoxel as H
open import DASHI.Geometry.SSP369CylinderPathOperatorExact
open import DASHI.Geometry.SSP369CylinderMassExact
open import DASHI.Geometry.SSP369CylinderFactorContractionExact
open H using (Axis3; axis-low; axis-mid; axis-high; address-root; address-refine; block-cons; block-root)

record Entry : Set where
  constructor entry
  field
    s q coeff : ℚ
open Entry

Table : Set
Table = List Entry

value : Readout → Entry → ℚ
value F e = coeff e * F (s e) (q e)

eval : Table → Readout → ℚ
eval xs F = sum (value F) xs

-- Merge matching shell pairs, without discarding either incidence.
insert : Entry → Table → Table
insert e [] = e ∷ []
insert (entry s q w) (entry t r z ∷ xs) with s RP.≟ t | q RP.≟ r
... | yes refl | yes refl = entry s q (w + z) ∷ xs
... | yes _ | no _ = entry t r z ∷ insert (entry s q w) xs
... | no _ | _ = entry t r z ∷ insert (entry s q w) xs

insertExact : ∀ e xs F → eval (insert e xs) F ≡ value F e + eval xs F
insertExact e [] F = refl
insertExact (entry s q w) (entry t r z ∷ xs) F with s RP.≟ t | q RP.≟ r
... | yes refl | yes refl =
  solve 4 (λ w z f u → (w :+ z) :* f :+ u := w :* f :+ (z :* f :+ u))
    refl w z (F s q) (eval xs F)
... | yes _ | no _ =
  trans (cong (z * F t r +_) (insertExact (entry s q w) xs F))
    (solve 3 (λ a b c → a :+ (b :+ c) := b :+ (a :+ c))
      refl (z * F t r) (w * F s q) (eval xs F))
... | no _ | _ =
  trans (cong (z * F t r +_) (insertExact (entry s q w) xs F))
    (solve 3 (λ a b c → a :+ (b :+ c) := b :+ (a :+ c))
      refl (z * F t r) (w * F s q) (eval xs F))

insertAll : Table → Table → Table
insertAll [] ys = ys
insertAll (e ∷ es) ys = insert e (insertAll es ys)

insertAllExact : ∀ xs ys F → eval (insertAll xs ys) F ≡ eval xs F + eval ys F
insertAllExact [] ys F = sym (RP.+-identityˡ (eval ys F))
insertAllExact (e ∷ es) ys F =
  trans (insertExact e (insertAll es ys) F)
    (trans (cong (value F e +_) (insertAllExact es ys F))
      (sym (RP.+-assoc (value F e) (eval es F) (eval ys F))))

prune : Table → Table
prune [] = []
prune (entry s q w ∷ xs) with w RP.≟ 0ℚ
... | yes _ = prune xs
... | no _ = entry s q w ∷ prune xs

pruneExact : ∀ xs F → eval (prune xs) F ≡ eval xs F
pruneExact [] F = refl
pruneExact (entry s q w ∷ xs) F with w RP.≟ 0ℚ
... | yes refl =
  trans (pruneExact xs F)
    (sym (trans (cong (_+ eval xs F) (RP.*-zeroˡ (F s q)))
      (RP.+-identityˡ (eval xs F))))
... | no _ = cong (w * F s q +_) (pruneExact xs F)

-- Literal nine local updates. Free kernels have zero off-diagonal
-- entries; pruning is exact, including cancellation of signed pairs.
shiftEntry : Entry → ShellKernel → Axis3 → Axis3 → Entry
shiftEntry e K j k =
  entry (s e + eigen j) (q e + eigen k) (coeff e * K j k)

rowEntries : Entry → ShellKernel → Axis3 → Table
rowEntries e K j =
  shiftEntry e K j axis-low ∷ shiftEntry e K j axis-mid ∷
  shiftEntry e K j axis-high ∷ []

localEntries : Entry → ShellKernel → Table
localEntries e K =
  rowEntries e K axis-low ++ (rowEntries e K axis-mid ++ rowEntries e K axis-high)

rowExact : ∀ e K j F →
  eval (rowEntries e K j) F ≡
  axisSum (λ k → (coeff e * K j k) * F (s e + eigen j) (q e + eigen k))
rowExact e K j F =
  cong (value F (shiftEntry e K j axis-low) +_)
    (cong (value F (shiftEntry e K j axis-mid) +_)
      (RP.+-identityʳ (value F (shiftEntry e K j axis-high))))

localExact : ∀ e K F → eval (localEntries e K) F ≡ value (pull K F) e
localExact e K F =
  trans (sumAppend (value F) (rowEntries e K axis-low)
    (rowEntries e K axis-mid ++ rowEntries e K axis-high))
    (trans (cong (eval (rowEntries e K axis-low) F +_)
      (sumAppend (value F) (rowEntries e K axis-mid) (rowEntries e K axis-high)))
      (trans (axisSumCong _ _ (λ j → rowExact e K j F))
        (pullScale (coeff e) K F (s e) (q e))))

advanceRaw : ShellKernel → Table → Table
advanceRaw K [] = []
advanceRaw K (e ∷ es) = insertAll (localEntries e K) (advanceRaw K es)

advanceRawExact : ∀ K xs F → eval (advanceRaw K xs) F ≡ eval xs (pull K F)
advanceRawExact K [] F = refl
advanceRawExact K (e ∷ es) F =
  trans (insertAllExact (localEntries e K) (advanceRaw K es) F)
    (cong₂ _+_ (localExact e K F) (advanceRawExact K es F))

advance : ShellKernel → Table → Table
advance K xs = prune (advanceRaw K xs)

advanceExact : ∀ K xs F → eval (advance K xs) F ≡ eval xs (pull K F)
advanceExact K xs F = trans (pruneExact (advanceRaw K xs) F) (advanceRawExact K xs F)

-- Forward table; only the prefix table and its next kernel are needed.
table : ∀ {n} → Cylinder n → Factors n → Factors n → Table
table (leaf address-root) unit unit = entry 0ℚ 0ℚ 1ℚ ∷ []
table (leaf (address-refine p (block-cons x block-root))) (snoc f u) (snoc g v) =
  advance (fixedKernel (hat u) (hat v) x) (table (leaf p) f g)
table (free c) (snoc f u) (snoc g v) =
  advance (freeKernel (hat u) (hat v)) (table c f g)

tableExact : ∀ {n} (c : Cylinder n) (f g : Factors n) F →
  eval (table c f g) F ≡ contract c f g F
tableExact (leaf address-root) unit unit F =
  trans (RP.+-identityʳ (1ℚ * F 0ℚ 0ℚ)) (RP.*-identityˡ (F 0ℚ 0ℚ))
tableExact (leaf (address-refine p (block-cons x block-root))) (snoc f u) (snoc g v) F =
  trans (advanceExact (fixedKernel (hat u) (hat v) x) (table (leaf p) f g) F)
    (tableExact (leaf p) f g (pull (fixedKernel (hat u) (hat v) x) F))
tableExact (free c) (snoc f u) (snoc g v) F =
  trans (advanceExact (freeKernel (hat u) (hat v)) (table c f g) F)
    (tableExact c f g (pull (freeKernel (hat u) (hat v)) F))

-- All-depth native forward table endpoint, actual Cut71 iteration.
tableTerminalExact : ∀ {n} (c : Cylinder n) t (f g : Factors n) →
  eval (table c f g) (terminalReadout t) ≡
  cylinderSum c (λ p → iterate t (factorField f) p * iterate t (factorField g) p) * sq (power six n)
tableTerminalExact c t f g =
  trans (tableExact c f g (terminalReadout t)) (factorPairTerminal c t f g)

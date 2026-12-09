module DASHI.Geometry.SSP369CylinderSparseTableExact where

-- Cut72: actual finite sparse coefficient table, with exact signed
-- merging and zero removal. No dictionary runtime or complexity claim.
open import Agda.Builtin.Nat using (Nat; zero; suc)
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


-- All ordered factor pairs, including every cross term and repeated
-- factor. No assumed orthogonality between distinct source factors.
fieldSum : ∀ {n} → List (Factors n) → Field n
fieldSum fs p = sum (λ f → factorField f p) fs

iterateAdd : ∀ {n} t (f g : Field n) p →
  iterate t (λ q → f q + g q) p ≡ iterate t f p + iterate t g p
iterateAdd zero f g p = refl
iterateAdd (suc t) f g p =
  trans (shiftCong (iterate t (λ q → f q + g q))
    (λ q → iterate t f q + iterate t g q) (iterateAdd t f g) p)
    (shiftAdd (iterate t f) (iterate t g) p)

iterateZero : ∀ {n} t (p : Site n) → iterate t (λ _ → 0ℚ) p ≡ 0ℚ
iterateZero t p =
  trans (iterateCong t (λ _ → 0ℚ) (λ _ → 0ℚ * 0ℚ)
    (λ _ → sym (RP.*-zeroʳ 0ℚ)) p)
    (trans (iterateScale t (λ _ → 0ℚ) 0ℚ p)
      (RP.*-zeroʳ (iterate t (λ _ → 0ℚ) p)))

cylZero : ∀ {n} (c : Cylinder n) → cylinderSum c (λ _ → 0ℚ) ≡ 0ℚ
cylZero (leaf p) = refl
cylZero (free c) = cylZero c

bilinear : ∀ {n} → Cylinder n → Nat → Field n → Field n → ℚ
bilinear c t f g = cylinderSum c (λ p → iterate t f p * iterate t g p)

bilinearSym : ∀ {n} (c : Cylinder n) t (f g : Field n) →
  bilinear c t f g ≡ bilinear c t g f
bilinearSym c t f g =
  cylCong c _ _ (λ p → RP.*-comm (iterate t f p) (iterate t g p))

bilinearZeroR : ∀ {n} (c : Cylinder n) t (f : Field n) →
  bilinear c t f (λ _ → 0ℚ) ≡ 0ℚ
bilinearZeroR c t f =
  trans (cylCong c _ _ (λ p →
    trans (cong (iterate t f p *_) (iterateZero t p))
      (RP.*-zeroʳ (iterate t f p))))
    (cylZero c)

bilinearZeroL : ∀ {n} (c : Cylinder n) t (f : Field n) →
  bilinear c t (λ _ → 0ℚ) f ≡ 0ℚ
bilinearZeroL c t f =
  trans (bilinearSym c t (λ _ → 0ℚ) f) (bilinearZeroR c t f)

bilinearAddR : ∀ {n} (c : Cylinder n) t (f g h : Field n) →
  bilinear c t f (λ p → g p + h p) ≡ bilinear c t f g + bilinear c t f h
bilinearAddR c t f g h =
  trans (cylCong c _ _ (λ p →
    trans (cong (iterate t f p *_) (iterateAdd t g h p))
      (solve 3 (λ a b d → a :* (b :+ d) := a :* b :+ a :* d)
        refl (iterate t f p) (iterate t g p) (iterate t h p))))
    (cylAdd c (λ p → iterate t f p * iterate t g p)
              (λ p → iterate t f p * iterate t h p))

bilinearAddL : ∀ {n} (c : Cylinder n) t (f g h : Field n) →
  bilinear c t (λ p → f p + g p) h ≡ bilinear c t f h + bilinear c t g h
bilinearAddL c t f g h =
  trans (bilinearSym c t (λ p → f p + g p) h)
    (trans (bilinearAddR c t h f g)
      (cong₂ _+_ (bilinearSym c t h f) (bilinearSym c t h g)))

against : ∀ {n} → Cylinder n → Nat → Factors n → List (Factors n) → ℚ
against c t f gs = sum (λ g → eval (table c f g) (terminalReadout t)) gs

againstExact : ∀ {n} (c : Cylinder n) t (f : Factors n) gs →
  against c t f gs ≡ bilinear c t (factorField f) (fieldSum gs) * sq (power six n)
againstExact {n} c t f [] =
  sym (trans (cong (_* sq (power six n)) (bilinearZeroR c t (factorField f)))
    (RP.*-zeroˡ (sq (power six n))))
againstExact {n} c t f (g ∷ gs) =
  trans (cong₂ _+_ (tableTerminalExact c t f g) (againstExact c t f gs))
    (trans (solve 3 (λ a b k → a :* k :+ b :* k := (a :+ b) :* k)
      refl (bilinear c t (factorField f) (factorField g))
           (bilinear c t (factorField f) (fieldSum gs)) (sq (power six n)))
      (cong (_* sq (power six n)) (sym (bilinearAddR c t (factorField f) (factorField g) (fieldSum gs)))))

allPairs : ∀ {n} → Cylinder n → Nat → List (Factors n) → List (Factors n) → ℚ
allPairs c t fs gs = sum (λ f → against c t f gs) fs

allPairsExact : ∀ {n} (c : Cylinder n) t (fs gs : List (Factors n)) →
  allPairs c t fs gs ≡ bilinear c t (fieldSum fs) (fieldSum gs) * sq (power six n)
allPairsExact {n} c t [] gs =
  sym (trans (cong (_* sq (power six n)) (bilinearZeroL c t (fieldSum gs)))
    (RP.*-zeroˡ (sq (power six n))))
allPairsExact {n} c t (f ∷ fs) gs =
  trans (cong₂ _+_ (againstExact c t f gs) (allPairsExact c t fs gs))
    (trans (solve 3 (λ a b k → a :* k :+ b :* k := (a :+ b) :* k)
      refl (bilinear c t (factorField f) (fieldSum gs))
           (bilinear c t (fieldSum fs) (fieldSum gs)) (sq (power six n)))
      (cong (_* sq (power six n)) (sym (bilinearAddL c t (factorField f) (fieldSum fs) (fieldSum gs)))))

-- The reference implementation visits the upper triangle and doubles
-- distinct incidences; equality to the full ordered sum follows from
-- the same bilinear expansion, even under exact cancellations.
triangle : ∀ {n} → Cylinder n → Nat → List (Factors n) → ℚ
triangle c t [] = 0ℚ
triangle c t (f ∷ fs) =
  eval (table c f f) (terminalReadout t) + (two * against c t f fs + triangle c t fs)

triangleExact : ∀ {n} (c : Cylinder n) t (fs : List (Factors n)) →
  triangle c t fs ≡ mass c (iterate t (fieldSum fs)) * sq (power six n)
triangleExact {n} c t [] = allPairsExact c t [] []
triangleExact {n} c t (f ∷ fs) =
  trans (cong₂ _+_ (tableTerminalExact c t f f)
    (cong₂ _+_ (cong (two *_) (againstExact c t f fs)) (triangleExact c t fs)))
    (trans (solve 4 (λ a b d k →
      a :* k :+ (con two :* (b :* k) :+ d :* k) :=
      ((a :+ b) :+ (b :+ d)) :* k)
      refl (bilinear c t (factorField f) (factorField f))
           (bilinear c t (factorField f) (fieldSum fs))
           (bilinear c t (fieldSum fs) (fieldSum fs)) (sq (power six n)))
      (cong (_* sq (power six n))
        (sym (trans (bilinearAddL c t (factorField f) (fieldSum fs)
                  (λ p → factorField f p + fieldSum fs p))
          (cong₂ _+_ (bilinearAddR c t (factorField f) (factorField f) (fieldSum fs))
            (trans (bilinearAddR c t (fieldSum fs) (factorField f) (fieldSum fs))
              (cong (_+ bilinear c t (fieldSum fs) (fieldSum fs))
                (bilinearSym c t (fieldSum fs) (factorField f)))))))))


-- Tie the executable-shaped triangle directly to Cut71's arbitrary
-- field spectral mass, and prove the native first-free-axis partition.
triangleSpectralExact : ∀ {n} (c : Cylinder n) t (fs : List (Factors n)) →
  triangle c t fs ≡ pairMass c t (fieldSum fs)
triangleSpectralExact c t fs =
  trans (triangleExact c t fs) (sym (terminalMassExact c t (fieldSum fs)))

trianglePartition : ∀ {n} (c : Cylinder n) t (fs : List (Factors (suc n))) →
  triangle (free c) t fs ≡ axisSum (λ a → triangle (splitChild (free c) a) t fs)
trianglePartition {n} c t fs =
  trans (triangleExact (free c) t fs)
    (trans (cong (_* sq (power six (suc n))) (massPartition c (iterate t (fieldSum fs))))
      (trans (sym (axisSumScale (λ a → mass (splitChild (free c) a) (iterate t (fieldSum fs)))
        (sq (power six (suc n)))))
        (axisSumCong _ _ (λ a → sym (triangleExact (splitChild (free c) a) t fs)))))

triangleLeaf : ∀ {n} (p : Site n) t (fs : List (Factors n)) →
  triangle (leaf p) t fs ≡ sq (iterate t (fieldSum fs) p) * sq (power six n)
triangleLeaf p t fs = triangleExact (leaf p) t fs


-- Cut74: read the SAME materialized shell table with different
-- multipliers, including the mixed correlation of two evolutions.
shellPairTable : ∀ {n} (c : Cylinder n) h k (f g : Factors n) →
  eval (table c f g) (shellReadout h k) ≡
  cylinderSum c (λ p → shellAction h (factorField f) p * shellAction k (factorField g) p)
shellPairTable c h k f g =
  trans (tableExact c f g (shellReadout h k)) (factorPairShell c h k f g)

shellBilinear : ∀ {n} → Cylinder n → (ℚ → ℚ) → (ℚ → ℚ) → Field n → Field n → ℚ
shellBilinear c h k f g = cylinderSum c (λ p → shellAction h f p * shellAction k g p)

shellBilinearSym : ∀ {n} (c : Cylinder n) h k (f g : Field n) →
  shellBilinear c h k f g ≡ shellBilinear c k h g f
shellBilinearSym c h k f g =
  cylCong c _ _ (λ p → RP.*-comm (shellAction h f p) (shellAction k g p))

shellBilinearZeroR : ∀ {n} (c : Cylinder n) h k (f : Field n) →
  shellBilinear c h k f (λ _ → 0ℚ) ≡ 0ℚ
shellBilinearZeroR c h k f =
  trans (cylCong c _ _ (λ p →
    trans (cong (shellAction h f p *_) (shellActionZero k p))
      (RP.*-zeroʳ (shellAction h f p)))) (cylZero c)

shellBilinearZeroL : ∀ {n} (c : Cylinder n) h k (f : Field n) →
  shellBilinear c h k (λ _ → 0ℚ) f ≡ 0ℚ
shellBilinearZeroL c h k f =
  trans (shellBilinearSym c h k (λ _ → 0ℚ) f) (shellBilinearZeroR c k h f)

shellBilinearAddR : ∀ {n} (c : Cylinder n) h k (f g j : Field n) →
  shellBilinear c h k f (λ p → g p + j p) ≡
  shellBilinear c h k f g + shellBilinear c h k f j
shellBilinearAddR c h k f g j =
  trans (cylCong c _ _ (λ p →
    trans (cong (shellAction h f p *_) (shellActionAdd k g j p))
      (solve 3 (λ a b d → a :* (b :+ d) := a :* b :+ a :* d)
        refl (shellAction h f p) (shellAction k g p) (shellAction k j p))))
    (cylAdd c (λ p → shellAction h f p * shellAction k g p)
              (λ p → shellAction h f p * shellAction k j p))

shellBilinearAddL : ∀ {n} (c : Cylinder n) h k (f g j : Field n) →
  shellBilinear c h k (λ p → f p + g p) j ≡
  shellBilinear c h k f j + shellBilinear c h k g j
shellBilinearAddL c h k f g j =
  trans (shellBilinearSym c h k (λ p → f p + g p) j)
    (trans (shellBilinearAddR c k h j f g)
      (cong₂ _+_ (shellBilinearSym c k h j f) (shellBilinearSym c k h j g)))

shellAgainst : ∀ {n} → Cylinder n → (ℚ → ℚ) → (ℚ → ℚ) → Factors n → List (Factors n) → ℚ
shellAgainst c h k f gs = sum (λ g → eval (table c f g) (shellReadout h k)) gs

shellAgainstExact : ∀ {n} (c : Cylinder n) h k (f : Factors n) gs →
  shellAgainst c h k f gs ≡ shellBilinear c h k (factorField f) (fieldSum gs)
shellAgainstExact c h k f [] = sym (shellBilinearZeroR c h k (factorField f))
shellAgainstExact c h k f (g ∷ gs) =
  trans (cong₂ _+_ (shellPairTable c h k f g) (shellAgainstExact c h k f gs))
    (sym (shellBilinearAddR c h k (factorField f) (factorField g) (fieldSum gs)))

shellAllPairs : ∀ {n} → Cylinder n → (ℚ → ℚ) → (ℚ → ℚ) →
  List (Factors n) → List (Factors n) → ℚ
shellAllPairs c h k fs gs = sum (λ f → shellAgainst c h k f gs) fs

shellAllPairsExact : ∀ {n} (c : Cylinder n) h k (fs gs : List (Factors n)) →
  shellAllPairs c h k fs gs ≡ shellBilinear c h k (fieldSum fs) (fieldSum gs)
shellAllPairsExact c h k [] gs = sym (shellBilinearZeroL c h k (fieldSum gs))
shellAllPairsExact c h k (f ∷ fs) gs =
  trans (cong₂ _+_ (shellAgainstExact c h k f gs) (shellAllPairsExact c h k fs gs))
    (sym (shellBilinearAddL c h k (factorField f) (fieldSum fs) (fieldSum gs)))

-- Triangular doubling is legal for equal multipliers, not in general
-- for mixed h,k on an ordered pair. Mixed allPairs retains orientation.
shellTriangle : ∀ {n} → Cylinder n → (ℚ → ℚ) → List (Factors n) → ℚ
shellTriangle c h [] = 0ℚ
shellTriangle c h (f ∷ fs) =
  eval (table c f f) (shellReadout h h) + (two * shellAgainst c h h f fs + shellTriangle c h fs)

shellTriangleExact : ∀ {n} (c : Cylinder n) h (fs : List (Factors n)) →
  shellTriangle c h fs ≡ mass c (shellAction h (fieldSum fs))
shellTriangleExact c h [] = shellAllPairsExact c h h [] []
shellTriangleExact c h (f ∷ fs) =
  trans (cong₂ _+_ (shellPairTable c h h f f)
    (cong₂ _+_ (cong (two *_) (shellAgainstExact c h h f fs)) (shellTriangleExact c h fs)))
    (trans (solve 3 (λ a b d → a :+ (con two :* b :+ d) := (a :+ b) :+ (b :+ d))
      refl (shellBilinear c h h (factorField f) (factorField f))
           (shellBilinear c h h (factorField f) (fieldSum fs))
           (shellBilinear c h h (fieldSum fs) (fieldSum fs)))
      (sym (trans (shellBilinearAddL c h h (factorField f) (fieldSum fs)
                    (λ p → factorField f p + fieldSum fs p))
        (cong₂ _+_ (shellBilinearAddR c h h (factorField f) (factorField f) (fieldSum fs))
          (trans (shellBilinearAddR c h h (fieldSum fs) (factorField f) (fieldSum fs))
            (cong (_+ shellBilinear c h h (fieldSum fs) (fieldSum fs))
              (shellBilinearSym c h h (fieldSum fs) (factorField f))))))))

shellTrianglePartition : ∀ {n} (c : Cylinder n) h (fs : List (Factors (suc n))) →
  shellTriangle (free c) h fs ≡ axisSum (λ a → shellTriangle (splitChild (free c) a) h fs)
shellTrianglePartition c h fs =
  trans (shellTriangleExact (free c) h fs)
    (trans (massPartition c (shellAction h (fieldSum fs)))
      (axisSumCong _ _ (λ a → sym (shellTriangleExact (splitChild (free c) a) h fs))))


-- Actual forward native table versus a cached backward response.
-- A suffix is a list of the original local shell kernels, not a new
-- address or coefficient carrier. This equality covers arbitrary signed
-- readouts and is independent of the order in which queries are demanded.
advanceSuffix : List ShellKernel → Table → Table
advanceSuffix [] xs = xs
advanceSuffix (K ∷ Ks) xs = advanceSuffix Ks (advance K xs)

pullSuffix : List ShellKernel → Readout → Readout
pullSuffix [] F = F
pullSuffix (K ∷ Ks) F = pull K (pullSuffix Ks F)

suffixExact : ∀ Ks xs F →
  eval (advanceSuffix Ks xs) F ≡ eval xs (pullSuffix Ks F)
suffixExact [] xs F = refl
suffixExact (K ∷ Ks) xs F =
  trans (suffixExact Ks (advance K xs) F)
    (advanceExact K xs (pullSuffix Ks F))

childSuffixExact : ∀ K Ks xs F →
  eval (advanceSuffix Ks (advance K xs)) F ≡
    eval (advance K xs) (pullSuffix Ks F)
childSuffixExact K Ks xs F = suffixExact Ks (advance K xs) F

-- Source-level attachment to the actual native forward table and
-- factor contraction; the runtime cache represents pullSuffix.
nativePrefixSuffixExact : ∀ {n} (c : Cylinder n) (f g : Factors n) Ks F →
  eval (advanceSuffix Ks (table c f g)) F ≡
    contract c f g (pullSuffix Ks F)
nativePrefixSuffixExact c f g Ks F =
  trans (suffixExact Ks (table c f g) F)
    (tableExact c f g (pullSuffix Ks F))

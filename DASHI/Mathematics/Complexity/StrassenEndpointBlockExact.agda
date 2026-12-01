module DASHI.Mathematics.Complexity.StrassenEndpointBlockExact where

-- Reverse solve the original multiplyMatrix endpoint entrywise.
-- Scalar products may commute, but BLOCK products never commute.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Rational using (ℚ; 0ℚ; _-_; _*_) renaming (_+_ to _+q_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicTreeGaugeCanonicalFreeBasisExact as F
import DASHI.Physics.YangMills.BalabanClayGate4FiniteCoordinateMatrixEquivalenceExact as M
import DASHI.Physics.YangMills.BalabanClayGate4FiniteCoordinateMatrixCompositionExact as C
import DASHI.Mathematics.Complexity.FiniteCoordinateLPDualGapExact as Q
import DASHI.Mathematics.Complexity.RecursiveStrassenCoordinateExact as R

open R using (Mat; Blocks; block; append; mapV; zipV; add; sub; joinBlocks)

mul : ∀ {n} → Mat n → Mat n → Mat n
mul = C.multiplyMatrix Q.laws

entry : ∀ {n} → Mat n → F.Fin n → F.Fin n → ℚ
entry a i j = F.lookupVec (F.lookupVec a i) j

column : ∀ {n} → Mat n → F.Fin n → F.Vec ℚ n
column a j = mapV (λ r → F.lookupVec r j) a

lookupMap : ∀ {A B n} (f : A → B) (a : F.Vec A n) i →
  F.lookupVec (mapV f a) i ≡ f (F.lookupVec a i)
lookupMap f (a F.v∷ as) F.fzero = refl
lookupMap f (a F.v∷ as) (F.fsuc i) = lookupMap f as i

lookupZip : ∀ {A B D n} (f : A → B → D) (a : F.Vec A n) (b : F.Vec B n) i →
  F.lookupVec (zipV f a b) i ≡ f (F.lookupVec a i) (F.lookupVec b i)
lookupZip f (a F.v∷ as) (b F.v∷ bs) F.fzero = refl
lookupZip f (a F.v∷ as) (b F.v∷ bs) (F.fsuc i) = lookupZip f as bs i

lookupScale : ∀ {n} x (a : F.Vec ℚ n) i →
  F.lookupVec (C.scaleVec Q.laws x a) i ≡ x * F.lookupVec a i
lookupScale x (a F.v∷ as) F.fzero = refl
lookupScale x (a F.v∷ as) (F.fsuc i) = lookupScale x as i

lookupZero : ∀ {n} (i : F.Fin n) →
  F.lookupVec (M.zeroVec Q.algebra n) i ≡ 0ℚ
lookupZero F.fzero = refl
lookupZero (F.fsuc i) = lookupZero i

rowEntry : ∀ {m n} (a : F.Vec ℚ m) (b : F.Vec (F.Vec ℚ n) m) j →
  F.lookupVec (C.rowTimesMatrix Q.laws a b) j ≡
  Q.dot a (mapV (λ r → F.lookupVec r j) b)
rowEntry F.vnil F.vnil j = lookupZero j
rowEntry (x F.v∷ xs) (r F.v∷ rs) j =
  trans (M.lookupAddVec Q.algebra (C.scaleVec Q.laws x r)
    (C.rowTimesMatrix Q.laws xs rs) j)
    (cong₂ _+q_ (lookupScale x r j) (rowEntry xs rs j))

mulEntry : ∀ {n} (a b : Mat n) i j →
  entry (mul a b) i j ≡ Q.dot (F.lookupVec a i) (column b j)
mulEntry a b i j =
  trans (cong (λ row → F.lookupVec row j) (C.lookupMultiplyRows Q.laws a b i))
    (rowEntry (F.lookupVec a i) b j)

addEntry : ∀ {n} (a b : Mat n) i j →
  entry (add a b) i j ≡ entry a i j +q entry b i j
addEntry a b i j =
  trans (cong (λ row → F.lookupVec row j) (M.lookupAddMatrix Q.algebra a b i))
    (M.lookupAddVec Q.algebra (F.lookupVec a i) (F.lookupVec b i) j)

subEntry : ∀ {n} (a b : Mat n) i j →
  entry (sub a b) i j ≡ entry a i j - entry b i j
subEntry a b i j =
  trans (cong (λ row → F.lookupVec row j) (lookupZip Q.sub a b i))
    (subLookup (F.lookupVec a i) (F.lookupVec b i) j)
  where
  subLookup : ∀ {n} (a b : F.Vec ℚ n) i →
    F.lookupVec (Q.sub a b) i ≡ F.lookupVec a i - F.lookupVec b i
  subLookup (a F.v∷ as) (b F.v∷ bs) F.fzero = refl
  subLookup (a F.v∷ as) (b F.v∷ bs) (F.fsuc i) = subLookup as bs i

dotAddRightStep : ∀ a b c x y →
  a * (b +q c) +q (x +q y) ≡ (a * b +q x) +q (a * c +q y)
dotAddRightStep = Ring.solve-∀

dotAddRight : ∀ {n} (a b c : F.Vec ℚ n) →
  Q.dot a (M.addVec Q.algebra b c) ≡ Q.dot a b +q Q.dot a c
dotAddRight F.vnil F.vnil F.vnil = refl
dotAddRight (a F.v∷ as) (b F.v∷ bs) (c F.v∷ cs)
  rewrite dotAddRight as bs cs =
  dotAddRightStep a b c (Q.dot as bs) (Q.dot as cs)

columnAdd : ∀ {n} (a b : Mat n) j →
  column (add a b) j ≡ M.addVec Q.algebra (column a j) (column b j)
columnAdd a b j = M.vecExt (λ i →
  trans (lookupMap (λ r → F.lookupVec r j) (add a b) i)
    (trans (addEntry a b i j)
      (sym (trans (M.lookupAddVec Q.algebra (column a j) (column b j) i)
        (cong₂ _+q_ (lookupMap (λ r → F.lookupVec r j) a i)
                     (lookupMap (λ r → F.lookupVec r j) b i))))))

columnSub : ∀ {n} (a b : Mat n) j →
  column (sub a b) j ≡ Q.sub (column a j) (column b j)
columnSub a b j = M.vecExt (λ i →
  trans (lookupMap (λ r → F.lookupVec r j) (sub a b) i)
    (trans (subEntry a b i j)
      (sym (trans (subLookup (column a j) (column b j) i)
        (cong₂ _-_ (lookupMap (λ r → F.lookupVec r j) a i)
                    (lookupMap (λ r → F.lookupVec r j) b i))))))
  where
  subLookup : ∀ {n} (a b : F.Vec ℚ n) i →
    F.lookupVec (Q.sub a b) i ≡ F.lookupVec a i - F.lookupVec b i
  subLookup (a F.v∷ as) (b F.v∷ bs) F.fzero = refl
  subLookup (a F.v∷ as) (b F.v∷ bs) (F.fsuc i) = subLookup as bs i

-- Ordered bilinear expansion. The product order is retained.
mulAddLeftEntry : ∀ {n} (a b c : Mat n) i j →
  entry (mul (add a b) c) i j ≡ entry (mul a c) i j +q entry (mul b c) i j
mulAddLeftEntry a b c i j =
  trans (mulEntry (add a b) c i j)
    (trans (cong (λ row → Q.dot row (column c j)) (M.lookupAddMatrix Q.algebra a b i))
      (trans (M.dotAddLeft Q.algebra (F.lookupVec a i) (F.lookupVec b i) (column c j))
        (cong₂ _+q_ (sym (mulEntry a c i j)) (sym (mulEntry b c i j)))))

mulSubLeftEntry : ∀ {n} (a b c : Mat n) i j →
  entry (mul (sub a b) c) i j ≡ entry (mul a c) i j - entry (mul b c) i j
mulSubLeftEntry a b c i j =
  trans (mulEntry (sub a b) c i j)
    (trans (cong (λ row → Q.dot row (column c j)) (lookupZip Q.sub a b i))
      (trans (Q.dotSubLeft (F.lookupVec a i) (F.lookupVec b i) (column c j))
        (cong₂ _-_ (sym (mulEntry a c i j)) (sym (mulEntry b c i j)))))

mulAddRightEntry : ∀ {n} (a b c : Mat n) i j →
  entry (mul a (add b c)) i j ≡ entry (mul a b) i j +q entry (mul a c) i j
mulAddRightEntry a b c i j =
  trans (mulEntry a (add b c) i j)
    (trans (cong (Q.dot (F.lookupVec a i)) (columnAdd b c j))
      (trans (dotAddRight (F.lookupVec a i) (column b j) (column c j))
        (cong₂ _+q_ (sym (mulEntry a b i j)) (sym (mulEntry a c i j)))))

mulSubRightEntry : ∀ {n} (a b c : Mat n) i j →
  entry (mul a (sub b c)) i j ≡ entry (mul a b) i j - entry (mul a c) i j
mulSubRightEntry a b c i j =
  trans (mulEntry a (sub b c) i j)
    (trans (cong (Q.dot (F.lookupVec a i)) (columnSub b c j))
      (trans (Q.dotSubRight (F.lookupVec a i) (column b j) (column c j))
        (cong₂ _-_ (sym (mulEntry a b i j)) (sym (mulEntry a c i j)))))

-- Scalar linear normalization after ordered products have been named.
r11 : ∀ ae ah de dh dg bh bg →
  (((ae +q ah) +q (de +q dh)) +q (dg - de)) - (ah +q bh) +q
  ((bg +q bh) - (dg +q dh)) ≡ ae +q bg
r11 = Ring.solve-∀
r12 : ∀ af ah bh → (af - ah) +q (ah +q bh) ≡ af +q bh
r12 = Ring.solve-∀
r21 : ∀ ce de dg → (ce +q de) +q (dg - de) ≡ ce +q dg
r21 = Ring.solve-∀
r22 : ∀ ae ah de dh ce af cf →
  (((ae +q ah) +q (de +q dh)) - (ce +q de)) +q (af - ah) +q
  ((ce +q cf) - (ae +q af)) ≡ cf +q dh
r22 = Ring.solve-∀

denseBlocks : ∀ {n} → Blocks n → Blocks n → Blocks n
denseBlocks (block a b c d) (block e f g h) =
  block (add (mul a e) (mul b g)) (add (mul a f) (mul b h))
        (add (mul c e) (mul d g)) (add (mul c f) (mul d h))

sevenBlocks : ∀ {n} → Blocks n → Blocks n → Blocks n
sevenBlocks (block a b c d) (block e f g h) =
  let p = mul (add a d) (add e h)
      q = mul (add c d) e
      r = mul a (sub f h)
      s = mul d (sub g e)
      t = mul (add a b) h
      u = mul (sub c a) (add e f)
      v = mul (sub b d) (add g h)
  in block (add (sub (add p s) t) v) (add r t)
           (add q s) (add (add (sub p q) r) u)

matrixExt : ∀ {n} {a b : Mat n} →
  (∀ i j → entry a i j ≡ entry b i j) → a ≡ b
matrixExt p = M.vecExt (λ i → M.vecExt (p i))

sevenEqualsDense : ∀ {n} (A B : Blocks n) → sevenBlocks A B ≡ denseBlocks A B
sevenEqualsDense (block a b c d) (block e f g h) =
  cong₄ block (matrixExt eq11) (matrixExt eq12) (matrixExt eq21) (matrixExt eq22)
  where
  cong₄ : ∀ {A B C D E : Set} (f : A → B → C → D → E)
    {a a' b b' c c' d d'} → a ≡ a' → b ≡ b' → c ≡ c' → d ≡ d' →
    f a b c d ≡ f a' b' c' d'
  cong₄ f refl refl refl refl = refl
  eq11 : ∀ i j →
    entry (Blocks.a (sevenBlocks (block a b c d) (block e f g h))) i j ≡
    entry (add (mul a e) (mul b g)) i j
  eq11 i j
    rewrite addEntry (sub (add (mul (add a d) (add e h)) (mul d (sub g e))) (mul (add a b) h)) (mul (sub b d) (add g h)) i j
          | subEntry (add (mul (add a d) (add e h)) (mul d (sub g e))) (mul (add a b) h) i j
          | addEntry (mul (add a d) (add e h)) (mul d (sub g e)) i j
          | mulAddLeftEntry a d (add e h) i j
          | mulAddRightEntry a e h i j | mulAddRightEntry d e h i j
          | mulSubRightEntry d g e i j | mulAddLeftEntry a b h i j
          | mulSubLeftEntry b d (add g h) i j
          | mulAddRightEntry b g h i j | mulAddRightEntry d g h i j
          | addEntry (mul a e) (mul b g) i j =
    r11 (entry (mul a e) i j) (entry (mul a h) i j) (entry (mul d e) i j)
      (entry (mul d h) i j) (entry (mul d g) i j) (entry (mul b h) i j) (entry (mul b g) i j)
  eq12 : ∀ i j →
    entry (Blocks.b (sevenBlocks (block a b c d) (block e f g h))) i j ≡
    entry (add (mul a f) (mul b h)) i j
  eq12 i j rewrite addEntry (mul a (sub f h)) (mul (add a b) h) i j
                  | mulSubRightEntry a f h i j | mulAddLeftEntry a b h i j
                  | addEntry (mul a f) (mul b h) i j =
    r12 (entry (mul a f) i j) (entry (mul a h) i j) (entry (mul b h) i j)
  eq21 : ∀ i j →
    entry (Blocks.c (sevenBlocks (block a b c d) (block e f g h))) i j ≡
    entry (add (mul c e) (mul d g)) i j
  eq21 i j rewrite addEntry (mul (add c d) e) (mul d (sub g e)) i j
                  | mulAddLeftEntry c d e i j | mulSubRightEntry d g e i j
                  | addEntry (mul c e) (mul d g) i j =
    r21 (entry (mul c e) i j) (entry (mul d e) i j) (entry (mul d g) i j)
  eq22 : ∀ i j →
    entry (Blocks.d (sevenBlocks (block a b c d) (block e f g h))) i j ≡
    entry (add (mul c f) (mul d h)) i j
  eq22 i j
    rewrite addEntry (add (sub (mul (add a d) (add e h)) (mul (add c d) e)) (mul a (sub f h))) (mul (sub c a) (add e f)) i j
          | addEntry (sub (mul (add a d) (add e h)) (mul (add c d) e)) (mul a (sub f h)) i j
          | subEntry (mul (add a d) (add e h)) (mul (add c d) e) i j
          | mulAddLeftEntry a d (add e h) i j
          | mulAddRightEntry a e h i j | mulAddRightEntry d e h i j
          | mulAddLeftEntry c d e i j | mulSubRightEntry a f h i j
          | mulSubLeftEntry c a (add e f) i j
          | mulAddRightEntry c e f i j | mulAddRightEntry a e f i j
          | addEntry (mul c f) (mul d h) i j =
    r22 (entry (mul a e) i j) (entry (mul a h) i j) (entry (mul d e) i j)
      (entry (mul d h) i j) (entry (mul c e) i j) (entry (mul a f) i j) (entry (mul c f) i j)

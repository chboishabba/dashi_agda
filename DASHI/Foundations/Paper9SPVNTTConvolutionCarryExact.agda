module DASHI.Foundations.Paper9SPVNTTConvolutionCarryExact where

-- Classical finite polynomial multiplication, on the actual unsigned
-- coefficient pairs. Existing spectral/CRT/grouped carry owners reused.
open import DASHI.Core.Prelude
open import Relation.Nullary using (yes; no)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
open import Data.Nat.DivMod using (_%_)
open import Data.Nat.Primality using (Prime)
import DASHI.Foundations.Paper9SPVNTTPrimeFieldExact as F
import DASHI.Foundations.Paper9SPVNTTCRTExact as CRT
import DASHI.Foundations.Paper9SPVNTTGroupedCarryExact as G
import DASHI.Foundations.Paper9SPVCarryPrefixExact as C

sumN : Nat → (Nat → Nat) → Nat
sumN zero f = zero
sumN (suc n) f = sumN n f + f n

sumCong : ∀ n f g → (∀ i → i < n → f i ≡ g i) → sumN n f ≡ sumN n g
sumCong zero f g eq = refl
sumCong (suc n) f g eq =
  cong₂ _+_ (sumCong n f g (λ i lt → eq i (≤-trans lt (n≤1+n n)))) (eq n ≤-refl)

sumZero : ∀ n → sumN n (λ _ → zero) ≡ zero
sumZero zero = refl
sumZero (suc n) rewrite sumZero n = refl

sumAdd : ∀ n f g → sumN n (λ i → f i + g i) ≡ sumN n f + sumN n g
sumAdd zero f g = refl
sumAdd (suc n) f g rewrite sumAdd n f g =
  solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d))
    refl (sumN n f) (sumN n g) (f n) (g n)

sumScale : ∀ n s f → sumN n f * s ≡ sumN n (λ i → f i * s)
sumScale zero s f = refl
sumScale (suc n) s f =
  trans (solve 3 (λ a b s → (a :+ b) :* s := a :* s :+ b :* s)
    refl (sumN n f) (f n) s)
    (cong (_+ f n * s) (sumScale n s f))

sumSwap : ∀ m n f → sumN m (λ i → sumN n (f i)) ≡ sumN n (λ j → sumN m (λ i → f i j))
sumSwap zero n f = sym (sumZero n)
sumSwap (suc m) n f =
  trans (cong (_+ sumN n (f m)) (sumSwap m n f))
    (sym (sumAdd n (λ j → sumN m (λ i → f i j)) (f m)))

sumProduct : ∀ m l f g → sumN m f * sumN l g ≡ sumN m (λ i → sumN l (λ j → f i * g j))
sumProduct m l f g =
  trans (sumScale m (sumN l g) f)
    (sumCong m _ _ (λ i _ →
      trans (*-comm (f i) (sumN l g))
        (trans (sumScale l (f i) g)
          (sumCong l _ _ (λ j _ → *-comm (g j) (f i))))))

pick : Nat → Nat → Nat → Nat
pick a b v with a ≟ b
... | yes _ = v
... | no _ = zero

pickSame : ∀ a v → pick a a v ≡ v
pickSame a v with a ≟ a
... | yes _ = refl
... | no bad = ⊥-elim (bad refl)

pickOther : ∀ a b v → (a ≡ b → ⊥) → pick a b v ≡ zero
pickOther a b v neq with a ≟ b
... | yes eq = ⊥-elim (neq eq)
... | no _ = refl

pickScale : ∀ a b v s → pick a b v * s ≡ pick a b (v * s)
pickScale a b v s with a ≟ b
... | yes _ = refl
... | no _ = refl

sumMiss : ∀ n t f → n ≤ t → sumN n (λ j → pick t j (f j)) ≡ zero
sumMiss zero t f bound = refl
sumMiss (suc n) t f bound =
  trans (cong₂ _+_ (sumMiss n t f (≤-trans (n≤1+n n) bound))
    (pickOther t n (f n) (λ eq → <-irrefl refl (subst (suc n ≤_) eq bound)))) refl

sumPick : ∀ n t f → t < n → sumN n (λ j → pick t j (f j)) ≡ f t
sumPick zero t f ()
sumPick (suc n) t f (s≤s bound) with t ≟ n
... | yes refl =
  cong₂ _+_ (sumMiss n n f ≤-refl) (pickSame n (f n))
... | no neq =
  trans (cong₂ _+_ (sumPick n t f (≤∧≢⇒< bound neq)) (pickOther t n (f n) neq))
    (+-identityʳ (f t))

coefficient : Nat → Nat → (Nat → Nat) → (Nat → Nat) → Nat → Nat
coefficient m l f g t = sumN m (λ i → sumN l (λ j → pick (i + j) t (f i * g j)))

rowPick : ∀ i j t v → i ≤ t → pick (i + j) t v ≡ pick (t ∸ i) j v
rowPick i j t v bound with (i + j) ≟ t | (t ∸ i) ≟ j
... | yes _ | yes _ = refl
... | no _ | no _ = refl
... | yes eq | no bad =
  ⊥-elim (bad (sym (+-cancelˡ-≡ i (trans eq (sym (m+[n∸m]≡n bound))))))
... | no bad | yes eq =
  ⊥-elim (bad (trans (cong (i +_) (sym eq)) (m+[n∸m]≡n bound)))

rowBound : ∀ l i t a g d → a ≤ d → (∀ j → j < l → g j ≤ d) →
  sumN l (λ j → pick (i + j) t (a * g j)) ≤ d * d
rowBound l i t a g d ab gb with i ≤? t
... | no bad =
  subst (_≤ d * d) (sym (trans
    (sumCong l _ (λ _ → zero) (λ j _ → pickOther (i + j) t (a * g j)
      (λ eq → bad (subst (i ≤_) eq (m≤m+n i j))))) (sumZero l))) z≤n
... | yes bound with t ∸ i <? l
...   | yes inside =
  subst (_≤ d * d) (sym (trans (sumCong l _ _ (λ j _ → rowPick i j t (a * g j) bound))
    (sumPick l (t ∸ i) (λ j → a * g j) inside))) (*-mono-≤ ab (gb (t ∸ i) inside))
...   | no outside =
  subst (_≤ d * d) (sym (trans (sumCong l _ _ (λ j _ → rowPick i j t (a * g j) bound))
    (sumMiss l (t ∸ i) (λ j → a * g j) (≮⇒≥ outside)))) z≤n

sumBound : ∀ n f bound → (∀ i → i < n → f i ≤ bound) → sumN n f ≤ n * bound
sumBound zero f bound h = z≤n
sumBound (suc n) f bound h =
  subst (sumN n f + f n ≤_) (+-comm (n * bound) bound)
    (+-mono-≤ (sumBound n f bound (λ i lt → h i (≤-trans lt (n≤1+n n)))) (h n ≤-refl))

coefficientBound : ∀ m l f g t d →
  (∀ i → i < m → f i ≤ d) → (∀ j → j < l → g j ≤ d) →
  coefficient m l f g t ≤ m * (d * d)
coefficientBound m l f g t d fb gb =
  sumBound m _ (d * d) (λ i ib → rowBound l i t (f i) g d (fb i ib) gb)

coefficientSwap : ∀ m l f g t → coefficient m l f g t ≡ coefficient l m g f t
coefficientSwap m l f g t =
  trans (sumSwap m l (λ i j → pick (i + j) t (f i * g j)))
    (sumCong l _ _ (λ j _ → sumCong m _ _ (λ i _ →
      cong₂ (λ a v → pick a t v) (+-comm i j) (*-comm (f i) (g j)))))

coefficientBoundRight : ∀ m l f g t d →
  (∀ i → i < m → f i ≤ d) → (∀ j → j < l → g j ≤ d) →
  coefficient m l f g t ≤ l * (d * d)
coefficientBoundRight m l f g t d fb gb =
  subst (_≤ l * (d * d)) (sym (coefficientSwap m l f g t)) (coefficientBound l m g f t d gb fb)

weighted : Nat → Nat → (Nat → Nat) → Nat
weighted r n f = sumN n (λ i → f i * r ^ i)

-- Move the actual selected pairs through the finite sum, then collapse
-- each coefficient's unique address. No cyclic or double-count alias.
weightedConvolution : ∀ r n m l f g →
  (∀ i j → i < m → j < l → i + j < n) →
  weighted r n (coefficient m l f g) ≡ weighted r m f * weighted r l g
weightedConvolution r n m l f g padded =
  trans (sumCong n _ _ (λ t _ →
    trans (sumScale m (r ^ t) (λ i → sumN l (λ j → pick (i + j) t (f i * g j))))
      (sumCong m _ _ (λ i _ → sumScale l (r ^ t) (λ j → pick (i + j) t (f i * g j))))))
    (trans (sumSwap n m (λ t i → sumN l (λ j → pick (i + j) t (f i * g j) * r ^ t)))
      (trans (sumCong m _ _ (λ i ib →
        trans (sumSwap n l (λ t j → pick (i + j) t (f i * g j) * r ^ t))
          (sumCong l _ _ (λ j jb →
            trans (sumCong n _ _ (λ t _ → pickScale (i + j) t (f i * g j) (r ^ t)))
              (sumPick n (i + j) (λ t → (f i * g j) * r ^ t) (padded i j ib jb))))))
        (trans (sumCong m _ _ (λ i _ → sumCong l _ _ (λ j _ →
          trans (cong ((f i * g j) *_) (^-distribˡ-+-* r i j))
            (solve 4 (λ a b x y → (a :* b) :* (x :* y) := (a :* x) :* (b :* y))
              refl (f i) (g j) (r ^ i) (r ^ j)))))
          (sym (sumProduct m l (λ i → f i * r ^ i) (λ j → g j * r ^ j))))))

tabulate : Nat → (Nat → Nat) → List Nat
tabulate zero f = []
tabulate (suc n) f = f zero ∷ tabulate n (λ i → f (suc i))

sumShift : ∀ n f → sumN (suc n) f ≡ f zero + sumN n (λ i → f (suc i))
sumShift zero f = sym (+-identityʳ (f zero))
sumShift (suc n) f =
  trans (cong (_+ f (suc n)) (sumShift n f))
    (+-assoc (f zero) (sumN n (λ i → f (suc i))) (f (suc n)))

tabulateValue : ∀ r n f → G.eval r (tabulate n f) ≡ weighted r n f
tabulateValue r zero f = refl
tabulateValue r (suc n) f =
  trans (cong (λ v → f zero + r * v) (tabulateValue r n (λ i → f (suc i))))
    (trans (cong (f zero +_) (*-comm r (weighted r n (λ i → f (suc i)))))
      (trans (cong (f zero +_) (sumScale n r (λ i → f (suc i) * r ^ i)))
        (trans (cong (f zero +_) (sumCong n _ _ (λ i _ →
          trans (*-assoc (f (suc i)) (r ^ i) r)
            (cong (f (suc i) *_) (*-comm (r ^ i) r)))))
          (trans (cong (_+ sumN n (λ i → f (suc i) * r ^ suc i))
            (sym (*-identityʳ (f zero))))
            (sym (sumShift n (λ i → f i * r ^ i)))))))

-- Full integer result from the exact coefficient array. The final
-- carry cell is kept in the mathematical representation; the native
-- fixed-width output must prove its extra high cell is zero.
groupedProduct : ∀ n m l f g →
  (∀ i j → i < m → j < l → i + j < n) →
  C.value 4294967295 (C.normalize 4294967295
      (G.group 65536 (tabulate n (coefficient m l f g))) zero)
    ≡ weighted 65536 m f * weighted 65536 l g
groupedProduct n m l f g padded =
  trans (sym (C.reassemble 4294967295 (G.group 65536 (tabulate n (coefficient m l f g))) zero))
    (trans (+-identityʳ _)
      (trans (sym (G.grouped32 (tabulate n (coefficient m l f g))))
        (trans (tabulateValue 65536 n (coefficient m l f g))
          (weightedConvolution 65536 n m l f g padded))))

-- Instantiate the same selected-pair integer coefficient in either
-- concrete prime lane. No additional residue-convolution assumption.
module Lane (pPred : Nat) (prime : Prime (suc (suc pPred))) where
  open F.Field pPred prime hiding (coefficient)

  sumDecode : ∀ n f → NTT.sum n (λ i → decode (f i)) ≡ decode (sumN n f)
  sumDecode zero f = refl
  sumDecode (suc n) f =
    trans (cong (λ x → addR x (decode (f n))) (sumDecode n f))
      (addHom (sumN n f) (f n))

  noPositiveGap : ∀ a k → a ≡ a + suc k → ⊥
  noPositiveGap a k eq = impossible (+-cancelˡ-≡ a (trans (+-identityʳ a) eq))
    where
    impossible : zero ≡ suc k → ⊥
    impossible ()

  termDecode : ∀ i j t a b →
    mulR (NTT.indicator (i + j) t) (mulR (decode a) (decode b)) ≡ decode (pick (i + j) t (a * b))
  termDecode i j t a b with NTT.compareGap (i + j) t
  ... | NTT.equal eq =
    trans (mulOne (mulR (decode a) (decode b)))
      (trans (mulHom a b) (cong decode (sym (pickEq eq))))
    where
    pickEq : i + j ≡ t → pick (i + j) t (a * b) ≡ a * b
    pickEq refl = pickSame (i + j) (a * b)
  ... | NTT.below k eq =
    trans (mulZero (mulR (decode a) (decode b)))
      (cong decode (sym (pickOther (i + j) t (a * b) (λ same →
        noPositiveGap (i + j) k (trans same eq)))))
  ... | NTT.above k eq =
    trans (mulZero (mulR (decode a) (decode b)))
      (cong decode (sym (pickOther (i + j) t (a * b) (λ same →
        noPositiveGap t k (trans (sym same) eq)))))

  coefficientReadout : ∀ b (stage : Stage b) m l f g t →
    t < NTT.D b → m + l ≤ suc (NTT.D b) →
    NTT.inverseProduct (NTT.D b) m l (normalizer stage) (root stage) (inverse stage)
      (λ i → decode (f i)) (λ j → decode (g j)) t ≡ decode (coefficient m l f g t)
  coefficientReadout b stage m l f g t tb shape =
    trans (F.Field.coefficient pPred prime b stage m l (λ i → decode (f i)) (λ j → decode (g j)) t tb shape)
      (trans (NTT.sumCong m _ _ (λ i →
        trans (NTT.sumCong l _ _ (λ j → termDecode i j t (f i) (g j)))
          (sumDecode l (λ j → pick (i + j) t (f i * g j)))))
        (sumDecode m (λ i → sumN l (λ j → pick (i + j) t (f i * g j)))))

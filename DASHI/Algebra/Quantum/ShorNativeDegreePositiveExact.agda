module DASHI.Algebra.Quantum.ShorNativeDegreePositiveExact where

-- Classical Euler divisor-count partition, on the ORIGINAL divides
-- test and degreePrefix. No cyclotomic degree or positivity premise.
-- Finite reindexing uses positive indices 1..N and reduced fractions.
open import DASHI.Core.Prelude
open import Data.Nat.Base using (NonZero; nonZero; ≢-nonZero)
open import Relation.Nullary using (Dec; yes; no)
import Data.Nat.GCD as G
import Data.Nat.Divisibility as Div
import Data.Nat.DivMod as DM
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact using (divides)
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicDivisorIndexExact using (soundDivides; completeDivides)
open import DASHI.Algebra.Quantum.ShorNativeAllOrderFamilyExact using
  (nativeDegree; DegreeLaw; DegreeUniqueness; degreePrefix; selfDivides)
open import DASHI.Algebra.Quantum.ShorNativeBinomialApartExact using (predLe)

-- Sum over positive numbers, presented by predecessor.
sum : Nat → (Nat → Nat) → Nat
sum zero f = zero
sum (suc k) f = f k + sum k f

point : ∀ n f g → (∀ k → k < n → f k ≡ g k) → sum n f ≡ sum n g
point zero f g h = refl
point (suc n) f g h = cong₂ _+_ (h n ≤-refl)
  (point n f g (λ k lt → h k (≤-trans lt (n≤1+n n))))

zeros : ∀ n → sum n (λ _ → zero) ≡ zero
zeros zero = refl
zeros (suc n) = zeros n

ones : ∀ n → sum n (λ _ → 1) ≡ n
ones zero = refl
ones (suc n) = cong suc (ones n)

sumAdd : ∀ n f g → sum n (λ k → f k + g k) ≡ sum n f + sum n g
sumAdd zero f g = refl
sumAdd (suc n) f g rewrite sumAdd n f g =
  trans (+-assoc (f n) (g n) (sum n f + sum n g))
    (trans (cong (f n +_) (sym (+-assoc (g n) (sum n f) (sum n g))))
      (trans (cong (λ t → f n + (t + sum n g)) (+-comm (g n) (sum n f)))
        (trans (cong (f n +_) (+-assoc (sum n f) (g n) (sum n g)))
          (sym (+-assoc (f n) (sum n f) (g n + sum n g))))))

swap : ∀ m n f → sum m (λ x → sum n (f x)) ≡ sum n (λ y → sum m (λ x → f x y))
swap zero n f = sym (zeros n)
swap (suc m) n f = trans (cong (sum n (f m) +_) (swap m n f))
  (sym (sumAdd n (f m) (λ y → sum m (λ x → f x y))))

delta : Nat → Nat → Nat
delta x y with x ≟ y
... | yes _ = 1
... | no _ = zero

deltaSame : ∀ x → delta x x ≡ 1
deltaSame x with x ≟ x
... | yes _ = refl
... | no h = ⊥-elim (h refl)

deltaApart : ∀ x y → ¬ (x ≡ y) → delta x y ≡ zero
deltaApart x y ne with x ≟ y
... | yes h = ⊥-elim (ne h)
... | no _ = refl

deltaSum : ∀ n x → x < n → sum n (delta x) ≡ 1
deltaSum zero x ()
deltaSum (suc n) x le with x ≟ n
... | yes refl = trans (cong₂ _+_ (deltaSame n)
  (trans (point n (delta n) (λ _ → zero) (λ k lt →
    deltaApart n k (λ eq → <⇒≱ lt (≤-reflexive eq)))) (zeros n))) refl
... | no ne = trans (cong₂ _+_ (deltaApart x n ne)
  (deltaSum n x (≤∧≢⇒< (predLe le) ne))) refl

bit : ∀ {P : Set} → Dec P → Nat
bit (yes _) = 1
bit (no _) = zero

bitYes : ∀ {P : Set} (d : Dec P) → P → bit d ≡ 1
bitYes (yes _) p = refl
bitYes (no ne) p = ⊥-elim (ne p)

bitNo : ∀ {P : Set} (d : Dec P) → ¬ P → bit d ≡ zero
bitNo (yes p) ne = ⊥-elim (ne p)
bitNo (no _) ne = refl

coprimeBit : Nat → Nat → Nat
coprimeBit d k = bit (G.gcd (suc k) (suc d) ≟ 1)

phi : Nat → Nat
phi d = sum (suc d) (coprimeBit d)

sumPositive : ∀ n f k → k < n → f k ≡ 1 → 0 < sum n f
sumPositive zero f k ()
sumPositive (suc n) f k le eq with k ≟ n
... | yes refl rewrite eq = s≤s z≤n
... | no ne = ≤-trans (sumPositive n f k (≤∧≢⇒< (predLe le) ne) eq)
  (m≤n+m (sum n f) (f n))

phiPositive : ∀ d → 0 < phi d
phiPositive d = sumPositive (suc d) (coprimeBit d) zero (s≤s z≤n)
  (bitYes _ (G.gcd-zeroˡ (suc d)))

module Partition (n : Nat) where
  N = suc n
  quotient : Nat → Nat
  quotient d = DM._/_ N (suc d) {{nonZero}}

  chosen : Nat → Set
  chosen d = divides (suc d) N ≡ true

  chosen? : ∀ d → Dec (chosen d)
  chosen? d with divides (suc d) N in h
  ... | true = yes h
  ... | false = no (λ ())

  quotientExact : ∀ d → chosen d → N ≡ quotient d * suc d
  quotientExact d h with soundDivides d N h
  ... | q , eq = trans eq (cong (_* suc d)
    (sym (Div.n/m≡quotient (Div.divides q eq))))

  quotientNZ : ∀ d → chosen d → NonZero (quotient d)
  quotientNZ d h = ≢-nonZero (λ eq →
    impossible (trans (quotientExact d h) (cong (_* suc d) eq)))
    where
      impossible : N ≡ zero → ⊥
      impossible ()

  Good : Nat → Nat → Set
  Good d k = chosen d × ((suc k ≤ suc d) × (G.gcd (suc k) (suc d) ≡ 1))

  good? : ∀ d k → Dec (Good d k)
  good? d k with chosen? d | suc k ≤? suc d | G.gcd (suc k) (suc d) ≟ 1
  ... | yes h | yes le | yes g = yes (h , le , g)
  ... | no ne | _ | _ = no (λ h → ne (fst h))
  ... | yes _ | no ne | _ = no (λ h → ne (fst (snd h)))
  ... | yes _ | yes _ | no ne = no (λ h → ne (snd (snd h)))

  code : Nat → Nat → Nat
  code d k = quotient d * suc k

  codeBound : ∀ d k → Good d k → code d k ≤ N
  codeBound d k (h , le , g) = subst (code d k ≤_) (sym (quotientExact d h))
    (*-monoʳ-≤ (quotient d) le)

  codePositive : ∀ d k → Good d k → 0 < code d k
  codePositive d k (h , le , g) with quotient d in eq
  ... | zero = ⊥-elim (bad (trans (quotientExact d h) (cong (_* suc d) eq)))
    where
      bad : N ≡ zero → ⊥
      bad ()
  ... | suc q = subst (0 <_) (sym (cong (_* suc k) eq)) (s≤s z≤n)

  gcdCode : ∀ d k → Good d k → G.gcd (code d k) N ≡ quotient d
  gcdCode d k (h , le , g) = trans
    (cong (G.gcd (code d k)) (quotientExact d h))
    (trans (sym (G.c*gcd[m,n]≡gcd[cm,cn] (quotient d) (suc k) (suc d)))
      (trans (cong (quotient d *_) g) (*-identityʳ (quotient d))))

  codeInjective : ∀ d k e l → Good d k → Good e l → code d k ≡ code e l →
    (d ≡ e) × (k ≡ l)
  codeInjective d k e l h j eq = de , kl
    where
      qeq : quotient d ≡ quotient e
      qeq = trans (sym (gcdCode d k h))
        (trans (cong (λ x → G.gcd x N) eq) (gcdCode e l j))
      de : d ≡ e
      de = suc-injective (*-cancelˡ-≡ (suc d) (suc e) (quotient d)
        {{quotientNZ d (fst h)}}
        (trans (sym (quotientExact d (fst h)))
          (trans (quotientExact e (fst j)) (cong (_* suc e) (sym qeq)))))
      kl : k ≡ l
      kl = suc-injective (*-cancelˡ-≡ (suc k) (suc l) (quotient d)
        {{quotientNZ d (fst h)}} (trans eq (cong (_* suc l) (sym qeq))))

  -- Every positive x <= N has its own unique reduced fraction.
  decode : ∀ x → suc x ≤ N →
    Σ Nat (λ d → Σ Nat (λ k → Good d k × (suc d ≤ N) × (code d k ≡ suc x)))
  decode x le with G.gcd (suc x) N in ge
  ... | zero = ⊥-elim (G.gcd[m,n]≢0 (suc x) N (inj₂ (λ ())) ge)
  ... | suc g with Div.quotient (G.gcd[m,n]∣m (suc x) N) in ke |
                   Div.quotient (G.gcd[m,n]∣n (suc x) N) in de
  ...   | zero | b = ⊥-elim (badX (trans
      (Div.m∣n⇒n≡quotient*m (G.gcd[m,n]∣m (suc x) N))
      (cong₂ _*_ ke ge)))
    where
      badX : suc x ≡ zero → ⊥
      badX ()
  ...   | suc k | zero = ⊥-elim (badN (trans
      (Div.m∣n⇒n≡quotient*m (G.gcd[m,n]∣n (suc x) N))
      (cong₂ _*_ de ge)))
    where
      badN : N ≡ zero → ⊥
      badN ()
  ...   | suc k | suc d = d , k , (sel , kle , cop) , dle , encoded
    where
      xeq : suc x ≡ suc g * suc k
      xeq = trans (Div.m∣n⇒n≡quotient*m (G.gcd[m,n]∣m (suc x) N))
        (trans (cong₂ _*_ ke ge) (*-comm (suc k) (suc g)))
      neq : N ≡ suc g * suc d
      neq = trans (Div.m∣n⇒n≡quotient*m (G.gcd[m,n]∣n (suc x) N))
        (trans (cong₂ _*_ de ge) (*-comm (suc d) (suc g)))
      sel = completeDivides d N (suc g , neq)
      kle = *-cancelˡ-≤ (suc g) (subst₂≤ xeq neq le)
        where
          subst₂≤ : ∀ {a b c e} → a ≡ c → b ≡ e → a ≤ b → c ≤ e
          subst₂≤ refl refl h = h
      dle = subst (suc d ≤_) (sym neq)
        (subst (suc d ≤_) (*-comm (suc d) (suc g)) (m≤m*n (suc d) (suc g)))
      cop : G.gcd (suc k) (suc d) ≡ 1
      cop = *-cancelˡ-≡ (G.gcd (suc k) (suc d)) 1 (suc g)
        (trans (G.c*gcd[m,n]≡gcd[cm,cn] (suc g) (suc k) (suc d))
          (trans (cong₂ G.gcd (sym xeq) (sym neq))
            (trans ge (sym (*-identityʳ (suc g))))))
      encoded : code d k ≡ suc x
      encoded = trans (cong (_* suc k) (Div.n/m≡quotient (Div.divides (suc g) neq))) (sym xeq)

  term : Nat → Nat → Nat → Nat
  term d k x with good? d k
  ... | no _ = zero
  ... | yes _ = delta (code d k) (suc x)

  termAt : ∀ d k x → Good d k → code d k ≡ suc x → term d k x ≡ 1
  termAt d k x h eq with good? d k
  ... | no ne = ⊥-elim (ne h)
  ... | yes _ rewrite eq = deltaSame (suc x)

  termAway : ∀ d k x → (Good d k → code d k ≡ suc x → ⊥) → term d k x ≡ zero
  termAway d k x ne with good? d k
  ... | no _ = refl
  ... | yes h = deltaApart _ _ (ne h)

  row : Nat → Nat
  row d with chosen? d
  ... | no _ = zero
  ... | yes _ = phi d

  -- First sum in x, obtaining the actual coprime row.
  column : ∀ d k → sum N (term d k) ≡ bit (good? d k)
  column d k with good? d k
  ... | no _ = zeros N
  ... | yes h with code d k in eq
  ...   | zero = ⊥-elim (bad (subst (0 <_) eq (codePositive d k h)))
    where
      bad : 0 < zero → ⊥
      bad ()
  ...   | suc x = trans (point N _ (delta x) (λ y ly → deltaSucc x y))
    (deltaSum N x (subst (_≤ N) eq (codeBound d k h)))
    where
      deltaSucc : ∀ x y → delta (suc x) (suc y) ≡ delta x y
      deltaSucc x y with x ≟ y
      ... | yes refl = trans (deltaSame (suc x)) (sym (deltaSame x))
      ... | no ne = trans (deltaApart (suc x) (suc y) (λ e → ne (suc-injective e)))
        (sym (deltaApart x y ne))

  rowBits : ∀ d m → suc d ≤ m →
    sum m (λ k → bit (good? d k)) ≡ row d
  rowBits d zero ()
  rowBits d (suc m) le with suc d ≟ suc m
  ... | yes refl with chosen? d
  ...   | no ne = trans (point (suc d) _ (λ _ → zero)
      (λ k lt → bitNo _ (λ h → ne (fst h)))) (zeros (suc d))
  ...   | yes h = point (suc d) _ (coprimeBit d) λ k lt → agree k lt h
    where
      agree : ∀ k → k < suc d → chosen d →
        bit (good? d k) ≡ coprimeBit d k
      agree k lt h with G.gcd (suc k) (suc d) ≟ 1
      ... | yes g = bitYes _ (h , lt , g)
      ... | no ne = bitNo _ (λ z → ne (snd (snd z)))
  rowBits d (suc m) le | no ne =
    trans (cong₂ _+_ (bitNo _ (λ h → ne (≤-antisym le (fst (snd h)))))
      (rowBits d m (≤∧≢⇒< le ne))) refl

  -- The second summation order sees exactly one pair per x.
  single : ∀ x → x < N → sum N (λ d → sum N (λ k → term d k x)) ≡ 1
  single x lx with decode x lx
  ... | d , k , h , ld , eq =
    trans (point N _ (delta d) rowUnique) (deltaSum N d ld)
    where
      lk : k < N
      lk = ≤-trans (fst (snd h)) ld
      rowUnique : ∀ e → e < N → sum N (λ l → term e l x) ≡ delta d e
      rowUnique e le with d ≟ e
      ... | yes refl = trans (point N _ (delta k) (λ l ll → termUnique l))
        (trans (deltaSum N k lk) (sym (deltaSame d)))
        where
          termUnique : ∀ l → term d l x ≡ delta k l
          termUnique l with k ≟ l
          ... | yes refl = trans (termAt d k x h eq) (sym (deltaSame k))
          ... | no ne = trans (termAway d l x (λ j ej →
            ne (snd (codeInjective d k d l h j (trans eq (sym ej))))))
            (sym (deltaApart k l ne))
      ... | no ne = trans (point N _ (λ _ → zero) (λ l ll →
        termAway e l x (λ j ej → ne (fst (codeInjective d k e l h j (trans eq (sym ej)))))))
        (trans (zeros N) (sym (deltaApart d e ne)))

  rowDegree : ∀ m → sum m row ≡ degreePrefix phi N m
  rowDegree zero = refl
  rowDegree (suc m) with divides (suc m) N in eq
  ... | false with chosen? m
  ...   | yes h = ⊥-elim (bad (trans (sym eq) h))
    where
      bad : false ≡ true → ⊥
      bad ()
  ...   | no _ = rowDegree m
  rowDegree (suc m) | true with chosen? m
  ... | no ne = ⊥-elim (ne eq)
  ... | yes _ = cong (phi m +_) (rowDegree m)

  total : degreePrefix phi N N ≡ N
  total = trans (sym (rowDegree N))
    (trans (point N row _ (λ d ld → sym
      (trans (point N _ _ (λ k lk → column d k)) (rowBits d N ld))))
      (trans (point N _ _ (λ d ld → swap N N (term d)))
        (trans (swap N N (λ d x → sum N (λ k → term d k x)))
          (trans (point N _ (λ _ → 1) single) (ones N)))))

totientLaw : DegreeLaw phi
totientLaw n = trans (+-comm (degreePrefix phi (suc n) n) (phi n)) result
  where
    result : phi n + degreePrefix phi (suc n) n ≡ suc n
    result with divides (suc n) (suc n) in eq | Partition.total n
    ... | true | h = h
    ... | false | h = ⊥-elim (bad (trans (sym eq) (selfDivides n)))
      where
        bad : false ≡ true → ⊥
        bad ()

module Exact = DegreeUniqueness phi totientLaw

degreePositive : ∀ n → 0 < nativeDegree n
degreePositive = Exact.positive phiPositive

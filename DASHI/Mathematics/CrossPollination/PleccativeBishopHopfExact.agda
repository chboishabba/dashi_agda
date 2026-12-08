module DASHI.Mathematics.CrossPollination.PleccativeBishopHopfExact where

-- JMD/DASHI. Classical complex Hopf Gram identity on the actual
-- Loewner Bishop complex pair carrier. No decidable real order,
-- reciprocal, global section, or new axiom. Kernel acceptance pending.

open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised using (_/_)
import Real as R
import RealProperties as RP
import DASHI.Analysis.BishopComplexSeriesConvergenceExact as C
open import DASHI.Analysis.BishopComplexAlgebraExact as A using (_+C_; _-C_; _*C_; scaleC)
import DASHI.Mathematics.CrossPollination.LoewnerBishopDirectionalObserverExact as D
import DASHI.Mathematics.CrossPollination.LoewnerBishopEisensteinChartExact as E

Z : Set
Z = C.BishopComplex

infix 4 _≈_
_≈_ : Z → Z → Set
_≈_ = C._≈C_

symC : ∀ {x y} → x ≈ y → y ≈ x
symC (a , b) = RP.≃-symm a , RP.≃-symm b

transC : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
transC (a , b) (c , d) = RP.≃-trans a c , RP.≃-trans b d

bar : Z → Z
bar (C.complex a b) = C.complex a (R.- b)

barCong : ∀ {x y} → x ≈ y → bar x ≈ bar y
barCong (a , b) = a , RP.-‿cong b

norm : Z → R.ℝ
norm (C.complex a b) = R._+_ (R._*_ a a) (R._*_ b b)

normCong : ∀ {x y} → x ≈ y → R._≃_ (norm x) (norm y)
normCong (a , b) = RP.+-cong (RP.*-cong a a) (RP.*-cong b b)

scaleCong : ∀ {s t x y} → R._≃_ s t → x ≈ y → scaleC s x ≈ scaleC t y
scaleCong e (a , b) = RP.*-cong e a , RP.*-cong e b

Spinor : Set
Spinor = Z × Z

infix 4 _≈S_
_≈S_ : Spinor → Spinor → Set
(a , b) ≈S (c , d) = (a ≈ c) × (b ≈ d)

total : Spinor → R.ℝ
total (a , b) = R._+_ (norm a) (norm b)

Unit : Spinor → Set
Unit x = R._≃_ (total x) R.1ℝ

height : Spinor → R.ℝ
height (a , b) = R._-_ (norm a) (norm b)

cross : Spinor → Z
cross (a , b) = a *C bar b

relative : Spinor → Spinor → Z
relative (a , b) (c , d) = (bar a *C c) +C (bar b *C d)

act : Spinor → Z → Spinor
act (a , b) u = a *C u , b *C u

record SameBase (x y : Spinor) : Set where
  field
    sourceUnit : Unit x
    targetUnit : Unit y
    heightEqual : R._≃_ (height x) (height y)
    crossEqual : cross x ≈ cross y
open SameBase

half : R.ℝ
half = E.half

firstFromSumDiff : ∀ a b → R._≃_
  (R._*_ half (R._+_ (R._+_ a b) (R._-_ a b))) a
firstFromSumDiff a b =
  (let open RP.ℝ-Solver in
   solve 2 (λ a b → (Κ (+ 1 / 2) ⊗ ((a ⊕ b) ⊕ (a ⊖ b))) ⊜ a)
     RP.≃-refl a b)

secondFromSumDiff : ∀ a b → R._≃_
  (R._*_ half (R._-_ (R._+_ a b) (R._-_ a b))) b
secondFromSumDiff a b =
  (let open RP.ℝ-Solver in
   solve 2 (λ a b → (Κ (+ 1 / 2) ⊗ ((a ⊕ b) ⊖ (a ⊖ b))) ⊜ b)
     RP.≃-refl a b)

firstNorm : ∀ a b c d → SameBase (a , b) (c , d) → R._≃_ (norm a) (norm c)
firstNorm a b c d e =
  RP.≃-trans (RP.≃-symm (firstFromSumDiff (norm a) (norm b)))
    (RP.≃-trans (RP.*-cong RP.≃-refl
      (RP.+-cong (RP.≃-trans (sourceUnit e) (RP.≃-symm (targetUnit e))) (heightEqual e)))
      (firstFromSumDiff (norm c) (norm d)))

secondNorm : ∀ a b c d → SameBase (a , b) (c , d) → R._≃_ (norm b) (norm d)
secondNorm a b c d e =
  RP.≃-trans (RP.≃-symm (secondFromSumDiff (norm a) (norm b)))
    (RP.≃-trans (RP.*-cong RP.≃-refl
      (RP.+-cong (RP.≃-trans (sourceUnit e) (RP.≃-symm (targetUnit e))) (RP.-‿cong (heightEqual e))))
      (secondFromSumDiff (norm c) (norm d)))

barCross : ∀ a b → bar (a *C bar b) ≈ (b *C bar a)
barCross (C.complex a b) (C.complex c d) =
  (let open RP.ℝ-Solver in
   solve 4 (λ a b c d → ((a ⊗ c) ⊖ (b ⊗ (⊝ d))) ⊜ ((c ⊗ a) ⊖ (d ⊗ (⊝ b))))
     RP.≃-refl a b c d) ,
  (let open RP.ℝ-Solver in
   solve 4 (λ a b c d → (⊝ ((a ⊗ (⊝ d)) ⊕ (b ⊗ c))) ⊜ ((c ⊗ (⊝ b)) ⊕ (d ⊗ a)))
     RP.≃-refl a b c d)

reverseCross : ∀ a b c d → (a *C bar b) ≈ (c *C bar d) → (b *C bar a) ≈ (d *C bar c)
reverseCross a b c d e =
  transC (symC (barCross a b)) (transC (barCong e) (barCross c d))

expandFirst : ∀ a b c d → (a *C relative (a , b) (c , d)) ≈
  (scaleC (norm a) c +C ((a *C bar b) *C d))
expandFirst (C.complex a b) (C.complex c d) (C.complex e f) (C.complex g h) =
  (let open RP.ℝ-Solver in
   solve 8 (λ a b c d e f g h → ((a ⊗ (((a ⊗ e) ⊖ ((⊝ b) ⊗ f)) ⊕ ((c ⊗ g) ⊖ ((⊝ d) ⊗ h)))) ⊖ (b ⊗ (((a ⊗ f) ⊕ ((⊝ b) ⊗ e)) ⊕ ((c ⊗ h) ⊕ ((⊝ d) ⊗ g))))) ⊜ ((((a ⊗ a) ⊕ (b ⊗ b)) ⊗ e) ⊕ ((((a ⊗ c) ⊖ (b ⊗ (⊝ d))) ⊗ g) ⊖ (((a ⊗ (⊝ d)) ⊕ (b ⊗ c)) ⊗ h))))
     RP.≃-refl a b c d e f g h) ,
  (let open RP.ℝ-Solver in
   solve 8 (λ a b c d e f g h → ((a ⊗ (((a ⊗ f) ⊕ ((⊝ b) ⊗ e)) ⊕ ((c ⊗ h) ⊕ ((⊝ d) ⊗ g)))) ⊕ (b ⊗ (((a ⊗ e) ⊖ ((⊝ b) ⊗ f)) ⊕ ((c ⊗ g) ⊖ ((⊝ d) ⊗ h))))) ⊜ ((((a ⊗ a) ⊕ (b ⊗ b)) ⊗ f) ⊕ ((((a ⊗ c) ⊖ (b ⊗ (⊝ d))) ⊗ h) ⊕ (((a ⊗ (⊝ d)) ⊕ (b ⊗ c)) ⊗ g))))
     RP.≃-refl a b c d e f g h)

expandSecond : ∀ a b c d → (b *C relative (a , b) (c , d)) ≈
  (((b *C bar a) *C c) +C scaleC (norm b) d)
expandSecond (C.complex a b) (C.complex c d) (C.complex e f) (C.complex g h) =
  (let open RP.ℝ-Solver in
   solve 8 (λ a b c d e f g h → ((c ⊗ (((a ⊗ e) ⊖ ((⊝ b) ⊗ f)) ⊕ ((c ⊗ g) ⊖ ((⊝ d) ⊗ h)))) ⊖ (d ⊗ (((a ⊗ f) ⊕ ((⊝ b) ⊗ e)) ⊕ ((c ⊗ h) ⊕ ((⊝ d) ⊗ g))))) ⊜ (((((c ⊗ a) ⊖ (d ⊗ (⊝ b))) ⊗ e) ⊖ (((c ⊗ (⊝ b)) ⊕ (d ⊗ a)) ⊗ f)) ⊕ (((c ⊗ c) ⊕ (d ⊗ d)) ⊗ g)))
     RP.≃-refl a b c d e f g h) ,
  (let open RP.ℝ-Solver in
   solve 8 (λ a b c d e f g h → ((c ⊗ (((a ⊗ f) ⊕ ((⊝ b) ⊗ e)) ⊕ ((c ⊗ h) ⊕ ((⊝ d) ⊗ g)))) ⊕ (d ⊗ (((a ⊗ e) ⊖ ((⊝ b) ⊗ f)) ⊕ ((c ⊗ g) ⊖ ((⊝ d) ⊗ h))))) ⊜ (((((c ⊗ a) ⊖ (d ⊗ (⊝ b))) ⊗ f) ⊕ (((c ⊗ (⊝ b)) ⊕ (d ⊗ a)) ⊗ e)) ⊕ (((c ⊗ c) ⊕ (d ⊗ d)) ⊗ h)))
     RP.≃-refl a b c d e f g h)

targetFirst : ∀ c d → (scaleC (norm c) c +C ((c *C bar d) *C d)) ≈ scaleC (total (c , d)) c
targetFirst (C.complex a b) (C.complex c d) =
  (let open RP.ℝ-Solver in
   solve 4 (λ a b c d → ((((a ⊗ a) ⊕ (b ⊗ b)) ⊗ a) ⊕ ((((a ⊗ c) ⊖ (b ⊗ (⊝ d))) ⊗ c) ⊖ (((a ⊗ (⊝ d)) ⊕ (b ⊗ c)) ⊗ d))) ⊜ ((((a ⊗ a) ⊕ (b ⊗ b)) ⊕ ((c ⊗ c) ⊕ (d ⊗ d))) ⊗ a))
     RP.≃-refl a b c d) ,
  (let open RP.ℝ-Solver in
   solve 4 (λ a b c d → ((((a ⊗ a) ⊕ (b ⊗ b)) ⊗ b) ⊕ ((((a ⊗ c) ⊖ (b ⊗ (⊝ d))) ⊗ d) ⊕ (((a ⊗ (⊝ d)) ⊕ (b ⊗ c)) ⊗ c))) ⊜ ((((a ⊗ a) ⊕ (b ⊗ b)) ⊕ ((c ⊗ c) ⊕ (d ⊗ d))) ⊗ b))
     RP.≃-refl a b c d)

targetSecond : ∀ c d → (((d *C bar c) *C c) +C scaleC (norm d) d) ≈ scaleC (total (c , d)) d
targetSecond (C.complex a b) (C.complex c d) =
  (let open RP.ℝ-Solver in
   solve 4 (λ a b c d → (((((c ⊗ a) ⊖ (d ⊗ (⊝ b))) ⊗ a) ⊖ (((c ⊗ (⊝ b)) ⊕ (d ⊗ a)) ⊗ b)) ⊕ (((c ⊗ c) ⊕ (d ⊗ d)) ⊗ c)) ⊜ ((((a ⊗ a) ⊕ (b ⊗ b)) ⊕ ((c ⊗ c) ⊕ (d ⊗ d))) ⊗ c))
     RP.≃-refl a b c d) ,
  (let open RP.ℝ-Solver in
   solve 4 (λ a b c d → (((((c ⊗ a) ⊖ (d ⊗ (⊝ b))) ⊗ b) ⊕ (((c ⊗ (⊝ b)) ⊕ (d ⊗ a)) ⊗ a)) ⊕ (((c ⊗ c) ⊕ (d ⊗ d)) ⊗ d)) ⊜ ((((a ⊗ a) ⊕ (b ⊗ b)) ⊕ ((c ⊗ c) ⊕ (d ⊗ d))) ⊗ d))
     RP.≃-refl a b c d)

scaleOne : ∀ x → scaleC R.1ℝ x ≈ x
scaleOne (C.complex a b) =
  (let open RP.ℝ-Solver in
   solve 2 (λ a b → (Κ (+ 1 / 1) ⊗ a) ⊜ a)
     RP.≃-refl a b) ,
  (let open RP.ℝ-Solver in
   solve 2 (λ a b → (Κ (+ 1 / 1) ⊗ b) ⊜ b)
     RP.≃-refl a b)

reopenFirst : ∀ a b c d → SameBase (a , b) (c , d) → (a *C relative (a , b) (c , d)) ≈ c
reopenFirst a b c d e =
  transC (expandFirst a b c d)
    (transC (A.addCCongruent (scaleCong (firstNorm a b c d e) (C.≈C-refl c))
      (A.mulCCongruent (crossEqual e) (C.≈C-refl d)))
      (transC (targetFirst c d)
        (transC (scaleCong (targetUnit e) (C.≈C-refl c)) (scaleOne c))))

reopenSecond : ∀ a b c d → SameBase (a , b) (c , d) → (b *C relative (a , b) (c , d)) ≈ d
reopenSecond a b c d e =
  transC (expandSecond a b c d)
    (transC (A.addCCongruent (A.mulCCongruent (reverseCross a b c d (crossEqual e)) (C.≈C-refl c))
      (scaleCong (secondNorm a b c d e) (C.≈C-refl d)))
      (transC (targetSecond c d)
        (transC (scaleCong (targetUnit e) (C.≈C-refl d)) (scaleOne d))))

reopen : ∀ x y → SameBase x y → act x (relative x y) ≈S y
reopen (a , b) (c , d) e = reopenFirst a b c d e , reopenSecond a b c d e

actionTotal : ∀ x u → R._≃_ (total (act x u)) (R._*_ (total x) (norm u))
actionTotal (C.complex a b , C.complex c d) (C.complex p q) =
  (let open RP.ℝ-Solver in
   solve 6 (λ a b c d p q → (((((a ⊗ p) ⊖ (b ⊗ q)) ⊗ ((a ⊗ p) ⊖ (b ⊗ q))) ⊕ (((a ⊗ q) ⊕ (b ⊗ p)) ⊗ ((a ⊗ q) ⊕ (b ⊗ p)))) ⊕ ((((c ⊗ p) ⊖ (d ⊗ q)) ⊗ ((c ⊗ p) ⊖ (d ⊗ q))) ⊕ (((c ⊗ q) ⊕ (d ⊗ p)) ⊗ ((c ⊗ q) ⊕ (d ⊗ p))))) ⊜ ((((a ⊗ a) ⊕ (b ⊗ b)) ⊕ ((c ⊗ c) ⊕ (d ⊗ d))) ⊗ ((p ⊗ p) ⊕ (q ⊗ q))))
     RP.≃-refl a b c d p q)

totalCong : ∀ {x y} → x ≈S y → R._≃_ (total x) (total y)
totalCong (e , f) = RP.+-cong (normCong e) (normCong f)

oneMul : ∀ n → R._≃_ (R._*_ R.1ℝ n) n
oneMul n = (let open RP.ℝ-Solver in
   solve 1 (λ n → (Κ (+ 1 / 1) ⊗ n) ⊜ n)
     RP.≃-refl n)

relativeUnit : ∀ x y → SameBase x y → R._≃_ (norm (relative x y)) R.1ℝ
relativeUnit x y e =
  RP.≃-trans (RP.≃-symm (oneMul (norm (relative x y))))
    (RP.≃-trans (RP.*-cong (RP.≃-symm (sourceUnit e)) RP.≃-refl)
      (RP.≃-trans (RP.≃-symm (actionTotal x (relative x y)))
        (RP.≃-trans (totalCong (reopen x y e)) (targetUnit e))))

relativeAction : ∀ x u → relative x (act x u) ≈ scaleC (total x) u
relativeAction (C.complex a b , C.complex c d) (C.complex p q) =
  (let open RP.ℝ-Solver in
   solve 6 (λ a b c d p q → (((a ⊗ ((a ⊗ p) ⊖ (b ⊗ q))) ⊖ ((⊝ b) ⊗ ((a ⊗ q) ⊕ (b ⊗ p)))) ⊕ ((c ⊗ ((c ⊗ p) ⊖ (d ⊗ q))) ⊖ ((⊝ d) ⊗ ((c ⊗ q) ⊕ (d ⊗ p))))) ⊜ ((((a ⊗ a) ⊕ (b ⊗ b)) ⊕ ((c ⊗ c) ⊕ (d ⊗ d))) ⊗ p))
     RP.≃-refl a b c d p q) ,
  (let open RP.ℝ-Solver in
   solve 6 (λ a b c d p q → (((a ⊗ ((a ⊗ q) ⊕ (b ⊗ p))) ⊕ ((⊝ b) ⊗ ((a ⊗ p) ⊖ (b ⊗ q)))) ⊕ ((c ⊗ ((c ⊗ q) ⊕ (d ⊗ p))) ⊕ ((⊝ d) ⊗ ((c ⊗ p) ⊖ (d ⊗ q))))) ⊜ ((((a ⊗ a) ⊕ (b ⊗ b)) ⊕ ((c ⊗ c) ⊕ (d ⊗ d))) ⊗ q))
     RP.≃-refl a b c d p q)

relativeTargetCong : ∀ x {y z} → y ≈S z → relative x y ≈ relative x z
relativeTargetCong (a , b) (e , f) =
  A.addCCongruent (A.mulCCongruent (C.≈C-refl (bar a)) e)
                  (A.mulCCongruent (C.≈C-refl (bar b)) f)

unique : ∀ x y u → Unit x → act x u ≈S y → relative x y ≈ u
unique x y u hx e =
  transC (relativeTargetCong x (symC (proj₁ e) , symC (proj₂ e)))
    (transC (relativeAction x u)
      (transC (scaleCong hx (C.≈C-refl u)) (scaleOne u)))

heightAction : ∀ x u → R._≃_ (height (act x u)) (R._*_ (height x) (norm u))
heightAction (C.complex a b , C.complex c d) (C.complex p q) =
  (let open RP.ℝ-Solver in
   solve 6 (λ a b c d p q → (((((a ⊗ p) ⊖ (b ⊗ q)) ⊗ ((a ⊗ p) ⊖ (b ⊗ q))) ⊕ (((a ⊗ q) ⊕ (b ⊗ p)) ⊗ ((a ⊗ q) ⊕ (b ⊗ p)))) ⊖ ((((c ⊗ p) ⊖ (d ⊗ q)) ⊗ ((c ⊗ p) ⊖ (d ⊗ q))) ⊕ (((c ⊗ q) ⊕ (d ⊗ p)) ⊗ ((c ⊗ q) ⊕ (d ⊗ p))))) ⊜ ((((a ⊗ a) ⊕ (b ⊗ b)) ⊖ ((c ⊗ c) ⊕ (d ⊗ d))) ⊗ ((p ⊗ p) ⊕ (q ⊗ q))))
     RP.≃-refl a b c d p q)

crossAction : ∀ x u → cross (act x u) ≈ scaleC (norm u) (cross x)
crossAction (C.complex a b , C.complex c d) (C.complex p q) =
  (let open RP.ℝ-Solver in
   solve 6 (λ a b c d p q → ((((a ⊗ p) ⊖ (b ⊗ q)) ⊗ ((c ⊗ p) ⊖ (d ⊗ q))) ⊖ (((a ⊗ q) ⊕ (b ⊗ p)) ⊗ (⊝ ((c ⊗ q) ⊕ (d ⊗ p))))) ⊜ (((p ⊗ p) ⊕ (q ⊗ q)) ⊗ ((a ⊗ c) ⊖ (b ⊗ (⊝ d)))))
     RP.≃-refl a b c d p q) ,
  (let open RP.ℝ-Solver in
   solve 6 (λ a b c d p q → ((((a ⊗ p) ⊖ (b ⊗ q)) ⊗ (⊝ ((c ⊗ q) ⊕ (d ⊗ p)))) ⊕ (((a ⊗ q) ⊕ (b ⊗ p)) ⊗ ((c ⊗ p) ⊖ (d ⊗ q)))) ⊜ (((p ⊗ p) ⊕ (q ⊗ q)) ⊗ ((a ⊗ (⊝ d)) ⊕ (b ⊗ c))))
     RP.≃-refl a b c d p q)

mulOne : ∀ n → R._≃_ (R._*_ n R.1ℝ) n
mulOne n = (let open RP.ℝ-Solver in
   solve 1 (λ n → (n ⊗ Κ (+ 1 / 1)) ⊜ n)
     RP.≃-refl n)

actionSameBase : ∀ x u → Unit x → R._≃_ (norm u) R.1ℝ → SameBase x (act x u)
actionSameBase x u hx hu = record
  { sourceUnit = hx
  ; targetUnit = RP.≃-trans (actionTotal x u)
      (RP.≃-trans (RP.*-cong RP.≃-refl hu)
        (RP.≃-trans (mulOne (total x)) hx))
  ; heightEqual = RP.≃-symm (RP.≃-trans (heightAction x u)
      (RP.≃-trans (RP.*-cong RP.≃-refl hu) (mulOne (height x))))
  ; crossEqual = symC (transC (crossAction x u)
      (transC (scaleCong hu (C.≈C-refl (cross x))) (scaleOne (cross x))))
  }

-- Actual existing comparison-free pleccative code of the relative phase.
probe : Z → D.Coeff × D.Coeff
probe z = E.physicalObserve z , D.observe (D.anti (E.fromComplex z))

decode : D.Coeff × D.Coeff → Z
decode (p , q) = E.physicalDecode p q

decodeExact : ∀ z → decode (probe z) ≈ z
decodeExact = E.physicalAntipodalReadback

reopenFromProbes : ∀ x y → SameBase x y → act x (decode (probe (relative x y))) ≈S y
reopenFromProbes (a , b) y e =
  transC (A.mulCCongruent (C.≈C-refl a) (decodeExact (relative (a , b) y)))
    (proj₁ (reopen (a , b) y e))
  ,
  transC (A.mulCCongruent (C.≈C-refl b) (decodeExact (relative (a , b) y)))
    (proj₂ (reopen (a , b) y e))

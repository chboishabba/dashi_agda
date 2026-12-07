module DASHI.Cognition.Teleodynamics.T5E8NativeBishopQuadraticGuardReadExact where

-- Johl Brown / DASHI, ChatGPT-assisted. Literal coefficient serialization
-- of Q(sqrt5) into the original canonical Bishop radical, not another
-- real implementation. Classical quadratic arithmetic and Horner
-- evaluation retain attribution. Source-written; kernel pending.
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised as Q using (ℚᵘ; 0ℚᵘ; 1ℚᵘ; _/_)
import Real as R
import RealProperties as RP
import DASHI.Foundations.BishopGoldenRatioCarrierExact as Phi
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopQuadraticOrderExact as Order
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopPolynomialGuardExact as G
open R using (ℝ; _≃_; _≤_; _<_; _+_; _-_; _*_; 0ℝ; 1ℝ; ∣_∣)

-- Two rational fields are the existing executable certificate encoding.
-- Every semantic operation is read into the existing Bishop setoid.
record Q5 : Set where
  constructor quad
  field
    a b : ℚᵘ
open Q5 public

read : Q5 → ℝ
read x = Order.plusRadical (a x) (b x)

rat : ℚᵘ → Q5
rat q = quad q 0ℚᵘ

add : Q5 → Q5 → Q5
add x y = quad (a x Q.+ a y) (b x Q.+ b y)

neg : Q5 → Q5
neg x = quad (Q.- a x) (Q.- b x)

sub : Q5 → Q5 → Q5
sub x y = add x (neg y)

mul : Q5 → Q5 → Q5
mul x y = quad
  ((a x Q.* a y) Q.+ ((Order.fiveQ Q.* b x) Q.* b y))
  ((a x Q.* b y) Q.+ (b x Q.* a y))

readRat : ∀ q → read (rat q) ≃ R._⋆ q
readRat q = let open RP.ℝ-Solver in
  solve 2 (λ a s → a ⊕ (Κ 0ℚᵘ ⊗ s) ⊜ a)
    RP.≃-refl (R._⋆ q) Phi.sqrtFive

readAdd : ∀ x y → read (add x y) ≃ read x + read y
readAdd (quad a b) (quad c d) = RP.≃-trans
  (RP.+-cong (RP.⋆-distrib-+ a c) (RP.*-cong (RP.⋆-distrib-+ b d) RP.≃-refl))
  (let open RP.ℝ-Solver in
    solve 5 (λ a b c d s →
      (a ⊕ c) ⊕ ((b ⊕ d) ⊗ s) ⊜ (a ⊕ (b ⊗ s)) ⊕ (c ⊕ (d ⊗ s)))
      RP.≃-refl (R._⋆ a) (R._⋆ b) (R._⋆ c) (R._⋆ d) Phi.sqrtFive)

readNeg : ∀ x → read (neg x) ≃ R.- (read x)
readNeg (quad a b) = RP.≃-trans
  (RP.+-cong (RP.⋆-distrib-neg a) (RP.*-cong (RP.⋆-distrib-neg b) RP.≃-refl))
  (let open RP.ℝ-Solver in
    solve 3 (λ a b s → (⊝ a) ⊕ ((⊝ b) ⊗ s) ⊜ ⊝ (a ⊕ (b ⊗ s)))
      RP.≃-refl (R._⋆ a) (R._⋆ b) Phi.sqrtFive)

readSub : ∀ x y → read (sub x y) ≃ read x - read y
readSub x y = RP.≃-trans (readAdd x (neg y)) (RP.+-cong RP.≃-refl (readNeg y))

readMul : ∀ x y → read (mul x y) ≃ read x * read y
readMul (quad a b) (quad c d) = RP.≃-trans
  (RP.+-cong
    (RP.≃-trans (RP.⋆-distrib-+ (a Q.* c) ((Order.fiveQ Q.* b) Q.* d))
      (RP.+-cong (RP.⋆-distrib-* a c)
        (RP.≃-trans (RP.⋆-distrib-* (Order.fiveQ Q.* b) d)
          (RP.*-cong (RP.⋆-distrib-* Order.fiveQ b) RP.≃-refl))))
    (RP.*-cong
      (RP.≃-trans (RP.⋆-distrib-+ (a Q.* d) (b Q.* c))
        (RP.+-cong (RP.⋆-distrib-* a d) (RP.⋆-distrib-* b c))) RP.≃-refl))
  (RP.≃-trans
    (RP.+-cong (RP.+-cong RP.≃-refl
      (RP.*-cong (RP.*-cong (RP.≃-symm Phi.sqrtFiveSquaresToFive) RP.≃-refl) RP.≃-refl)) RP.≃-refl)
    (let open RP.ℝ-Solver in
      solve 5 (λ a b c d s →
        ((a ⊗ c) ⊕ (((s ⊗ s) ⊗ b) ⊗ d)) ⊕ (((a ⊗ d) ⊕ (b ⊗ c)) ⊗ s)
        ⊜ (a ⊕ (b ⊗ s)) ⊗ (c ⊕ (d ⊗ s)))
        RP.≃-refl (R._⋆ a) (R._⋆ b) (R._⋆ c) (R._⋆ d) Phi.sqrtFive))

-- The two strict branches are exactly the rational sqrt5 bracket
-- receipts emitted by check_e8_native_window_guards.cjs.
data Positive : Q5 → Set where
  plusWitness : ∀ a b l →
    0ℚᵘ Q.≤ b → 0ℚᵘ Q.≤ l → (l Q.* l) Q.≤ Order.fiveQ →
    0ℚᵘ Q.< (a Q.+ (b Q.* l)) → Positive (quad a b)
  minusWitness : ∀ a b u →
    0ℚᵘ Q.≤ b → 0ℚᵘ Q.≤ u → Order.fiveQ Q.≤ (u Q.* u) →
    (b Q.* u) Q.< a → Positive (quad a (Q.- b))
  transportPositive : ∀ {x y} → a x Q.≃ a y → b x Q.≃ b y → Positive x → Positive y

positiveRead : ∀ {x} → Positive x → 0ℝ < read x
positiveRead (plusWitness a b l bn ln sq p) = Order.plusPositive a b l bn ln sq p
positiveRead (minusWitness a b u bn un sq p) =
  RP.<-respʳ-≃
    (RP.≃-symm
      (RP.≃-trans (RP.+-cong RP.≃-refl (RP.*-cong (RP.⋆-distrib-neg b) RP.≃-refl))
        (let open RP.ℝ-Solver in
          solve 3 (λ a b s → a ⊕ ((⊝ b) ⊗ s) ⊜ a ⊖ (b ⊗ s))
            RP.≃-refl (R._⋆ a) (R._⋆ b) Phi.sqrtFive)))
    (Order.minusPositive a b u bn un sq p)

positiveRead (transportPositive a b p) =
  RP.<-respʳ-≃ (RP.+-cong (RP.⋆-cong a) (RP.*-cong (RP.⋆-cong b) RP.≃-refl)) (positiveRead p)

data Nonnegative : Q5 → Set where
  exactZero : ∀ a b → a Q.≃ 0ℚᵘ → b Q.≃ 0ℚᵘ → Nonnegative (quad a b)
  strict : ∀ {x} → Positive x → Nonnegative x

nonnegativeRead : ∀ {x} → Nonnegative x → 0ℝ ≤ read x
nonnegativeRead (strict p) = RP.<⇒≤ (positiveRead p)
nonnegativeRead (exactZero a b az bz) =
  RP.≤-respʳ-≃
    (RP.≃-symm
      (RP.≃-trans (RP.+-cong (RP.⋆-cong az) (RP.*-cong (RP.⋆-cong bz) RP.≃-refl))
        (readRat 0ℚᵘ))) RP.≤-refl

differenceRead : ∀ x y → Nonnegative (sub y x) → read x ≤ read y
differenceRead x y p =
  RP.≤-respˡ-≃ (RP.+-identityʳ (read x))
    (RP.≤-respʳ-≃
      (let open RP.ℝ-Solver in solve 2 (λ x y → x ⊕ (y ⊖ x) ⊜ y)
        RP.≃-refl (read x) (read y))
      (RP.+-monoʳ-≤ (read x) (RP.≤-respʳ-≃ (readSub y x) (nonnegativeRead p))))

record AbsRow : Set where
  constructor absRow
  field
    value magnitude : Q5
    witness : ∣ read value ∣ ≃ read magnitude
open AbsRow public

nonnegativeAbs : ∀ x → Nonnegative x → AbsRow
nonnegativeAbs x p = absRow x x
  (RP.nonNegx⇒∣x∣≃x (RP.0≤x⇒nonNegx (nonnegativeRead p)))

negativeAbs : ∀ x → Nonnegative (neg x) → AbsRow
negativeAbs x p = absRow x (neg x)
  (RP.≃-trans (RP.≃-symm (RP.∣-x∣≃∣x∣ {x = read x}))
    (RP.≃-trans (RP.∣-∣-cong (RP.≃-symm (readNeg x)))
      (RP.nonNegx⇒∣x∣≃x (RP.0≤x⇒nonNegx (nonnegativeRead p)))))

tailRead : List AbsRow → List ℝ
tailRead [] = []
tailRead (p ∷ ps) = read (value p) ∷ tailRead ps

tailBudget : List AbsRow → Q5
tailBudget [] = rat 0ℚᵘ
tailBudget (p ∷ ps) = add (magnitude p) (tailBudget ps)

budgetRead : ∀ ps → read (tailBudget ps) ≃ G.budget (tailRead ps)
budgetRead [] = readRat 0ℚᵘ
budgetRead (p ∷ ps) =
  RP.≃-trans (readAdd (magnitude p) (tailBudget ps))
    (RP.+-cong (RP.≃-symm (witness p)) (budgetRead ps))

-- Full scalar guard receiver on the serialized field operations.
-- Only the original root/dual coefficient identities and list
-- decoding remain to be wired to these inputs.
encodedGuard : ∀ k lead ps ε t →
  Positive lead → 0ℝ < t → t ≤ read ε →
  Nonnegative (sub (rat 1ℚᵘ) ε) →
  Nonnegative (sub (mul (rat (+ 1 / 2)) lead) (mul ε (tailBudget ps))) →
  0ℝ < G.horner t (G.zeroPrefix k (read lead ∷ tailRead ps))
encodedGuard k lead ps ε t ap tp te es paid =
  G.guardPositive k (read lead) (tailRead ps) (read ε) t
    (positiveRead ap) tp te
    (RP.≤-respʳ-≃ (readRat 1ℚᵘ) (differenceRead ε (rat 1ℚᵘ) es))
    (RP.≤-respˡ-≃
      (RP.≃-trans (readMul ε (tailBudget ps))
        (RP.*-cong RP.≃-refl (budgetRead ps)))
      (RP.≤-respʳ-≃
        (RP.≃-trans (readMul (rat (+ 1 / 2)) lead)
          (RP.*-cong (readRat (+ 1 / 2)) RP.≃-refl))
        (differenceRead (mul ε (tailBudget ps)) (mul (rat (+ 1 / 2)) lead) paid)))

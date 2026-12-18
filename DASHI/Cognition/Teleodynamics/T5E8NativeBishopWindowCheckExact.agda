module DASHI.Cognition.Teleodynamics.T5E8NativeBishopWindowCheckExact where

-- Johl Brown / DASHI, ChatGPT-assisted. Native proof-producing replay
-- of the existing exact quadratic window certificates; no trust in an
-- external Boolean or sign decision. A bad bracket may refuse a valid
-- certificate; an accepted certificate inhabits the actual receiver.
-- Classical quadratic arithmetic, Elser--Sloane and Farkas retained.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised as U using (ℚᵘ; 0ℚᵘ; 1ℚᵘ; _/_)
import Data.Rational.Unnormalised.Properties as UP
open import Relation.Nullary using (Dec; yes; no)
import Data.Fin.Base as Fin
import Real as R
import RealProperties as RP
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopQuadraticGuardReadExact as Q
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopQuadraticOrderExact as O
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopWindowCertificateExact as W
open R using (ℝ; _<_; _≤_; 0ℝ)

infixl 1 _>>=_
_>>=_ : ∀ {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
nothing >>= f = nothing
just x >>= f = f x

orElse : ∀ {A : Set} → Maybe A → Maybe A → Maybe A
orElse nothing y = y
orElse (just x) y = just x

fromDec : ∀ {A : Set} → Dec A → Maybe A
fromDec (yes p) = just p
fromDec (no _) = nothing

eqQ : ∀ x y → Maybe (W.EqQ x y)
eqQ x y = fromDec (UP._≃?_ (Q.a x) (Q.a y)) >>= λ a →
  fromDec (UP._≃?_ (Q.b x) (Q.b y)) >>= λ b → just (W.eqQ a b)

eqP : ∀ p q → Maybe (W.EqP p q)
eqP [] [] = just W.nil
eqP [] (_ ∷ _) = nothing
eqP (_ ∷ _) [] = nothing
eqP (a ∷ p) (b ∷ q) = eqQ a b >>= λ e → eqP p q >>= λ es → just (W.cons e es)

eqSelf : ∀ x → W.EqQ x x
eqSelf x = W.eqQ UP.≃-refl UP.≃-refl

record Bracket : Set where
  constructor bracket
  field
    lower upper : ℚᵘ
open Bracket

-- Every square and endpoint inequality is checked on rational inputs.
-- No approximate root value is admitted as an order proof.
positive : ∀ x → Bracket → Maybe (Q.Positive x)
positive (Q.quad a b) h with UP._≤?_ 0ℚᵘ b
... | yes bn =
  fromDec (UP._≤?_ 0ℚᵘ (lower h)) >>= λ ln →
  fromDec (UP._≤?_ (lower h U.* lower h) O.fiveQ) >>= λ ls →
  fromDec (UP._<?_ 0ℚᵘ (a U.+ (b U.* lower h))) >>= λ p →
  just (Q.plusWitness a b (lower h) bn ln ls p)
... | no _ =
  let b′ = U.-_ b in
  fromDec (UP._≤?_ 0ℚᵘ b′) >>= λ bn →
  fromDec (UP._≤?_ 0ℚᵘ (upper h)) >>= λ un →
  fromDec (UP._≤?_ O.fiveQ (upper h U.* upper h)) >>= λ us →
  fromDec (UP._<?_ (b′ U.* upper h) a) >>= λ p →
  just (Q.transportPositive UP.≃-refl (UP.neg-involutive b)
    (Q.minusWitness a b′ (upper h) bn un us p))

nonnegative : ∀ x → Bracket → Maybe (Q.Nonnegative x)
nonnegative (Q.quad a b) h =
  orElse (fromDec (UP._≃?_ a 0ℚᵘ) >>= λ az →
          fromDec (UP._≃?_ b 0ℚᵘ) >>= λ bz → just (Q.exactZero a b az bz))
         (positive (Q.quad a b) h >>= λ p → just (Q.strict p))

absRow : ∀ x → Bracket → Maybe (Σ Q.AbsRow (λ r → W.EqQ x (Q.value r)))
absRow x h =
  orElse (nonnegative x h >>= λ p → just (Q.nonnegativeAbs x p , eqSelf x))
         (nonnegative (Q.neg x) h >>= λ p → just (Q.negativeAbs x p , eqSelf x))

tailRows : ∀ p → Bracket → Maybe (Σ (List Q.AbsRow) (λ rs → W.EqP p (W.tailQ rs)))
tailRows [] h = just ([] , W.nil)
tailRows (x ∷ xs) h = absRow x h >>= λ { (r , e) →
  tailRows xs h >>= λ { (rs , es) → just (r ∷ rs , W.cons e es) } }

-- Leading zero deletion is checked by exact rational setoid equality.
-- For the first nonzero coefficient, verify the entire remaining tail
-- and the paid endpoint bound, then inhabit the native guard.
guardCheck : ∀ ε p → Bracket → Maybe (W.Guard ε p)
guardCheck ε [] h = nothing
guardCheck ε (a ∷ p) h with eqQ a W.zeroQ
... | just az = guardCheck ε p h >>= λ g →
  just (W.guard (suc (W.leadingDegree g)) (W.leading g) (W.tail g)
    (W.cons az (W.match g)) (W.positive g) (W.paid g))
... | nothing = positive a h >>= λ ap →
  tailRows p h >>= λ { (rs , e) →
    nonnegative (Q.sub (Q.mul (Q.rat (+ 1 / 2)) a) (Q.mul ε (Q.tailBudget rs))) h >>= λ paid →
    just (W.guard zero a rs (W.cons (eqSelf a) e) ap paid) }

allFin : ∀ n (P : Fin.Fin n → Set) → (∀ i → Maybe (P i)) → Maybe (∀ i → P i)
allFin zero P check = just (λ ())
allFin (suc n) P check = check Fin.zero >>= λ x →
  allFin n (λ i → P (Fin.suc i)) (λ i → check (Fin.suc i)) >>= λ xs →
  just (λ { Fin.zero → x ; (Fin.suc i) → xs i })

primalCheck : ∀ ε y lift → Bracket → Maybe (W.Primal ε y)
primalCheck ε y lift h =
  allFin 8 (λ i → W.EqP (W.projectP lift i) (y i))
    (λ i → eqP (W.projectP lift i) (y i)) >>= λ projected →
  allFin 240 (λ r → W.Guard ε (W.slackP lift r))
    (λ r → guardCheck ε (W.slackP lift r) h) >>= λ slacks →
  just (W.primal lift projected slacks)

dualCheck : ∀ ε y n (r : Fin.Fin n → W.Root) (w : Fin.Fin n → Q.Q5) →
  Bracket → Maybe (W.Dual ε y)
dualCheck ε y n r w h =
  allFin n (λ j → Q.Nonnegative (w j)) (λ j → nonnegative (w j) h) >>= λ wn →
  allFin 8 (λ j → W.EqQ (W.rowQ (W.normalQ n r w) j) (W.normalQ n r w j))
    (λ j → eqQ (W.rowQ (W.normalQ n r w) j) (W.normalQ n r w j)) >>= λ fixed →
  guardCheck ε (W.gapP n r w y) h >>= λ g →
  just (W.dual n r w wn fixed g)

data Raw : Set where
  rawPrimal : W.VecP → Raw
  rawDual : ∀ n → (Fin.Fin n → W.Root) → (Fin.Fin n → Q.Q5) → Raw

record Case : Set where
  constructor receipt
  field
    scale : Q.Q5
    point : W.VecQ
    bracketData : Bracket
    raw : Raw
open Case public

record Verified (c : Case) : Set where
  constructor verified
  field
    scalePositive : Q.Positive (scale c)
    scaleSmall : Q.Nonnegative (Q.sub (Q.rat 1ℚᵘ) (scale c))
    decision : W.Decision (scale c) (point c)
open Verified public

checkRaw : ∀ ε y → Raw → Bracket → Maybe (W.Decision ε y)
checkRaw ε y (rawPrimal u) h =
  primalCheck ε (W.shifted y) u h >>= λ p → just (W.inside p)
checkRaw ε y (rawDual n r w) h =
  dualCheck ε (W.shifted y) n r w h >>= λ d → just (W.outside d)

checkCase : ∀ c → Maybe (Verified c)
checkCase c =
  positive (scale c) (bracketData c) >>= λ ep →
  nonnegative (Q.sub (Q.rat 1ℚᵘ) (scale c)) (bracketData c) >>= λ es →
  checkRaw (scale c) (point c) (raw c) (bracketData c) >>= λ d →
  just (verified ep es d)

actualMeaning : ∀ c → Verified c → ∀ t → 0ℝ < t → t ≤ Q.read (scale c) →
  W.Meaning (W.evalV t (W.shifted (point c)))
actualMeaning c v t tp te =
  W.decisionSound (decision v) t tp te (scaleSmall v)

data IsJust {A : Set} : Maybe A → Set where
  found : ∀ {a} → IsJust (just a)

extract : ∀ {A : Set} {m : Maybe A} → IsJust m → A
extract {m = just x} found = x

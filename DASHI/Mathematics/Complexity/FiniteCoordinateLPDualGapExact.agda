module DASHI.Mathematics.Complexity.FiniteCoordinateLPDualGapExact where

-- General finite LP slack identity on the existing coordinate matrix.
-- Standard primal/dual weak duality; no strongly polynomial solver claim.
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicTreeGaugeCanonicalFreeBasisExact as F
import DASHI.Physics.YangMills.BalabanClayGate4FiniteCoordinateMatrixEquivalenceExact as M
import DASHI.Physics.YangMills.BalabanClayGate4FiniteCoordinateMatrixCompositionExact as C

addAssoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
addAssoc = Ring.solve-∀
addComm : ∀ a b → a + b ≡ b + a
addComm = Ring.solve-∀
addZeroL : ∀ a → 0ℚ + a ≡ a
addZeroL = Ring.solve-∀
addZeroR : ∀ a → a + 0ℚ ≡ a
addZeroR = Ring.solve-∀
mulOneL : ∀ a → 1ℚ * a ≡ a
mulOneL = Ring.solve-∀
mulOneR : ∀ a → a * 1ℚ ≡ a
mulOneR = Ring.solve-∀
mulZeroL : ∀ a → 0ℚ * a ≡ 0ℚ
mulZeroL = Ring.solve-∀
mulZeroR : ∀ a → a * 0ℚ ≡ 0ℚ
mulZeroR = Ring.solve-∀
distL : ∀ a b c → a * (b + c) ≡ a * b + a * c
distL = Ring.solve-∀
distR : ∀ a b c → (a + b) * c ≡ a * c + b * c
distR = Ring.solve-∀
mulAssoc : ∀ a b c → (a * b) * c ≡ a * (b * c)
mulAssoc = Ring.solve-∀

algebra : M.CommutativeSemiringLaws ℚ
algebra = record
  { zeroScalar = 0ℚ ; oneScalar = 1ℚ
  ; add = _+_ ; multiply = _*_
  ; addAssociative = addAssoc ; addCommutative = addComm
  ; addIdentityLeft = addZeroL ; addIdentityRight = addZeroR
  ; multiplyIdentityLeft = mulOneL ; multiplyIdentityRight = mulOneR
  ; multiplyZeroLeft = mulZeroL ; multiplyZeroRight = mulZeroR
  ; distributeLeft = distL ; distributeRight = distR }

laws : C.MatrixMultiplicationLaws ℚ
laws = record { semiring = algebra ; multiplyAssociative = mulAssoc }

sub : ∀ {n} → F.Vec ℚ n → F.Vec ℚ n → F.Vec ℚ n
sub F.vnil F.vnil = F.vnil
sub (a F.v∷ as) (b F.v∷ bs) = (a - b) F.v∷ sub as bs

dot : ∀ {n} → F.Vec ℚ n → F.Vec ℚ n → ℚ
dot = M.dot algebra

subRightStep : ∀ a b c u v →
  a * (b - c) + (u - v) ≡ (a * b + u) - (a * c + v)
subRightStep = Ring.solve-∀
subLeftStep : ∀ a b c u v →
  (a - b) * c + (u - v) ≡ (a * c + u) - (b * c + v)
subLeftStep = Ring.solve-∀

dotSubRight : ∀ {n} (a b c : F.Vec ℚ n) →
  dot a (sub b c) ≡ dot a b - dot a c
dotSubRight F.vnil F.vnil F.vnil = refl
dotSubRight (a F.v∷ as) (b F.v∷ bs) (c F.v∷ cs)
  rewrite dotSubRight as bs cs =
  subRightStep a b c (dot as bs) (dot as cs)

dotSubLeft : ∀ {n} (a b c : F.Vec ℚ n) →
  dot (sub a b) c ≡ dot a c - dot b c
dotSubLeft F.vnil F.vnil F.vnil = refl
dotSubLeft (a F.v∷ as) (b F.v∷ bs) (c F.v∷ cs)
  rewrite dotSubLeft as bs cs =
  subLeftStep a b c (dot as cs) (dot bs cs)

cancelMiddle : ∀ a b c → (a - b) + (b - c) ≡ a - c
cancelMiddle = Ring.solve-∀

-- Rectangular matrix: m primal inequalities, n primal coordinates.
-- rowTimesMatrix is the existing adjoint/transpose row action.
gap : ∀ {m n} (A : F.Vec (F.Vec ℚ n) m)
  (x c : F.Vec ℚ n) (y b : F.Vec ℚ m) →
  dot y (sub b (C.rectangularAction algebra A x))
    + dot (sub (C.rowTimesMatrix laws y A) c) x
  ≡ dot y b - dot c x
gap A x c y b
  rewrite dotSubRight y b (C.rectangularAction algebra A x)
        | dotSubLeft (C.rowTimesMatrix laws y A) c x
        | C.dotRowTimesMatrix laws y A x =
  cancelMiddle (dot y b) (dot y (C.rectangularAction algebra A x)) (dot c x)

-- Explicit ordered rational laws. These must be discharged from the
-- standard ordered field; no feasibility or algorithm is assumed.
record NonnegativeLaws : Set where
  field
    zeroOK : 0ℚ ≤ 0ℚ
    addOK : ∀ a b → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
    mulOK : ∀ a b → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b

data Nonnegative : ∀ {n} → F.Vec ℚ n → Set where
  empty : Nonnegative F.vnil
  cons : ∀ {n a} {as : F.Vec ℚ n} →
    0ℚ ≤ a → Nonnegative as → Nonnegative (a F.v∷ as)

dotNonnegative : ∀ {n} (order : NonnegativeLaws)
  (a b : F.Vec ℚ n) → Nonnegative a → Nonnegative b → 0ℚ ≤ dot a b
dotNonnegative order F.vnil F.vnil empty empty = NonnegativeLaws.zeroOK order
dotNonnegative order (a F.v∷ as) (b F.v∷ bs) (cons pa pas) (cons pb pbs) =
  NonnegativeLaws.addOK order (a * b) (dot as bs)
    (NonnegativeLaws.mulOK order a b pa pb)
    (dotNonnegative order as bs pas pbs)

open import Relation.Binary.PropositionalEquality using (subst)

gapNonnegative : ∀ {m n} (order : NonnegativeLaws)
  (A : F.Vec (F.Vec ℚ n) m) (x c : F.Vec ℚ n) (y b : F.Vec ℚ m) →
  Nonnegative x → Nonnegative y →
  Nonnegative (sub b (C.rectangularAction algebra A x)) →
  Nonnegative (sub (C.rowTimesMatrix laws y A) c) →
  0ℚ ≤ dot y b - dot c x
gapNonnegative order A x c y b px py ps pt =
  subst (0ℚ ≤_) (gap A x c y b)
    (NonnegativeLaws.addOK order _ _
      (dotNonnegative order y _ py ps)
      (dotNonnegative order _ x pt px))


-- Existing YM ordered-rational product donor, not a new order premise.
import Data.Rational.Properties as RP
import DASHI.Physics.YangMills.BalabanYM4CubicCouplingDriftTelescopeExact as Cubic

rationalOrder : NonnegativeLaws
rationalOrder = record
  { zeroOK = RP.≤-refl
  ; addOK = λ a b pa pb →
      subst (_≤ (a + b)) (addZeroL 0ℚ) (RP.+-mono-≤ pa pb)
  ; mulOK = Cubic.productNonnegative
  }


open import Data.Rational.Base using (-_)
open import Data.Product using (_×_; _,_)

minusSelf : ∀ a → a + (- a) ≡ 0ℚ
minusSelf = Ring.solve-∀
plusNegative : ∀ a b → b + (- a) ≡ b - a
plusNegative = Ring.solve-∀

subNonnegative : ∀ a b → a ≤ b → 0ℚ ≤ b - a
subNonnegative a b p =
  subst (0ℚ ≤_) (plusNegative a b)
    (subst (_≤ (b + (- a))) (minusSelf a)
      (RP.+-mono-≤ p RP.≤-refl))

data PointwiseLE : ∀ {n} → F.Vec ℚ n → F.Vec ℚ n → Set where
  nilLE : PointwiseLE F.vnil F.vnil
  consLE : ∀ {n a b} {as bs : F.Vec ℚ n} →
    a ≤ b → PointwiseLE as bs → PointwiseLE (a F.v∷ as) (b F.v∷ bs)

slackNonnegative : ∀ {n} (a b : F.Vec ℚ n) →
  PointwiseLE a b → Nonnegative (sub b a)
slackNonnegative F.vnil F.vnil nilLE = empty
slackNonnegative (a F.v∷ as) (b F.v∷ bs) (consLE p ps) =
  cons (subNonnegative a b p) (slackNonnegative as bs ps)

PrimalFeasible : ∀ {m n} → F.Vec (F.Vec ℚ n) m → F.Vec ℚ m → F.Vec ℚ n → Set
PrimalFeasible A b x = Nonnegative x × PointwiseLE (C.rectangularAction algebra A x) b

DualFeasible : ∀ {m n} → F.Vec (F.Vec ℚ n) m → F.Vec ℚ n → F.Vec ℚ m → Set
DualFeasible A c y = Nonnegative y × PointwiseLE c (C.rowTimesMatrix laws y A)

gapCancel : ∀ a b → a + (b - a) ≡ b
gapCancel = Ring.solve-∀

gapToOrder : ∀ a b → 0ℚ ≤ b - a → a ≤ b
gapToOrder a b p =
  subst (a ≤_) (gapCancel a b)
    (subst (_≤ (a + (b - a))) (addZeroR a)
      (RP.+-mono-≤ RP.≤-refl p))

weakDuality : ∀ {m n} (A : F.Vec (F.Vec ℚ n) m)
  (x c : F.Vec ℚ n) (y b : F.Vec ℚ m) →
  PrimalFeasible A b x → DualFeasible A c y → dot c x ≤ dot y b
weakDuality A x c y b (px , ps) (py , pt) =
  gapToOrder (dot c x) (dot y b)
    (gapNonnegative rationalOrder A x c y b px py
      (slackNonnegative (C.rectangularAction algebra A x) b ps)
      (slackNonnegative c (C.rowTimesMatrix laws y A) pt))

-- Endpoint: a feasible pair with matching objectives certifies both
-- optima against EVERY competing feasible point, without a search oracle.
primalOptimal : ∀ {m n} (A : F.Vec (F.Vec ℚ n) m)
  (x c : F.Vec ℚ n) (y b : F.Vec ℚ m) →
  PrimalFeasible A b x → DualFeasible A c y → dot c x ≡ dot y b →
  ∀ z → PrimalFeasible A b z → dot c z ≤ dot c x
primalOptimal A x c y b px py eq z pz =
  subst (dot c z ≤_) (sym eq) (weakDuality A z c y b pz py)

dualOptimal : ∀ {m n} (A : F.Vec (F.Vec ℚ n) m)
  (x c : F.Vec ℚ n) (y b : F.Vec ℚ m) →
  PrimalFeasible A b x → DualFeasible A c y → dot c x ≡ dot y b →
  ∀ z → DualFeasible A c z → dot y b ≤ dot z b
dualOptimal A x c y b px py eq z pz =
  subst (_≤ dot z b) eq (weakDuality A x c z b px pz)

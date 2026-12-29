module DASHI.Mathematics.CrossPollination.Base369FiniteOperatorRelationalShellExact where

-- Classical finite-field indicator interpolation and relational projection.
-- Giacobazzi, Ranzato, Scozzari, JACM 47(2), 2000, doi:10.1145/333979.333989:
-- pointwise completeness and complete shells. Original DASHI owners:
-- Base369TriTruthField, RecursiveFibreTower, TernaryComparisonSynthesisExact,
-- TrialecticBoundaryFaceNonfactorabilityExact, TrialecticThreeCellHyperform-
-- SynthesisExact and TypedHyperfabricPantsGluingBridgeExact.
-- Local contribution: all-arity finite expression compiler and actual
-- relational-shell counterexample on the original arithmetic/27 carrier.
-- This does NOT derive unrestricted real/complex functions or force a
-- trialectic mediator, psychological interpretation, or smooth pants gluing.

open import DASHI.Core.Prelude using
  (Nat; zero; suc; _≡_; refl; cong; cong₂; trans; sym; subst; Σ; _×_; _,_; ⊥)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
import Data.Fin.Base as Fin
open import Data.Rational.Base using (0ℚ; _-_)
import Base369 as Base
import DASHI.Foundations.Base369TriTruthField as F3
import DASHI.Cognition.RecursiveFibreTower as Tower
import DASHI.Reasoning.TernaryComparisonSynthesisExact as Synthesis
import DASHI.Reasoning.TernarySynthesisLogicQualificationExact as Logic
import DASHI.Foundations.DialecticCubieTetralemmaExact as Tetra
import DASHI.Reasoning.TrialecticBoundaryFaceNonfactorabilityExact as Face
import DASHI.Reasoning.TrialecticThreeCellHyperformSynthesisExact as Cell
import DASHI.Reasoning.TypedHyperfabricPantsGluingBridgeExact as Pants
import DASHI.Reasoning.RelationalBranchCobordismGeometry as Boundary
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent
import DASHI.Core.FactorsThroughCompletenessExact as Completeness
import DASHI.Core.CoarseFineRelativeFibreExact as Fibre
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as D
import DASHI.Mathematics.CrossPollination.BasrakPolySignThreeExact as Source

-- The original F3 labelling is low=0, mid=1, high=2. This is an
-- arithmetic chart, not a claim about semantic truth or balance.
T : Set
T = Base.TriTruth

delta : T → T → T
delta a x =
  F3.triAdd F3.triOne
    (F3.triNeg (F3.triMul (F3.triAdd x (F3.triNeg a))
                          (F3.triAdd x (F3.triNeg a))))

selectPoly : T → T → T → T → T
selectPoly x u v w =
  F3.triAdd (F3.triMul (delta Base.tri-low x) u)
    (F3.triAdd (F3.triMul (delta Base.tri-mid x) v)
               (F3.triMul (delta Base.tri-high x) w))

choose : T → T → T → T → T
choose Base.tri-low u v w = u
choose Base.tri-mid u v w = v
choose Base.tri-high u v w = w

selectCorrect : ∀ x u v w → selectPoly x u v w ≡ choose x u v w
selectCorrect Base.tri-low Base.tri-low Base.tri-low Base.tri-low = refl
selectCorrect Base.tri-low Base.tri-low Base.tri-low Base.tri-mid = refl
selectCorrect Base.tri-low Base.tri-low Base.tri-low Base.tri-high = refl
selectCorrect Base.tri-low Base.tri-low Base.tri-mid Base.tri-low = refl
selectCorrect Base.tri-low Base.tri-low Base.tri-mid Base.tri-mid = refl
selectCorrect Base.tri-low Base.tri-low Base.tri-mid Base.tri-high = refl
selectCorrect Base.tri-low Base.tri-low Base.tri-high Base.tri-low = refl
selectCorrect Base.tri-low Base.tri-low Base.tri-high Base.tri-mid = refl
selectCorrect Base.tri-low Base.tri-low Base.tri-high Base.tri-high = refl
selectCorrect Base.tri-low Base.tri-mid Base.tri-low Base.tri-low = refl
selectCorrect Base.tri-low Base.tri-mid Base.tri-low Base.tri-mid = refl
selectCorrect Base.tri-low Base.tri-mid Base.tri-low Base.tri-high = refl
selectCorrect Base.tri-low Base.tri-mid Base.tri-mid Base.tri-low = refl
selectCorrect Base.tri-low Base.tri-mid Base.tri-mid Base.tri-mid = refl
selectCorrect Base.tri-low Base.tri-mid Base.tri-mid Base.tri-high = refl
selectCorrect Base.tri-low Base.tri-mid Base.tri-high Base.tri-low = refl
selectCorrect Base.tri-low Base.tri-mid Base.tri-high Base.tri-mid = refl
selectCorrect Base.tri-low Base.tri-mid Base.tri-high Base.tri-high = refl
selectCorrect Base.tri-low Base.tri-high Base.tri-low Base.tri-low = refl
selectCorrect Base.tri-low Base.tri-high Base.tri-low Base.tri-mid = refl
selectCorrect Base.tri-low Base.tri-high Base.tri-low Base.tri-high = refl
selectCorrect Base.tri-low Base.tri-high Base.tri-mid Base.tri-low = refl
selectCorrect Base.tri-low Base.tri-high Base.tri-mid Base.tri-mid = refl
selectCorrect Base.tri-low Base.tri-high Base.tri-mid Base.tri-high = refl
selectCorrect Base.tri-low Base.tri-high Base.tri-high Base.tri-low = refl
selectCorrect Base.tri-low Base.tri-high Base.tri-high Base.tri-mid = refl
selectCorrect Base.tri-low Base.tri-high Base.tri-high Base.tri-high = refl
selectCorrect Base.tri-mid Base.tri-low Base.tri-low Base.tri-low = refl
selectCorrect Base.tri-mid Base.tri-low Base.tri-low Base.tri-mid = refl
selectCorrect Base.tri-mid Base.tri-low Base.tri-low Base.tri-high = refl
selectCorrect Base.tri-mid Base.tri-low Base.tri-mid Base.tri-low = refl
selectCorrect Base.tri-mid Base.tri-low Base.tri-mid Base.tri-mid = refl
selectCorrect Base.tri-mid Base.tri-low Base.tri-mid Base.tri-high = refl
selectCorrect Base.tri-mid Base.tri-low Base.tri-high Base.tri-low = refl
selectCorrect Base.tri-mid Base.tri-low Base.tri-high Base.tri-mid = refl
selectCorrect Base.tri-mid Base.tri-low Base.tri-high Base.tri-high = refl
selectCorrect Base.tri-mid Base.tri-mid Base.tri-low Base.tri-low = refl
selectCorrect Base.tri-mid Base.tri-mid Base.tri-low Base.tri-mid = refl
selectCorrect Base.tri-mid Base.tri-mid Base.tri-low Base.tri-high = refl
selectCorrect Base.tri-mid Base.tri-mid Base.tri-mid Base.tri-low = refl
selectCorrect Base.tri-mid Base.tri-mid Base.tri-mid Base.tri-mid = refl
selectCorrect Base.tri-mid Base.tri-mid Base.tri-mid Base.tri-high = refl
selectCorrect Base.tri-mid Base.tri-mid Base.tri-high Base.tri-low = refl
selectCorrect Base.tri-mid Base.tri-mid Base.tri-high Base.tri-mid = refl
selectCorrect Base.tri-mid Base.tri-mid Base.tri-high Base.tri-high = refl
selectCorrect Base.tri-mid Base.tri-high Base.tri-low Base.tri-low = refl
selectCorrect Base.tri-mid Base.tri-high Base.tri-low Base.tri-mid = refl
selectCorrect Base.tri-mid Base.tri-high Base.tri-low Base.tri-high = refl
selectCorrect Base.tri-mid Base.tri-high Base.tri-mid Base.tri-low = refl
selectCorrect Base.tri-mid Base.tri-high Base.tri-mid Base.tri-mid = refl
selectCorrect Base.tri-mid Base.tri-high Base.tri-mid Base.tri-high = refl
selectCorrect Base.tri-mid Base.tri-high Base.tri-high Base.tri-low = refl
selectCorrect Base.tri-mid Base.tri-high Base.tri-high Base.tri-mid = refl
selectCorrect Base.tri-mid Base.tri-high Base.tri-high Base.tri-high = refl
selectCorrect Base.tri-high Base.tri-low Base.tri-low Base.tri-low = refl
selectCorrect Base.tri-high Base.tri-low Base.tri-low Base.tri-mid = refl
selectCorrect Base.tri-high Base.tri-low Base.tri-low Base.tri-high = refl
selectCorrect Base.tri-high Base.tri-low Base.tri-mid Base.tri-low = refl
selectCorrect Base.tri-high Base.tri-low Base.tri-mid Base.tri-mid = refl
selectCorrect Base.tri-high Base.tri-low Base.tri-mid Base.tri-high = refl
selectCorrect Base.tri-high Base.tri-low Base.tri-high Base.tri-low = refl
selectCorrect Base.tri-high Base.tri-low Base.tri-high Base.tri-mid = refl
selectCorrect Base.tri-high Base.tri-low Base.tri-high Base.tri-high = refl
selectCorrect Base.tri-high Base.tri-mid Base.tri-low Base.tri-low = refl
selectCorrect Base.tri-high Base.tri-mid Base.tri-low Base.tri-mid = refl
selectCorrect Base.tri-high Base.tri-mid Base.tri-low Base.tri-high = refl
selectCorrect Base.tri-high Base.tri-mid Base.tri-mid Base.tri-low = refl
selectCorrect Base.tri-high Base.tri-mid Base.tri-mid Base.tri-mid = refl
selectCorrect Base.tri-high Base.tri-mid Base.tri-mid Base.tri-high = refl
selectCorrect Base.tri-high Base.tri-mid Base.tri-high Base.tri-low = refl
selectCorrect Base.tri-high Base.tri-mid Base.tri-high Base.tri-mid = refl
selectCorrect Base.tri-high Base.tri-mid Base.tri-high Base.tri-high = refl
selectCorrect Base.tri-high Base.tri-high Base.tri-low Base.tri-low = refl
selectCorrect Base.tri-high Base.tri-high Base.tri-low Base.tri-mid = refl
selectCorrect Base.tri-high Base.tri-high Base.tri-low Base.tri-high = refl
selectCorrect Base.tri-high Base.tri-high Base.tri-mid Base.tri-low = refl
selectCorrect Base.tri-high Base.tri-high Base.tri-mid Base.tri-mid = refl
selectCorrect Base.tri-high Base.tri-high Base.tri-mid Base.tri-high = refl
selectCorrect Base.tri-high Base.tri-high Base.tri-high Base.tri-low = refl
selectCorrect Base.tri-high Base.tri-high Base.tri-high Base.tri-mid = refl
selectCorrect Base.tri-high Base.tri-high Base.tri-high Base.tri-high = refl

-- Syntax generated ONLY from constants, variables, and the original
-- triAdd/triMul/triNeg. No function-valued opaque literal or selector primitive.
data Expr (n : Nat) : Set where
  lit : T → Expr n
  var : Fin.Fin n → Expr n
  plus times : Expr n → Expr n → Expr n
  neg : Expr n → Expr n

eval : ∀ {n} → Expr n → Vec T n → T
eval (lit c) xs = c
eval (var i) xs = lookup xs i
eval (plus e f) xs = F3.triAdd (eval e xs) (eval f xs)
eval (times e f) xs = F3.triMul (eval e xs) (eval f xs)
eval (neg e) xs = F3.triNeg (eval e xs)

weaken : ∀ {n} → Expr n → Expr (suc n)
weaken (lit c) = lit c
weaken (var i) = var (Fin.suc i)
weaken (plus e f) = plus (weaken e) (weaken f)
weaken (times e f) = times (weaken e) (weaken f)
weaken (neg e) = neg (weaken e)

weakenExact : ∀ {n} (e : Expr n) x xs →
  eval (weaken e) (x ∷ xs) ≡ eval e xs
weakenExact (lit c) x xs = refl
weakenExact (var i) x xs = refl
weakenExact (plus e f) x xs = cong₂ F3.triAdd (weakenExact e x xs) (weakenExact f x xs)
weakenExact (times e f) x xs = cong₂ F3.triMul (weakenExact e x xs) (weakenExact f x xs)
weakenExact (neg e) x xs = cong F3.triNeg (weakenExact e x xs)

deltaExpr : ∀ {n} → T → Expr n → Expr n
deltaExpr a e =
  plus (lit F3.triOne)
    (neg (times (plus e (lit (F3.triNeg a))) (plus e (lit (F3.triNeg a)))))

selectExpr : ∀ {n} → Expr n → Expr n → Expr n → Expr n → Expr n
selectExpr e u v w =
  plus (times (deltaExpr Base.tri-low e) u)
    (plus (times (deltaExpr Base.tri-mid e) v)
          (times (deltaExpr Base.tri-high e) w))

-- Arbitrary finite arity; the only inspection of f occurs at the finite
-- leaves. Structural recursion on n constructs an actual field term.
compile : (n : Nat) → (Vec T n → T) → Expr n
compile zero f = lit (f [])
compile (suc n) f =
  selectExpr (var Fin.zero)
    (weaken (compile n (λ xs → f (Base.tri-low ∷ xs))))
    (weaken (compile n (λ xs → f (Base.tri-mid ∷ xs))))
    (weaken (compile n (λ xs → f (Base.tri-high ∷ xs))))

chooseExact : ∀ {n} (f : Vec T (suc n) → T) x xs →
  choose x (f (Base.tri-low ∷ xs)) (f (Base.tri-mid ∷ xs))
           (f (Base.tri-high ∷ xs)) ≡ f (x ∷ xs)
chooseExact f Base.tri-low xs = refl
chooseExact f Base.tri-mid xs = refl
chooseExact f Base.tri-high xs = refl

compileCorrect : ∀ n (f : Vec T n → T) xs → eval (compile n f) xs ≡ f xs
compileCorrect zero f [] = refl
compileCorrect (suc n) f (x ∷ xs)
  rewrite weakenExact (compile n (λ ys → f (Base.tri-low ∷ ys))) x xs
        | weakenExact (compile n (λ ys → f (Base.tri-mid ∷ ys))) x xs
        | weakenExact (compile n (λ ys → f (Base.tri-high ∷ ys))) x xs
        | compileCorrect n (λ ys → f (Base.tri-low ∷ ys)) xs
        | compileCorrect n (λ ys → f (Base.tri-mid ∷ ys)) xs
        | compileCorrect n (λ ys → f (Base.tri-high ∷ ys)) xs =
  trans (selectCorrect x (f (Base.tri-low ∷ xs)) (f (Base.tri-mid ∷ xs))
                         (f (Base.tri-high ∷ xs))) (chooseExact f x xs)

-- The existing 27 unary predicate tables all have such a field expression.
predicateTerm : Tower.LevelTwoCode → Expr 1
predicateTerm table =
  compile 1 (λ { (x ∷ []) → Tower.decodeLevelTwo table x })

predicateTermExact : ∀ table x →
  eval (predicateTerm table) (x ∷ []) ≡ Tower.decodeLevelTwo table x
predicateTermExact table x =
  compileCorrect 1 (λ { (y ∷ []) → Tower.decodeLevelTwo table y }) (x ∷ [])

-- GRS partition saturations: retain joint membership instead of only the
-- two independent witnesses. These are membership-level statements, no
-- intensional equality of functions or powerset extensionality is assumed.
Hull : ∀ {A O P : Set} → (A → O) → (A → P) → (A → Set) → A → Set
Hull C R X x = Completeness.Saturates C X x × Completeness.Saturates R X x

hullContains : ∀ {A O P : Set} (C : A → O) (R : A → P) X x →
  X x → Hull C R X x
hullContains C R X x h = (x , (h , refl)) , (x , (h , refl))

hullMonotone : ∀ {A O P : Set} (C : A → O) (R : A → P) {X Y : A → Set} →
  (∀ x → X x → Y x) → ∀ x → Hull C R X x → Hull C R Y x
hullMonotone C R inc x ((a , (ha , ea)) , (b , (hb , eb))) =
  (a , (inc a ha , ea)) , (b , (inc b hb , eb))

hullContract : ∀ {A O P : Set} (C : A → O) (R : A → P) X x →
  Hull C R (Hull C R X) x → Hull C R X x
hullContract C R X x
  ((u , (((a , (ha , ea)) , _) , eu)) ,
   (v , ((_ , (b , (hb , eb))) , ev))) =
  (a , (ha , trans ea eu)) , (b , (hb , trans eb ev))

Joint : ∀ {A O P : Set} → (A → O) → (A → P) → (A → Set) → A → Set
Joint {A} C R X x = Σ A (λ y → X y × (C y ≡ C x) × (R y ≡ R x))

jointInHull : ∀ {A O P : Set} (C : A → O) (R : A → P) X x →
  Joint C R X x → Hull C R X x
jointInHull C R X x (y , (hy , (ec , er))) = (y , (hy , ec)) , (y , (hy , er))

jointExact : ∀ {A O P : Set} (C : A → O) (R : A → P) →
  (∀ x y → C x ≡ C y → R x ≡ R y → x ≡ y) →
  ∀ X x → Joint C R X x → X x
jointExact C R sep X x (y , (hy , (ec , er))) = subst X (sep y x ec er) hy

-- Involution shell: the two witnesses swap under N. This is the actual
-- restricted complete shell calculation (preimage equals image for N²=id).
shellNegForward : ∀ {A O : Set} (N : A → A) →
  (∀ x → N (N x) ≡ x) → (C : A → O) → ∀ X x →
  Hull C (λ z → C (N z)) (λ z → X (N z)) x →
  Hull C (λ z → C (N z)) X (N x)
shellNegForward N inv C X x ((u , (hu , eu)) , (v , (hv , ev))) =
  (N v , (hv , ev)) ,
  (N u , (hu , trans (cong C (inv u)) (trans eu (sym (cong C (inv x))))))

shellNegBackward : ∀ {A O : Set} (N : A → A) →
  (∀ x → N (N x) ≡ x) → (C : A → O) → ∀ X x →
  Hull C (λ z → C (N z)) X (N x) →
  Hull C (λ z → C (N z)) (λ z → X (N z)) x
shellNegBackward N inv C X x ((u , (hu , eu)) , (v , (hv , ev))) =
  (N v , (subst X (sym (inv v)) hv , trans ev (cong C (inv x)))) ,
  (N u , (subst X (sym (inv u)) hu , trans (cong C (inv u)) eu))

-- Every refinement of C that is equivariant under N is at least this
-- precise. This is the maximality direction of the unrestricted shell.
shellMaximal : ∀ {A O : Set} (N : A → A) →
  (∀ x → N (N x) ≡ x) → (C : A → O) →
  (r : (A → Set) → A → Set) →
  (∀ X x → r X x → Completeness.Saturates C X x) →
  (∀ X x → r X x → r (λ z → X (N z)) (N x)) →
  ∀ X x → r X x → Hull C (λ z → C (N z)) X x
shellMaximal N inv C r below stable X x h
  with below (λ z → X (N z)) (N x) (stable X x h)
... | y , (hy , eq) =
  below X x h , (N y , (hy , trans (cong C (inv y)) eq))

antiObserve : E.Eisenstein → E.Eisenstein
antiObserve x = D.coarse (Source.anti x)

antipodalJointExact : ∀ X x → Joint D.coarse antiObserve X x → X x
antipodalJointExact =
  jointExact D.coarse antiObserve
    (λ x y ec er → Fibre.coarseAndRelativeFineDetermineState
      Source.antipodalReopening {left = x} {right = y} ec er)

-- Actual directional relation: two joint possibilities produce a false
-- cross combination in the separate marginal shell.
oneMinusOmega twoMinusTwoOmega oneMinusTwoOmega : E.Eisenstein
oneMinusOmega = E.eisenstein E.qOne E.qMinusOne
twoMinusTwoOmega = E.eisenstein E.qTwo (0ℚ - E.qTwo)
oneMinusTwoOmega = E.eisenstein E.qOne (0ℚ - E.qTwo)

data OriginalRelation : E.Eisenstein → Set where
  originalOne : OriginalRelation oneMinusOmega
  originalTwo : OriginalRelation twoMinusTwoOmega

shellAddsCross : Hull D.coarse antiObserve OriginalRelation oneMinusTwoOmega
shellAddsCross =
  (oneMinusOmega , (originalOne , refl)) ,
  (twoMinusTwoOmega , (originalTwo , refl))

crossNotOriginal : OriginalRelation oneMinusTwoOmega → ⊥
crossNotOriginal ()

crossNotJoint : Joint D.coarse antiObserve OriginalRelation oneMinusTwoOmega → ⊥
crossNotJoint h = crossNotOriginal (antipodalJointExact OriginalRelation oneMinusTwoOmega h)

-- Actual 27-state synthesis carrier, with three distinct F3 sum-class
-- relations. Each edge projection of each relation is full.
data Edge : Set where
  ab bc ca : Edge

edge : Edge → Synthesis.SynthesisChoice27 → Synthesis.Comparison9
edge ab (a , (b , c)) = a , b
edge bc (a , (b , c)) = b , c
edge ca (a , (b , c)) = c , a

sum3 : Synthesis.SynthesisChoice27 → T
sum3 (a , (b , c)) = F3.triAdd (F3.triAdd a b) c

Relation : T → Synthesis.SynthesisChoice27 → Set
Relation s x = sum3 x ≡ s

Possible : T → Edge → Synthesis.Comparison9 → Set
Possible s e xy = Σ Synthesis.SynthesisChoice27
  (λ x → Relation s x × (edge e x ≡ xy))

-- Arbitrary-arity analogue: every (k-1)-coordinate projection of
-- every sum class in T^k is full. Fill the missing coordinate using
-- the original field inverse. This is not inferred from the 27-cell count.
sumT : ∀ {n} → Vec T n → T
sumT [] = F3.triZero
sumT (x ∷ xs) = F3.triAdd x (sumT xs)

missing : T → T → T
missing a s = F3.triAdd (F3.triNeg a) s

missingExact : ∀ a s → F3.triAdd a (missing a s) ≡ s
missingExact a s =
  trans (F3.triAdd-assoc a (F3.triNeg a) s)
    (trans (cong (λ z → F3.triAdd z s) (F3.triAdd-inverseʳ a))
           (F3.triAdd-identityˡ s))

fill : ∀ {n} → Fin.Fin (suc n) → T → Vec T n → Vec T (suc n)
fill Fin.zero s xs = missing (sumT xs) s ∷ xs
fill {suc n} (Fin.suc i) s (x ∷ xs) =
  x ∷ fill i (missing x s) xs

omit : ∀ {n} → Fin.Fin (suc n) → Vec T (suc n) → Vec T n
omit Fin.zero (x ∷ xs) = xs
omit {suc n} (Fin.suc i) (x ∷ xs) = x ∷ omit i xs

fillSum : ∀ {n} (i : Fin.Fin (suc n)) s (xs : Vec T n) →
  sumT (fill i s xs) ≡ s
fillSum Fin.zero s xs =
  trans (F3.triAdd-comm (missing (sumT xs) s) (sumT xs))
        (missingExact (sumT xs) s)
fillSum {suc n} (Fin.suc i) s (x ∷ xs) =
  trans (cong (F3.triAdd x) (fillSum i (missing x s) xs))
        (missingExact x s)

fillOmit : ∀ {n} (i : Fin.Fin (suc n)) s (xs : Vec T n) →
  omit i (fill i s xs) ≡ xs
fillOmit Fin.zero s xs = refl
fillOmit {suc n} (Fin.suc i) s (x ∷ xs) =
  cong (x ∷_) (fillOmit i (missing x s) xs)

sumClassCompletesEveryOmission :
  ∀ {n} (i : Fin.Fin (suc n)) s (xs : Vec T n) →
  Σ (Vec T (suc n)) (λ ys → (sumT ys ≡ s) × (omit i ys ≡ xs))
sumClassCompletesEveryOmission i s xs =
  fill i s xs , (fillSum i s xs , fillOmit i s xs)

toSynthesis : Vec T 3 → Synthesis.SynthesisChoice27
toSynthesis (a ∷ b ∷ c ∷ []) = Synthesis.makeSynthesisChoice a b c

sum3Vector : ∀ v → sum3 (toSynthesis v) ≡ sumT v
sum3Vector (a ∷ b ∷ c ∷ [])
  rewrite F3.triAdd-identityʳ c = sym (F3.triAdd-assoc a b c)

idxAB idxBC idxCA : Fin.Fin 3
idxAB = Fin.suc (Fin.suc Fin.zero)
idxBC = Fin.zero
idxCA = Fin.suc Fin.zero

pairFromVector : Vec T 2 → Synthesis.Comparison9
pairFromVector (a ∷ b ∷ []) = a , b

reversePair : Synthesis.Comparison9 → Synthesis.Comparison9
reversePair (a , b) = b , a

abEdgeOmit : ∀ v → edge ab (toSynthesis v) ≡ pairFromVector (omit idxAB v)
abEdgeOmit (a ∷ b ∷ c ∷ []) = refl

bcEdgeOmit : ∀ v → edge bc (toSynthesis v) ≡ pairFromVector (omit idxBC v)
bcEdgeOmit (a ∷ b ∷ c ∷ []) = refl

caEdgeOmit : ∀ v → edge ca (toSynthesis v) ≡ reversePair (pairFromVector (omit idxCA v))
caEdgeOmit (a ∷ b ∷ c ∷ []) = refl

-- The original 27-cell consumer now uses the arbitrary-arity theorem.
completeEdge : ∀ s e xy → Possible s e xy
completeEdge s ab (a , b) =
  let xs = a ∷ b ∷ []
      v = fill idxAB s xs
  in toSynthesis v ,
    (trans (sum3Vector v) (fillSum idxAB s xs) ,
     trans (abEdgeOmit v) (cong pairFromVector (fillOmit idxAB s xs)))
completeEdge s bc (b , c) =
  let xs = b ∷ c ∷ []
      v = fill idxBC s xs
  in toSynthesis v ,
    (trans (sum3Vector v) (fillSum idxBC s xs) ,
     trans (bcEdgeOmit v) (cong pairFromVector (fillOmit idxBC s xs)))
completeEdge s ca (c , a) =
  let xs = a ∷ c ∷ []
      v = fill idxCA s xs
  in toSynthesis v ,
    (trans (sum3Vector v) (fillSum idxCA s xs) ,
     trans (caEdgeOmit v)
       (cong (λ w → reversePair (pairFromVector w)) (fillOmit idxCA s xs)))

sameEdgeShadows : ∀ s t e xy → Possible s e xy → Possible t e xy
sameEdgeShadows s t e xy _ = completeEdge t e xy

allZero : Synthesis.SynthesisChoice27
allZero = Synthesis.makeSynthesisChoice Base.tri-low Base.tri-low Base.tri-low

zeroRelationContainsCentre : Relation Base.tri-low allZero
zeroRelationContainsCentre = refl

oneRelationRejectsCentre : Relation Base.tri-mid allZero → ⊥
oneRelationRejectsCentre ()

-- The literal original trialectic non-descent and pants seam remain the
-- governing typed interfaces, not promoted by the arithmetic fixture.
originalFaceNonDescent :
  Descent.FactorsThrough Face.boundaryObserver Face.faceConsumer → ⊥
originalFaceNonDescent = Face.triadicFaceCannotFactorThroughThreeEdges

originalStructuredNonDescent :
  Descent.FactorsThrough Cell.structuredBoundaryObserver Cell.structuredFaceConsumer → ⊥
originalStructuredNonDescent = Cell.structuredThreeCellBoundaryDoesNotDetermineFace

originalSeam :
  Pants.seamInterface Pants.canonicalPantsGluing ≡ Boundary.outerInnerMatch
originalSeam = Pants.canonicalPantsGluingReusesExactInterfaceMatch

-- The original logical qualification has a genuinely different retained
-- residual. Arithmetic F3 labels do not identify both/neither support.
bothAndNeitherShareSynthesis : ∀ c →
  Logic.synthesisCarrier (Logic.bothSupportedQualification c) ≡
  Logic.synthesisCarrier (Logic.neitherEstablishedQualification c)
bothAndNeitherShareSynthesis c = refl

bothNotNeither : Tetra.bothSupported ≡ Tetra.neitherEstablished → ⊥
bothNotNeither ()

qualifiedStatesDistinct : ∀ c →
  Logic.bothSupportedQualification c ≡ Logic.neitherEstablishedQualification c → ⊥
qualifiedStatesDistinct c eq = bothNotNeither (cong Logic.tetralemmaPosition eq)

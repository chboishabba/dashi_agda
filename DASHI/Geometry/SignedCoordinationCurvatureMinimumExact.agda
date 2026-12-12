module DASHI.Geometry.SignedCoordinationCurvatureMinimumExact where

-- Classical Euler/Gauss-Bonnet for equilateral triangular surfaces.
-- This is the exact discrete signed residual optimization, not a claim
-- that arbitrary physical triangulations minimize this cost.
-- Residual magnitude m+1 is encoded with an explicit sign.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
open import Data.Nat.Base using (_≤_)
open import Data.Nat.Tactic.RingSolver renaming (solve to natSolve)
open import Data.List.Base using (length; _++_; map)
open import Agda.Builtin.Bool using (Bool; true; false)
import Data.Nat.Properties as N
open import Data.Product using (_×_; _,_)

data Defect : Set where
  flat : Defect
  pos neg : Nat → Defect

magnitude : Defect → Nat
magnitude flat = zero
magnitude (pos n) = suc n
magnitude (neg n) = suc n

positive negative : Defect → Nat
positive flat = zero
positive (pos n) = suc n
positive (neg n) = zero
negative flat = zero
negative (pos n) = zero
negative (neg n) = suc n

extra : Defect → Nat
extra flat = zero
extra (pos n) = n * suc n
extra (neg n) = n * suc n

square : Defect → Nat
square d = magnitude d * magnitude d

-- Pointwise integer gap: a nonzero residual of magnitude 1+m costs
-- magnitude + m(m+1). No real relaxation of the discrete defects.
squareSplit : (d : Defect) → square d ≡ magnitude d + extra d
squareSplit flat = refl
squareSplit (pos n) = refl
squareSplit (neg n) = refl

absSplit : (d : Defect) → magnitude d ≡ positive d + negative d
absSplit flat = refl
absSplit (pos n) = sym (N.+-identityʳ (suc n))
absSplit (neg n) = refl

sum : (Defect → Nat) → List Defect → Nat
sum f [] = zero
sum f (d ∷ ds) = f d + sum f ds

sumCong : (f g : Defect → Nat) → ((d : Defect) → f d ≡ g d) →
  (ds : List Defect) → sum f ds ≡ sum g ds
sumCong f g eq [] = refl
sumCong f g eq (d ∷ ds) = cong₂ _+_ (eq d) (sumCong f g eq ds)

shuffle : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
shuffle a b c d =
  trans (N.+-assoc a b (c + d))
    (trans (cong (a +_) (sym (N.+-assoc b c d)))
      (trans (cong (λ z → a + (z + d)) (N.+-comm b c))
        (trans (cong (a +_) (N.+-assoc c b d))
          (sym (N.+-assoc a c (b + d))))))

sumSplit : (f g : Defect → Nat) → (ds : List Defect) →
  sum (λ d → f d + g d) ds ≡ sum f ds + sum g ds
sumSplit f g [] = refl
sumSplit f g (d ∷ ds) =
  trans (cong ((f d + g d) +_) (sumSplit f g ds))
    (shuffle (f d) (g d) (sum f ds) (sum g ds))

energy positiveMass negativeMass excess : List Defect → Nat
energy = sum square
positiveMass = sum positive
negativeMass = sum negative
excess = sum extra

energyExact : (ds : List Defect) →
  energy ds ≡ (positiveMass ds + negativeMass ds) + excess ds
energyExact ds =
  trans (sumCong square (λ d → magnitude d + extra d) squareSplit ds)
    (trans (sumSplit magnitude extra ds)
      (cong (_+ excess ds)
        (trans (sumCong magnitude (λ d → positive d + negative d) absSplit ds)
          (sumSplit positive negative ds))))

-- If sum of positive residual minus negative residual = target,
-- the complete energy gap is twice negative mass plus excess.
positiveBudget : (ds : List Defect) (target : Nat) →
  positiveMass ds ≡ target + negativeMass ds →
  energy ds ≡ target + (negativeMass ds + (negativeMass ds + excess ds))
positiveBudget ds target h =
  trans (energyExact ds)
    (trans (cong (λ p → (p + negativeMass ds) + excess ds) h)
      (trans (N.+-assoc (target + negativeMass ds) (negativeMass ds) (excess ds))
        (N.+-assoc target (negativeMass ds) (negativeMass ds + excess ds))))

negativeBudget : (ds : List Defect) (target : Nat) →
  negativeMass ds ≡ target + positiveMass ds →
  energy ds ≡ target + (positiveMass ds + (positiveMass ds + excess ds))
negativeBudget ds target h =
  trans (energyExact ds)
    (trans (cong (_+ excess ds) (N.+-comm (positiveMass ds) (negativeMass ds)))
      (trans (cong (λ p → (p + positiveMass ds) + excess ds) h)
        (trans (N.+-assoc (target + positiveMass ds) (positiveMass ds) (excess ds))
          (N.+-assoc target (positiveMass ds) (positiveMass ds + excess ds)))))

sphereBound : (ds : List Defect) →
  positiveMass ds ≡ 12 + negativeMass ds → 12 ≤ energy ds
sphereBound ds budget rewrite positiveBudget ds 12 budget =
  N.m≤m+n 12 (negativeMass ds + (negativeMass ds + excess ds))

leftZero : (a b : Nat) → a + b ≡ zero → a ≡ zero
leftZero zero b eq = refl
leftZero (suc a) b ()

rightZero : (a b : Nat) → a + b ≡ zero → b ≡ zero
rightZero zero b eq = eq
rightZero (suc a) b ()

cancelPrefix : (a b : Nat) → a + b ≡ a → b ≡ zero
cancelPrefix zero b eq = eq
cancelPrefix (suc a) b eq = cancelPrefix a b (sucInject eq)
  where
  sucInject : ∀ {x y : Nat} → suc x ≡ suc y → x ≡ y
  sucInject refl = refl

-- Exactly the allowed local minimizing configurations.
data FlatOrPositiveOne : List Defect → Set where
  empty : FlatOrPositiveOne []
  keepFlat : ∀ {ds} → FlatOrPositiveOne ds → FlatOrPositiveOne (flat ∷ ds)
  keepFive : ∀ {ds} → FlatOrPositiveOne ds → FlatOrPositiveOne (pos zero ∷ ds)

localMinimal : (ds : List Defect) → negativeMass ds ≡ zero →
  excess ds ≡ zero → FlatOrPositiveOne ds
localMinimal [] n e = empty
localMinimal (flat ∷ ds) n e = keepFlat (localMinimal ds n e)
localMinimal (pos zero ∷ ds) n e = keepFive (localMinimal ds n e)
localMinimal (pos (suc n) ∷ ds) negZero ()
localMinimal (neg n ∷ ds) () e

fiveCount : List Defect → Nat
fiveCount [] = zero
fiveCount (pos zero ∷ ds) = suc (fiveCount ds)
fiveCount (_ ∷ ds) = fiveCount ds

positiveCount : ∀ {ds} → FlatOrPositiveOne ds → positiveMass ds ≡ fiveCount ds
positiveCount empty = refl
positiveCount (keepFlat h) = positiveCount h
positiveCount (keepFive h) = cong suc (positiveCount h)

sphereEquality : (ds : List Defect) → positiveMass ds ≡ 12 + negativeMass ds →
  energy ds ≡ 12 → FlatOrPositiveOne ds × (fiveCount ds ≡ 12)
sphereEquality ds budget minimum = shape , count
  where
  gapZero : negativeMass ds + (negativeMass ds + excess ds) ≡ zero
  gapZero = cancelPrefix 12 _ (trans (sym (positiveBudget ds 12 budget)) minimum)
  nZero : negativeMass ds ≡ zero
  nZero = leftZero (negativeMass ds) _ gapZero
  eZero : excess ds ≡ zero
  eZero = rightZero (negativeMass ds) (excess ds)
    (rightZero (negativeMass ds) _ gapZero)
  shape : FlatOrPositiveOne ds
  shape = localMinimal ds nZero eZero
  count : fiveCount ds ≡ 12
  count = trans (sym (positiveCount shape))
    (trans budget (trans (cong (12 +_) nZero) refl))

-- Actual minimizing 12-site residual witness (icosahedron vertices).
icosahedralDefects : List Defect
icosahedralDefects = pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ []

icosahedralBudget : positiveMass icosahedralDefects ≡ 12 + negativeMass icosahedralDefects
icosahedralBudget = refl

icosahedralEnergy : energy icosahedralDefects ≡ 12
icosahedralEnergy = refl


-- Bind the signed residual to the actual integer coordination number.
-- degree 6 is flat; degrees 0..5 have positive curvature; degree >=7
-- has negative curvature. A genuine closed surface imposes its own
-- incidence conditions, rather than assuming every degree list is realizable.
fromDegree : Nat → Defect
fromDegree 0 = pos 5
fromDegree 1 = pos 4
fromDegree 2 = pos 3
fromDegree 3 = pos 2
fromDegree 4 = pos 1
fromDegree 5 = pos 0
fromDegree 6 = flat
fromDegree (suc (suc (suc (suc (suc (suc (suc n))))))) = neg n

degreeLocal : (d : Nat) →
  d + positive (fromDegree d) ≡ 6 + negative (fromDegree d)
degreeLocal 0 = refl
degreeLocal 1 = refl
degreeLocal 2 = refl
degreeLocal 3 = refl
degreeLocal 4 = refl
degreeLocal 5 = refl
degreeLocal 6 = refl
degreeLocal (suc (suc (suc (suc (suc (suc (suc n))))))) = cong (λ k → suc (suc (suc (suc (suc (suc (suc k))))))) (N.+-identityʳ n)

defects : List Nat → List Defect
defects [] = []
defects (d ∷ ds) = fromDegree d ∷ defects ds

degreeSum : List Nat → Nat
degreeSum [] = zero
degreeSum (d ∷ ds) = d + degreeSum ds

degreeBudget : (ds : List Nat) →
  degreeSum ds + positiveMass (defects ds) ≡
  6 * length ds + negativeMass (defects ds)
degreeBudget [] = refl
degreeBudget (d ∷ ds) =
  trans (shuffle d (degreeSum ds) (positive (fromDegree d)) (positiveMass (defects ds)))
    (trans (cong₂ _+_ (degreeLocal d) (degreeBudget ds))
      (trans (shuffle 6 (negative (fromDegree d)) (6 * length ds) (negativeMass (defects ds)))
        (natSolve (negative (fromDegree d) ∷ length ds ∷ negativeMass (defects ds) ∷ []))))

cancelLeft : (k a b : Nat) → k + a ≡ k + b → a ≡ b
cancelLeft zero a b eq = eq
cancelLeft (suc k) a b eq = cancelLeft k a b (inject eq)
  where
  inject : ∀ {x y : Nat} → suc x ≡ suc y → x ≡ y
  inject refl = refl

cancelRight : (k a b : Nat) → a + k ≡ b + k → a ≡ b
cancelRight k a b eq =
  cancelLeft k a b (trans (N.+-comm k a) (trans eq (N.+-comm b k)))

-- Double-counted edge incidence and Euler characteristic two give
-- 6V=2E+12. All arithmetic is constructive over Nat, no truncating
-- subtraction or appeal to a fitted curvature penalty.
sphereIncidence : (v e f : Nat) → v + f ≡ e + 2 → 3 * f ≡ 2 * e →
  6 * v ≡ 2 * e + 12
sphereIncidence v e f euler triangles =
  cancelRight (4 * e) (6 * v) (2 * e + 12)
    (trans (left v e)
      (trans (cong (λ z → 6 * v + 2 * z) (sym triangles))
        (trans (middle v f)
          (trans (cong (6 *_) euler) (right e)))))
  where
  left : (v e : Nat) → 6 * v + 4 * e ≡ 6 * v + 2 * (2 * e)
  left v e = natSolve (v ∷ e ∷ [])
  middle : (v f : Nat) → 6 * v + 2 * (3 * f) ≡ 6 * (v + f)
  middle v f = natSolve (v ∷ f ∷ [])
  right : (e : Nat) → 6 * (e + 2) ≡ (2 * e + 12) + 4 * e
  right e = natSolve (e ∷ [])

record ClosedSphereCounts : Set where
  constructor sphereCounts
  field
    degrees : List Nat
    edges faces : Nat
    handshake : degreeSum degrees ≡ 2 * edges
    triangleIncidence : 3 * faces ≡ 2 * edges
    euler : length degrees + faces ≡ edges + 2
open ClosedSphereCounts public

derivedSphereBudget : (c : ClosedSphereCounts) →
  positiveMass (defects (degrees c)) ≡ 12 + negativeMass (defects (degrees c))
derivedSphereBudget c =
  cancelLeft (2 * edges c) _ _
    (trans (cong (_+ positiveMass (defects (degrees c))) (sym (handshake c)))
      (trans (degreeBudget (degrees c))
        (trans (cong (_+ negativeMass (defects (degrees c)))
          (sphereIncidence (length (degrees c)) (edges c) (faces c) (euler c) (triangleIncidence c)))
          (N.+-assoc (2 * edges c) 12 (negativeMass (defects (degrees c)))))))

sphereCountsMinimum : (c : ClosedSphereCounts) → 12 ≤ energy (defects (degrees c))
sphereCountsMinimum c = sphereBound (defects (degrees c)) (derivedSphereBudget c)

sphereCountsEquality : (c : ClosedSphereCounts) → energy (defects (degrees c)) ≡ 12 →
  FlatOrPositiveOne (defects (degrees c)) × (fiveCount (defects (degrees c)) ≡ 12)
sphereCountsEquality c = sphereEquality (defects (degrees c)) (derivedSphereBudget c)

-- Actual icosahedron triangle list: top=0, bottom=11,
-- upper pentagonal ring=1..5, lower=6..10. Ten band triangles.
record Face : Set where
  constructor face
  field
    i j k : Nat
open Face

icosahedron : List Face
icosahedron =
face 0 1 2 ∷
  face 1 6 2 ∷
  face 2 6 7 ∷
  face 11 7 6 ∷
  face 0 2 3 ∷
  face 2 7 3 ∷
  face 3 7 8 ∷
  face 11 8 7 ∷
  face 0 3 4 ∷
  face 3 8 4 ∷
  face 4 8 9 ∷
  face 11 9 8 ∷
  face 0 4 5 ∷
  face 4 9 5 ∷
  face 5 9 10 ∷
  face 11 10 9 ∷
  face 0 5 1 ∷
  face 5 10 1 ∷
  face 1 10 6 ∷
  face 11 6 10 ∷ []

bit : Bool → Nat
bit true = 1
bit false = 0

incidenceAt : Nat → List Face → Nat
incidenceAt v [] = 0
incidenceAt v (face a b c ∷ fs) =
  bit (v == a) + bit (v == b) + bit (v == c) + incidenceAt v fs

icosahedronDegrees : List Nat
icosahedronDegrees =
incidenceAt 0 icosahedron ∷
  incidenceAt 1 icosahedron ∷
  incidenceAt 2 icosahedron ∷
  incidenceAt 3 icosahedron ∷
  incidenceAt 4 icosahedron ∷
  incidenceAt 5 icosahedron ∷
  incidenceAt 6 icosahedron ∷
  incidenceAt 7 icosahedron ∷
  incidenceAt 8 icosahedron ∷
  incidenceAt 9 icosahedron ∷
  incidenceAt 10 icosahedron ∷
  incidenceAt 11 icosahedron ∷ []

-- Count actual unordered edges rather than assigning the classical 30
-- by hand. Each candidate pair occurs zero or two times in the face list.
record VertexPair : Set where
  constructor edge
  field
    u v : Nat
open VertexPair

vertexPairs : List Nat → List VertexPair
vertexPairs [] = []
vertexPairs (x ∷ xs) = map (edge x) xs ++ vertexPairs xs

vertices : List Nat
vertices = 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ 8 ∷ 9 ∷ 10 ∷ 11 ∷ []

or and : Bool → Bool → Bool
or true _ = true
or false b = b
and true b = b
and false _ = false

contains : Nat → Face → Bool
contains v (face a b c) = or (v == a) (or (v == b) (v == c))

edgeIncidence : VertexPair → List Face → Nat
edgeIncidence q [] = 0
edgeIncidence q (f ∷ fs) =
  bit (and (contains (u q) f) (contains (v q) f)) + edgeIncidence q fs

nonzero : Nat → Nat
nonzero zero = 0
nonzero (suc _) = 1

distinctEdgeCount : List VertexPair → List Face → Nat
distinctEdgeCount [] fs = 0
distinctEdgeCount (q ∷ qs) fs =
  nonzero (edgeIncidence q fs) + distinctEdgeCount qs fs

pairedEdges : List VertexPair → List Face → Bool
pairedEdges [] fs = true
pairedEdges (q ∷ qs) fs =
  and (or (edgeIncidence q fs == 0) (edgeIncidence q fs == 2))
      (pairedEdges qs fs)

icosahedronEdges : Nat
icosahedronEdges = distinctEdgeCount (vertexPairs vertices) icosahedron

literalEdgeCount : icosahedronEdges ≡ 30
literalEdgeCount = refl

literalEdgesPaired : pairedEdges (vertexPairs vertices) icosahedron ≡ true
literalEdgesPaired = refl

literalIcosahedron : ClosedSphereCounts
literalIcosahedron = sphereCounts icosahedronDegrees icosahedronEdges (length icosahedron) refl refl refl

literalIcosahedronMinimum : energy (defects (degrees literalIcosahedron)) ≡ 12
literalIcosahedronMinimum = refl

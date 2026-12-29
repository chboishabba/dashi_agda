module DASHI.Foundations.GoldenIcosahedralAxisActionExact where

-- Classical icosahedral generators over Z[phi], phi²=phi+1.
-- Reuses original I3/I3Prime/I5 character owner, and the six-line
-- golden deformation from the trialectic/NV geometry roadmap.
-- R is stored as its numerator 2R, B as B. These are exact
-- signed lifts of permutations of the six projective golden axes.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_; -_)
import DASHI.Foundations.IcosahedralSO3RestrictionJ0To35Exact as G

P : Set
P = G.PhiInt

addP mulP : P → P → P
addP (G.phi-int a b) (G.phi-int c d) = G.phi-int (a + c) (b + d)
mulP (G.phi-int a b) (G.phi-int c d) =
  G.phi-int (a * c + b * d) (a * d + b * c + b * d)

negP : P → P
negP (G.phi-int a b) = G.phi-int (- a) (- b)

conjugate : P → P
conjugate (G.phi-int a b) = G.phi-int (a + b) (- b)

scale : ℤ → P → P
scale k (G.phi-int a b) = G.phi-int (k * a) (k * b)

record V3 : Set where
  constructor vec
  field
    x y z : P
open V3

record M3 : Set where
  constructor matrix
  field
    row0 row1 row2 : V3
open M3

dot : V3 → V3 → P
dot (vec a b c) (vec d e f) = addP (addP (mulP a d) (mulP b e)) (mulP c f)

apply : M3 → V3 → V3
apply (matrix a b c) v = vec (dot a v) (dot b v) (dot c v)

transpose : M3 → M3
transpose (matrix (vec a b c) (vec d e f) (vec g h i)) =
  matrix (vec a d g) (vec b e h) (vec c f i)

product : M3 → M3 → M3
product m n with transpose n
... | matrix a b c =
  transpose (matrix (apply m a) (apply m b) (apply m c))

scaleV : ℤ → V3 → V3
scaleV k (vec a b c) = vec (scale k a) (scale k b) (scale k c)

scaleM : ℤ → M3 → M3
scaleM k (matrix a b c) = matrix (scaleV k a) (scaleV k b) (scaleV k c)

identity : M3
identity = matrix (vec (G.phi-int (+ 1) (+ 0)) (G.phi-int (+ 0) (+ 0)) (G.phi-int (+ 0) (+ 0))) (vec (G.phi-int (+ 0) (+ 0)) (G.phi-int (+ 1) (+ 0)) (G.phi-int (+ 0) (+ 0))) (vec (G.phi-int (+ 0) (+ 0)) (G.phi-int (+ 0) (+ 0)) (G.phi-int (+ 1) (+ 0)))

R2 B : M3
R2 = matrix (vec (G.phi-int (+ 1) (+ 0)) (G.phi-int (-[1+ 0 ]) (+ 1)) (G.phi-int (+ 0) (+ 1))) (vec (G.phi-int (-[1+ 0 ]) (+ 1)) (G.phi-int (+ 0) (+ 1)) (G.phi-int (-[1+ 0 ]) (+ 0))) (vec (G.phi-int (+ 0) (-[1+ 0 ])) (G.phi-int (+ 1) (+ 0)) (G.phi-int (-[1+ 0 ]) (+ 1)))
B = matrix (vec (G.phi-int (+ 0) (+ 0)) (G.phi-int (+ 0) (+ 0)) (G.phi-int (+ 1) (+ 0))) (vec (G.phi-int (+ 1) (+ 0)) (G.phi-int (+ 0) (+ 0)) (G.phi-int (+ 0) (+ 0))) (vec (G.phi-int (+ 0) (+ 0)) (G.phi-int (+ 1) (+ 0)) (G.phi-int (+ 0) (+ 0)))

Rorthogonal : product (transpose R2) R2 ≡ scaleM (+ 4) identity
Rorthogonal = refl

Borthogonal : product (transpose B) B ≡ identity
Borthogonal = refl

RorderFive : product R2 (product R2 (product R2 (product R2 R2))) ≡ scaleM (+ 32) identity
RorderFive = refl

BorderThree : product B (product B B) ≡ identity
BorderThree = refl

A2 : M3
A2 = product R2 B

AorderTwo : product A2 A2 ≡ scaleM (+ 4) identity
AorderTwo = refl

-- A=RB, B^-1 generates the spherical (2,3,5) presentation.
-- The fifth generator's numerator trace is twice the actual
-- I3 character; conjugating gives the distinct I3Prime character.
trace : M3 → P
trace (matrix (vec a _ _) (vec _ b _) (vec _ _ c)) = addP (addP a b) c

fifthCharacter : trace R2 ≡ scale (+ 2) (G.irrepCharacter G.I3 G.fifthTurnClass)
fifthCharacter = refl

conjugateFifthCharacter : conjugate (trace R2) ≡ scale (+ 2) (G.irrepCharacter G.I3Prime G.fifthTurnClass)
conjugateFifthCharacter = refl

halfCharacter : trace A2 ≡ scale (+ 2) (G.irrepCharacter G.I3 G.halfTurnClass)
halfCharacter = refl

thirdCharacter : trace B ≡ G.irrepCharacter G.I3 G.thirdTurnClass
thirdCharacter = refl

data Line : Set where
  l0 l1 l2 l3 l4 l5 : Line

axis : Line → V3
axis l0 = (vec (G.phi-int (+ 1) (+ 0)) (G.phi-int (+ 0) (+ 1)) (G.phi-int (+ 0) (+ 0)))
axis l1 = (vec (G.phi-int (-[1+ 0 ]) (+ 0)) (G.phi-int (+ 0) (+ 1)) (G.phi-int (+ 0) (+ 0)))
axis l2 = (vec (G.phi-int (+ 0) (+ 0)) (G.phi-int (+ 1) (+ 0)) (G.phi-int (+ 0) (+ 1)))
axis l3 = (vec (G.phi-int (+ 0) (+ 0)) (G.phi-int (-[1+ 0 ]) (+ 0)) (G.phi-int (+ 0) (+ 1)))
axis l4 = (vec (G.phi-int (+ 0) (+ 1)) (G.phi-int (+ 0) (+ 0)) (G.phi-int (+ 1) (+ 0)))
axis l5 = (vec (G.phi-int (+ 0) (+ 1)) (G.phi-int (+ 0) (+ 0)) (G.phi-int (-[1+ 0 ]) (+ 0)))

rotateR rotateB : Line → Line
rotateR l0 = l0
rotateR l1 = l2
rotateR l2 = l4
rotateR l3 = l1
rotateR l4 = l5
rotateR l5 = l3
rotateB l0 = l2
rotateB l1 = l3
rotateB l2 = l4
rotateB l3 = l5
rotateB l4 = l0
rotateB l5 = l1

liftR liftB : Line → ℤ
liftR l0 = (+ 2)
liftR l1 = (+ 2)
liftR l2 = (+ 2)
liftR l3 = (-[1+ 1 ])
liftR l4 = (+ 2)
liftR l5 = (-[1+ 1 ])
liftB l0 = (+ 1)
liftB l1 = (+ 1)
liftB l2 = (+ 1)
liftB l3 = (+ 1)
liftB l4 = (+ 1)
liftB l5 = (+ 1)

RintertwinesAxes : (l : Line) → apply R2 (axis l) ≡ scaleV (liftR l) (axis (rotateR l))
RintertwinesAxes l0 = refl
RintertwinesAxes l1 = refl
RintertwinesAxes l2 = refl
RintertwinesAxes l3 = refl
RintertwinesAxes l4 = refl
RintertwinesAxes l5 = refl

BintertwinesAxes : (l : Line) → apply B (axis l) ≡ scaleV (liftB l) (axis (rotateB l))
BintertwinesAxes l0 = refl
BintertwinesAxes l1 = refl
BintertwinesAxes l2 = refl
BintertwinesAxes l3 = refl
BintertwinesAxes l4 = refl
BintertwinesAxes l5 = refl

normSquared : P
normSquared = dot (axis l0) (axis l0)

normConstant : (l : Line) → dot (axis l) (axis l) ≡ normSquared
normConstant l0 = refl
normConstant l1 = refl
normConstant l2 = refl
normConstant l3 = refl
normConstant l4 = refl
normConstant l5 = refl

-- Unnormalised traceless quadratic tensor K=3 vv^t - ||v||² I.
-- Under R2, K transports by factor 4. This is the actual conjugation
-- representation, not merely equality of its dimension with I5.
outer : V3 → V3 → M3
outer (vec a b c) (vec d e f) =
  matrix (vec (mulP a d) (mulP a e) (mulP a f))
         (vec (mulP b d) (mulP b e) (mulP b f))
         (vec (mulP c d) (mulP c e) (mulP c f))

subV : V3 → V3 → V3
subV (vec a b c) (vec d e f) = vec (addP a (negP d)) (addP b (negP e)) (addP c (negP f))

subM : M3 → M3 → M3
subM (matrix a b c) (matrix d e f) = matrix (subV a d) (subV b e) (subV c f)

scalarMatrix : P → M3
scalarMatrix p = matrix (vec p G.phiZero G.phiZero) (vec G.phiZero p G.phiZero) (vec G.phiZero G.phiZero p)

tensor : Line → M3
tensor l = subM (scaleM (+ 3) (outer (axis l) (axis l))) (scalarMatrix normSquared)

RintertwinesTensor : (l : Line) →
  product R2 (product (tensor l) (transpose R2)) ≡ scaleM (+ 4) (tensor (rotateR l))
RintertwinesTensor l0 = refl
RintertwinesTensor l1 = refl
RintertwinesTensor l2 = refl
RintertwinesTensor l3 = refl
RintertwinesTensor l4 = refl
RintertwinesTensor l5 = refl

BintertwinesTensor : (l : Line) →
  product B (product (tensor l) (transpose B)) ≡ tensor (rotateB l)
BintertwinesTensor l0 = refl
BintertwinesTensor l1 = refl
BintertwinesTensor l2 = refl
BintertwinesTensor l3 = refl
BintertwinesTensor l4 = refl
BintertwinesTensor l5 = refl

gram : Line → Line → P
gram a b = trace (product (tensor a) (tensor b))

-- Gram of K after dividing by 9||v||^4 gives the earlier normalized
-- 4/5 I - 2/15 11^t. Exact all 36 ordered entries in Z[phi].
gramDiagonal : P
gramDiagonal = scale (+ 6) (mulP normSquared normSquared)

gramOff : P
gramOff = gram l0 l1

expected : Line → Line → P
expected l0 l0 = gramDiagonal
expected l0 l1 = gramOff
expected l0 l2 = gramOff
expected l0 l3 = gramOff
expected l0 l4 = gramOff
expected l0 l5 = gramOff
expected l1 l0 = gramOff
expected l1 l1 = gramDiagonal
expected l1 l2 = gramOff
expected l1 l3 = gramOff
expected l1 l4 = gramOff
expected l1 l5 = gramOff
expected l2 l0 = gramOff
expected l2 l1 = gramOff
expected l2 l2 = gramDiagonal
expected l2 l3 = gramOff
expected l2 l4 = gramOff
expected l2 l5 = gramOff
expected l3 l0 = gramOff
expected l3 l1 = gramOff
expected l3 l2 = gramOff
expected l3 l3 = gramDiagonal
expected l3 l4 = gramOff
expected l3 l5 = gramOff
expected l4 l0 = gramOff
expected l4 l1 = gramOff
expected l4 l2 = gramOff
expected l4 l3 = gramOff
expected l4 l4 = gramDiagonal
expected l4 l5 = gramOff
expected l5 l0 = gramOff
expected l5 l1 = gramOff
expected l5 l2 = gramOff
expected l5 l3 = gramOff
expected l5 l4 = gramOff
expected l5 l5 = gramDiagonal
gramCertificate : (a b : Line) → gram a b ≡ expected a b
gramCertificate l0 l0 = refl
gramCertificate l0 l1 = refl
gramCertificate l0 l2 = refl
gramCertificate l0 l3 = refl
gramCertificate l0 l4 = refl
gramCertificate l0 l5 = refl
gramCertificate l1 l0 = refl
gramCertificate l1 l1 = refl
gramCertificate l1 l2 = refl
gramCertificate l1 l3 = refl
gramCertificate l1 l4 = refl
gramCertificate l1 l5 = refl
gramCertificate l2 l0 = refl
gramCertificate l2 l1 = refl
gramCertificate l2 l2 = refl
gramCertificate l2 l3 = refl
gramCertificate l2 l4 = refl
gramCertificate l2 l5 = refl
gramCertificate l3 l0 = refl
gramCertificate l3 l1 = refl
gramCertificate l3 l2 = refl
gramCertificate l3 l3 = refl
gramCertificate l3 l4 = refl
gramCertificate l3 l5 = refl
gramCertificate l4 l0 = refl
gramCertificate l4 l1 = refl
gramCertificate l4 l2 = refl
gramCertificate l4 l3 = refl
gramCertificate l4 l4 = refl
gramCertificate l4 l5 = refl
gramCertificate l5 l0 = refl
gramCertificate l5 l1 = refl
gramCertificate l5 l2 = refl
gramCertificate l5 l3 = refl
gramCertificate l5 l4 = refl
gramCertificate l5 l5 = refl

offRatio : scale (+ 5) gramOff ≡ negP gramDiagonal
offRatio = refl

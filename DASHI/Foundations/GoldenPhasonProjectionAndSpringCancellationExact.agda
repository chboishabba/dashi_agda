module DASHI.Foundations.GoldenPhasonProjectionAndSpringCancellationExact where

-- Coefficient-level projector on the literal nine entries of the
-- original internal x physical phason matrix. No analytic inverse,
-- approximate eigenvector, or new frame is required.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer using (+_; -[1+_])
import DASHI.Foundations.IcosahedralSO3RestrictionJ0To35Exact as G
import DASHI.Foundations.GoldenIcosahedralAxisActionExact as A
import DASHI.Foundations.GoldenIcosahedralCutProjectActionExact as C
import DASHI.Foundations.GoldenPhononPhasonBondGeometryExact as B
open A using (P; M3; vec; matrix; Line; l0; l1; l2; l3; l4; l5)

data Entry : Set where
  xx xy xz yx yy yz zx zy zz : Entry

entry : M3 → Entry → P
entry (matrix (vec v _ _) (vec _ _ _) (vec _ _ _)) xx = v
entry (matrix (vec _ v _) (vec _ _ _) (vec _ _ _)) xy = v
entry (matrix (vec _ _ v) (vec _ _ _) (vec _ _ _)) xz = v
entry (matrix (vec _ _ _) (vec v _ _) (vec _ _ _)) yx = v
entry (matrix (vec _ _ _) (vec _ v _) (vec _ _ _)) yy = v
entry (matrix (vec _ _ _) (vec _ _ v) (vec _ _ _)) yz = v
entry (matrix (vec _ _ _) (vec _ _ _) (vec v _ _)) zx = v
entry (matrix (vec _ _ _) (vec _ _ _) (vec _ v _)) zy = v
entry (matrix (vec _ _ _) (vec _ _ _) (vec _ _ v)) zz = v

delta : Entry → Entry → P
delta xx xx = B.one
delta xy xy = B.one
delta xz xz = B.one
delta yx yx = B.one
delta yy yy = B.one
delta yz yz = B.one
delta zx zx = B.one
delta zy zy = B.one
delta zz zz = B.one
delta _ _ = B.z

basis : Entry → M3
basis i = matrix (vec (delta i xx) (delta i xy) (delta i xz))
  (vec (delta i yx) (delta i yy) (delta i yz))
  (vec (delta i zx) (delta i zy) (delta i zz))

scaleField : P → M3 → M3
scaleField p (matrix (vec a b c) (vec d e f) (vec g h i)) =
  matrix (vec (A.mulP p a) (A.mulP p b) (A.mulP p c))
    (vec (A.mulP p d) (A.mulP p e) (A.mulP p f))
    (vec (A.mulP p g) (A.mulP p h) (A.mulP p i))

-- Six times the orthogonal projection, denominator cleared.
project6 : M3 → M3
project6 w = C.sumSix (λ l → scaleField (B.phasonMark w l) (B.mixed l))

residual6 : M3 → M3
residual6 w = A.subM (A.scaleM (+ 6) w) (project6 w)

Operator : Set
Operator = Entry → Entry → P

projection : Operator
projection i j = entry (project6 (basis j)) i

residual : Operator
residual i j = entry (residual6 (basis j)) i

sum9 : (Entry → P) → P
sum9 f = A.addP (f xx) (A.addP (f xy) (A.addP (f xz) (A.addP (f yx) (A.addP (f yy) (A.addP (f yz) (A.addP (f zx) (A.addP (f zy) (f zz))))))))

product : Operator → Operator → Operator
product a b i j = sum9 (λ k → A.mulP (a i k) (b k j))

trace : Operator → P
trace a = sum9 (λ i → a i i)

-- All 81 literal coefficient entries; these are matrix identities,
-- hence the corresponding real-linear maps have the same identities
-- after faithful embedding. No assertion of a native analytic kernel run.
projectionIdempotent6 : (i j : Entry) →
  product projection projection i j ≡ A.scale (+ 6) (projection i j)
projectionIdempotent6 xx xx = refl
projectionIdempotent6 xx xy = refl
projectionIdempotent6 xx xz = refl
projectionIdempotent6 xx yx = refl
projectionIdempotent6 xx yy = refl
projectionIdempotent6 xx yz = refl
projectionIdempotent6 xx zx = refl
projectionIdempotent6 xx zy = refl
projectionIdempotent6 xx zz = refl
projectionIdempotent6 xy xx = refl
projectionIdempotent6 xy xy = refl
projectionIdempotent6 xy xz = refl
projectionIdempotent6 xy yx = refl
projectionIdempotent6 xy yy = refl
projectionIdempotent6 xy yz = refl
projectionIdempotent6 xy zx = refl
projectionIdempotent6 xy zy = refl
projectionIdempotent6 xy zz = refl
projectionIdempotent6 xz xx = refl
projectionIdempotent6 xz xy = refl
projectionIdempotent6 xz xz = refl
projectionIdempotent6 xz yx = refl
projectionIdempotent6 xz yy = refl
projectionIdempotent6 xz yz = refl
projectionIdempotent6 xz zx = refl
projectionIdempotent6 xz zy = refl
projectionIdempotent6 xz zz = refl
projectionIdempotent6 yx xx = refl
projectionIdempotent6 yx xy = refl
projectionIdempotent6 yx xz = refl
projectionIdempotent6 yx yx = refl
projectionIdempotent6 yx yy = refl
projectionIdempotent6 yx yz = refl
projectionIdempotent6 yx zx = refl
projectionIdempotent6 yx zy = refl
projectionIdempotent6 yx zz = refl
projectionIdempotent6 yy xx = refl
projectionIdempotent6 yy xy = refl
projectionIdempotent6 yy xz = refl
projectionIdempotent6 yy yx = refl
projectionIdempotent6 yy yy = refl
projectionIdempotent6 yy yz = refl
projectionIdempotent6 yy zx = refl
projectionIdempotent6 yy zy = refl
projectionIdempotent6 yy zz = refl
projectionIdempotent6 yz xx = refl
projectionIdempotent6 yz xy = refl
projectionIdempotent6 yz xz = refl
projectionIdempotent6 yz yx = refl
projectionIdempotent6 yz yy = refl
projectionIdempotent6 yz yz = refl
projectionIdempotent6 yz zx = refl
projectionIdempotent6 yz zy = refl
projectionIdempotent6 yz zz = refl
projectionIdempotent6 zx xx = refl
projectionIdempotent6 zx xy = refl
projectionIdempotent6 zx xz = refl
projectionIdempotent6 zx yx = refl
projectionIdempotent6 zx yy = refl
projectionIdempotent6 zx yz = refl
projectionIdempotent6 zx zx = refl
projectionIdempotent6 zx zy = refl
projectionIdempotent6 zx zz = refl
projectionIdempotent6 zy xx = refl
projectionIdempotent6 zy xy = refl
projectionIdempotent6 zy xz = refl
projectionIdempotent6 zy yx = refl
projectionIdempotent6 zy yy = refl
projectionIdempotent6 zy yz = refl
projectionIdempotent6 zy zx = refl
projectionIdempotent6 zy zy = refl
projectionIdempotent6 zy zz = refl
projectionIdempotent6 zz xx = refl
projectionIdempotent6 zz xy = refl
projectionIdempotent6 zz xz = refl
projectionIdempotent6 zz yx = refl
projectionIdempotent6 zz yy = refl
projectionIdempotent6 zz yz = refl
projectionIdempotent6 zz zx = refl
projectionIdempotent6 zz zy = refl
projectionIdempotent6 zz zz = refl

residualIdempotent6 : (i j : Entry) →
  product residual residual i j ≡ A.scale (+ 6) (residual i j)
residualIdempotent6 xx xx = refl
residualIdempotent6 xx xy = refl
residualIdempotent6 xx xz = refl
residualIdempotent6 xx yx = refl
residualIdempotent6 xx yy = refl
residualIdempotent6 xx yz = refl
residualIdempotent6 xx zx = refl
residualIdempotent6 xx zy = refl
residualIdempotent6 xx zz = refl
residualIdempotent6 xy xx = refl
residualIdempotent6 xy xy = refl
residualIdempotent6 xy xz = refl
residualIdempotent6 xy yx = refl
residualIdempotent6 xy yy = refl
residualIdempotent6 xy yz = refl
residualIdempotent6 xy zx = refl
residualIdempotent6 xy zy = refl
residualIdempotent6 xy zz = refl
residualIdempotent6 xz xx = refl
residualIdempotent6 xz xy = refl
residualIdempotent6 xz xz = refl
residualIdempotent6 xz yx = refl
residualIdempotent6 xz yy = refl
residualIdempotent6 xz yz = refl
residualIdempotent6 xz zx = refl
residualIdempotent6 xz zy = refl
residualIdempotent6 xz zz = refl
residualIdempotent6 yx xx = refl
residualIdempotent6 yx xy = refl
residualIdempotent6 yx xz = refl
residualIdempotent6 yx yx = refl
residualIdempotent6 yx yy = refl
residualIdempotent6 yx yz = refl
residualIdempotent6 yx zx = refl
residualIdempotent6 yx zy = refl
residualIdempotent6 yx zz = refl
residualIdempotent6 yy xx = refl
residualIdempotent6 yy xy = refl
residualIdempotent6 yy xz = refl
residualIdempotent6 yy yx = refl
residualIdempotent6 yy yy = refl
residualIdempotent6 yy yz = refl
residualIdempotent6 yy zx = refl
residualIdempotent6 yy zy = refl
residualIdempotent6 yy zz = refl
residualIdempotent6 yz xx = refl
residualIdempotent6 yz xy = refl
residualIdempotent6 yz xz = refl
residualIdempotent6 yz yx = refl
residualIdempotent6 yz yy = refl
residualIdempotent6 yz yz = refl
residualIdempotent6 yz zx = refl
residualIdempotent6 yz zy = refl
residualIdempotent6 yz zz = refl
residualIdempotent6 zx xx = refl
residualIdempotent6 zx xy = refl
residualIdempotent6 zx xz = refl
residualIdempotent6 zx yx = refl
residualIdempotent6 zx yy = refl
residualIdempotent6 zx yz = refl
residualIdempotent6 zx zx = refl
residualIdempotent6 zx zy = refl
residualIdempotent6 zx zz = refl
residualIdempotent6 zy xx = refl
residualIdempotent6 zy xy = refl
residualIdempotent6 zy xz = refl
residualIdempotent6 zy yx = refl
residualIdempotent6 zy yy = refl
residualIdempotent6 zy yz = refl
residualIdempotent6 zy zx = refl
residualIdempotent6 zy zy = refl
residualIdempotent6 zy zz = refl
residualIdempotent6 zz xx = refl
residualIdempotent6 zz xy = refl
residualIdempotent6 zz xz = refl
residualIdempotent6 zz yx = refl
residualIdempotent6 zz yy = refl
residualIdempotent6 zz yz = refl
residualIdempotent6 zz zx = refl
residualIdempotent6 zz zy = refl
residualIdempotent6 zz zz = refl

orthogonal : (i j : Entry) →
  product projection residual i j ≡ B.z
orthogonal xx xx = refl
orthogonal xx xy = refl
orthogonal xx xz = refl
orthogonal xx yx = refl
orthogonal xx yy = refl
orthogonal xx yz = refl
orthogonal xx zx = refl
orthogonal xx zy = refl
orthogonal xx zz = refl
orthogonal xy xx = refl
orthogonal xy xy = refl
orthogonal xy xz = refl
orthogonal xy yx = refl
orthogonal xy yy = refl
orthogonal xy yz = refl
orthogonal xy zx = refl
orthogonal xy zy = refl
orthogonal xy zz = refl
orthogonal xz xx = refl
orthogonal xz xy = refl
orthogonal xz xz = refl
orthogonal xz yx = refl
orthogonal xz yy = refl
orthogonal xz yz = refl
orthogonal xz zx = refl
orthogonal xz zy = refl
orthogonal xz zz = refl
orthogonal yx xx = refl
orthogonal yx xy = refl
orthogonal yx xz = refl
orthogonal yx yx = refl
orthogonal yx yy = refl
orthogonal yx yz = refl
orthogonal yx zx = refl
orthogonal yx zy = refl
orthogonal yx zz = refl
orthogonal yy xx = refl
orthogonal yy xy = refl
orthogonal yy xz = refl
orthogonal yy yx = refl
orthogonal yy yy = refl
orthogonal yy yz = refl
orthogonal yy zx = refl
orthogonal yy zy = refl
orthogonal yy zz = refl
orthogonal yz xx = refl
orthogonal yz xy = refl
orthogonal yz xz = refl
orthogonal yz yx = refl
orthogonal yz yy = refl
orthogonal yz yz = refl
orthogonal yz zx = refl
orthogonal yz zy = refl
orthogonal yz zz = refl
orthogonal zx xx = refl
orthogonal zx xy = refl
orthogonal zx xz = refl
orthogonal zx yx = refl
orthogonal zx yy = refl
orthogonal zx yz = refl
orthogonal zx zx = refl
orthogonal zx zy = refl
orthogonal zx zz = refl
orthogonal zy xx = refl
orthogonal zy xy = refl
orthogonal zy xz = refl
orthogonal zy yx = refl
orthogonal zy yy = refl
orthogonal zy yz = refl
orthogonal zy zx = refl
orthogonal zy zy = refl
orthogonal zy zz = refl
orthogonal zz xx = refl
orthogonal zz xy = refl
orthogonal zz xz = refl
orthogonal zz yx = refl
orthogonal zz yy = refl
orthogonal zz yz = refl
orthogonal zz zx = refl
orthogonal zz zy = refl
orthogonal zz zz = refl

symmetric : (i j : Entry) → projection i j ≡ projection j i
symmetric xx xx = refl
symmetric xx xy = refl
symmetric xx xz = refl
symmetric xx yx = refl
symmetric xx yy = refl
symmetric xx yz = refl
symmetric xx zx = refl
symmetric xx zy = refl
symmetric xx zz = refl
symmetric xy xx = refl
symmetric xy xy = refl
symmetric xy xz = refl
symmetric xy yx = refl
symmetric xy yy = refl
symmetric xy yz = refl
symmetric xy zx = refl
symmetric xy zy = refl
symmetric xy zz = refl
symmetric xz xx = refl
symmetric xz xy = refl
symmetric xz xz = refl
symmetric xz yx = refl
symmetric xz yy = refl
symmetric xz yz = refl
symmetric xz zx = refl
symmetric xz zy = refl
symmetric xz zz = refl
symmetric yx xx = refl
symmetric yx xy = refl
symmetric yx xz = refl
symmetric yx yx = refl
symmetric yx yy = refl
symmetric yx yz = refl
symmetric yx zx = refl
symmetric yx zy = refl
symmetric yx zz = refl
symmetric yy xx = refl
symmetric yy xy = refl
symmetric yy xz = refl
symmetric yy yx = refl
symmetric yy yy = refl
symmetric yy yz = refl
symmetric yy zx = refl
symmetric yy zy = refl
symmetric yy zz = refl
symmetric yz xx = refl
symmetric yz xy = refl
symmetric yz xz = refl
symmetric yz yx = refl
symmetric yz yy = refl
symmetric yz yz = refl
symmetric yz zx = refl
symmetric yz zy = refl
symmetric yz zz = refl
symmetric zx xx = refl
symmetric zx xy = refl
symmetric zx xz = refl
symmetric zx yx = refl
symmetric zx yy = refl
symmetric zx yz = refl
symmetric zx zx = refl
symmetric zx zy = refl
symmetric zx zz = refl
symmetric zy xx = refl
symmetric zy xy = refl
symmetric zy xz = refl
symmetric zy yx = refl
symmetric zy yy = refl
symmetric zy yz = refl
symmetric zy zx = refl
symmetric zy zy = refl
symmetric zy zz = refl
symmetric zz xx = refl
symmetric zz xy = refl
symmetric zz xz = refl
symmetric zz yx = refl
symmetric zz yy = refl
symmetric zz yz = refl
symmetric zz zx = refl
symmetric zz zy = refl
symmetric zz zz = refl

partition6 : (i j : Entry) →
  A.addP (projection i j) (residual i j) ≡ A.scale (+ 6) (delta i j)
partition6 xx xx = refl
partition6 xx xy = refl
partition6 xx xz = refl
partition6 xx yx = refl
partition6 xx yy = refl
partition6 xx yz = refl
partition6 xx zx = refl
partition6 xx zy = refl
partition6 xx zz = refl
partition6 xy xx = refl
partition6 xy xy = refl
partition6 xy xz = refl
partition6 xy yx = refl
partition6 xy yy = refl
partition6 xy yz = refl
partition6 xy zx = refl
partition6 xy zy = refl
partition6 xy zz = refl
partition6 xz xx = refl
partition6 xz xy = refl
partition6 xz xz = refl
partition6 xz yx = refl
partition6 xz yy = refl
partition6 xz yz = refl
partition6 xz zx = refl
partition6 xz zy = refl
partition6 xz zz = refl
partition6 yx xx = refl
partition6 yx xy = refl
partition6 yx xz = refl
partition6 yx yx = refl
partition6 yx yy = refl
partition6 yx yz = refl
partition6 yx zx = refl
partition6 yx zy = refl
partition6 yx zz = refl
partition6 yy xx = refl
partition6 yy xy = refl
partition6 yy xz = refl
partition6 yy yx = refl
partition6 yy yy = refl
partition6 yy yz = refl
partition6 yy zx = refl
partition6 yy zy = refl
partition6 yy zz = refl
partition6 yz xx = refl
partition6 yz xy = refl
partition6 yz xz = refl
partition6 yz yx = refl
partition6 yz yy = refl
partition6 yz yz = refl
partition6 yz zx = refl
partition6 yz zy = refl
partition6 yz zz = refl
partition6 zx xx = refl
partition6 zx xy = refl
partition6 zx xz = refl
partition6 zx yx = refl
partition6 zx yy = refl
partition6 zx yz = refl
partition6 zx zx = refl
partition6 zx zy = refl
partition6 zx zz = refl
partition6 zy xx = refl
partition6 zy xy = refl
partition6 zy xz = refl
partition6 zy yx = refl
partition6 zy yy = refl
partition6 zy yz = refl
partition6 zy zx = refl
partition6 zy zy = refl
partition6 zy zz = refl
partition6 zz xx = refl
partition6 zz xy = refl
partition6 zz xz = refl
partition6 zz yx = refl
partition6 zz yy = refl
partition6 zz yz = refl
partition6 zz zx = refl
partition6 zz zy = refl
partition6 zz zz = refl

projectTrace : trace projection ≡ G.phi-int (+ 30) (+ 0)
projectTrace = refl

residualTrace : trace residual ≡ G.phi-int (+ 24) (+ 0)
residualTrace = refl

-- The observable sector is exactly recovered on each mixed dyad.
recoverMixed : (l : Line) → project6 (B.mixed l) ≡ A.scaleM (+ 6) (B.mixed l)
recoverMixed l0 = refl
recoverMixed l1 = refl
recoverMixed l2 = refl
recoverMixed l3 = refl
recoverMixed l4 = refl
recoverMixed l5 = refl

recoverBlind : (b : B.Blind) → residual6 (B.blind b) ≡ A.scaleM (+ 6) (B.blind b)
recoverBlind B.diagonal = refl
recoverBlind B.xy = refl
recoverBlind B.yz = refl
recoverBlind B.zx = refl

-- Explicit reverse witness: for EACH original phonon traceless frame
-- generator, construct the cancelling phason as a linear combination
-- of the original mixed dyads. Six times the strain is stored so no
-- division by 6 in the integer coefficient carrier is necessary.
physicalBond : M3 → Line → P
physicalBond e l = A.dot (A.axis l) (A.apply e (A.axis l))

cancelPhason6 : M3 → M3
cancelPhason6 e = C.sumSix (λ l → scaleField (A.negP (physicalBond e l)) (B.mixed l))

cancelFrameBond : (i j : Line) →
  B.bondExtension (A.scaleM (+ 6) (A.tensor i)) (cancelPhason6 (A.tensor i)) j ≡ B.z
cancelFrameBond l0 l0 = refl
cancelFrameBond l0 l1 = refl
cancelFrameBond l0 l2 = refl
cancelFrameBond l0 l3 = refl
cancelFrameBond l0 l4 = refl
cancelFrameBond l0 l5 = refl
cancelFrameBond l1 l0 = refl
cancelFrameBond l1 l1 = refl
cancelFrameBond l1 l2 = refl
cancelFrameBond l1 l3 = refl
cancelFrameBond l1 l4 = refl
cancelFrameBond l1 l5 = refl
cancelFrameBond l2 l0 = refl
cancelFrameBond l2 l1 = refl
cancelFrameBond l2 l2 = refl
cancelFrameBond l2 l3 = refl
cancelFrameBond l2 l4 = refl
cancelFrameBond l2 l5 = refl
cancelFrameBond l3 l0 = refl
cancelFrameBond l3 l1 = refl
cancelFrameBond l3 l2 = refl
cancelFrameBond l3 l3 = refl
cancelFrameBond l3 l4 = refl
cancelFrameBond l3 l5 = refl
cancelFrameBond l4 l0 = refl
cancelFrameBond l4 l1 = refl
cancelFrameBond l4 l2 = refl
cancelFrameBond l4 l3 = refl
cancelFrameBond l4 l4 = refl
cancelFrameBond l4 l5 = refl
cancelFrameBond l5 l0 = refl
cancelFrameBond l5 l1 = refl
cancelFrameBond l5 l2 = refl
cancelFrameBond l5 l3 = refl
cancelFrameBond l5 l4 = refl
cancelFrameBond l5 l5 = refl

cancelFrameEnergy : (i : Line) →
  B.bondEnergy (A.scaleM (+ 6) (A.tensor i)) (cancelPhason6 (A.tensor i)) ≡ B.z
cancelFrameEnergy l0 = refl
cancelFrameEnergy l1 = refl
cancelFrameEnergy l2 = refl
cancelFrameEnergy l3 = refl
cancelFrameEnergy l4 = refl
cancelFrameEnergy l5 = refl

-- In contrast the common volumetric mode cannot be removed by these
-- mixed dyads: scalar strain has equal nonzero bond marks, whereas
-- the mixed Gram has zero centroid.
volumeMark : (l : Line) → physicalBond A.identity l ≡ A.normSquared
volumeMark l0 = refl
volumeMark l1 = refl
volumeMark l2 = refl
volumeMark l3 = refl
volumeMark l4 = refl
volumeMark l5 = refl

volumeCancellerZero : cancelPhason6 A.identity ≡ B.zeroM
volumeCancellerZero = refl

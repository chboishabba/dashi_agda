module DASHI.Mathematics.Algebra.RationalAlbertCubicUnitRecoveryExact where

-- Native same-carrier algebraic recovery from the cubic norm and unit.
-- Reuses the literal Hermitian Jordan product and rational octonions.
-- Companion Lean #52 source: RationalAlbertNormUnitRigidityProof and
-- RationalAlbertNormStabilizerJordanSameObject. No cross-kernel authority.
-- Classical Albert cubic norm structure; this is not global Q-form
-- classification or an SL3/finite grade permutation identification.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ½; _+_; _-_; _*_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import DASHI.Physics.YangMills.BalabanP33RationalQuaternionWilsonSecondVariationExact as Q
import DASHI.Mathematics.Algebra.CayleyDicksonRationalOctonionExact as O
import DASHI.Mathematics.Algebra.RationalAlbertHermitianCubicExact as A
import DASHI.Mathematics.Algebra.RationalAlbertJordanProductExact as J
import DASHI.Mathematics.Algebra.RationalAlbertJordanLawsExact as Laws
import DASHI.Mathematics.Algebra.RationalAlbertLinearExceptionalGroupsExact as L

V : Set
V = A.RationalAlbert

plus minus : V → V → V
plus = A._+A_
minus x y = plus x (A.scaleA (- 1ℚ) y)

N T : V → ℚ
N = A.cubicNorm
T = A.traceA

unit : V
unit = A.unitAlbert

two : ℚ
two = 1ℚ + 1ℚ

square : V → V
square = J.squareA

squareTrace : V → ℚ
squareTrace x = T (square x)

sigma : V → ℚ
sigma x = ½ * (T x * T x - squareTrace x)

pair : V → V → ℚ
pair x y = T (J.jordanProduct x y)

-- Recover T and sigma from exactly three shifts of the original cubic.
traceRead : V → ℚ
traceRead x = ½ * (N (plus x unit) + N (minus x unit) - two * N x)

sigmaRead : V → ℚ
sigmaRead x = ½ * (N (plus x unit) - N (minus x unit)) - 1ℚ

traceReadExact : (x : V) → traceRead x ≡ T x
traceReadExact
  (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) = solve atoms
  where
    atoms : List ℚ
    atoms = ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ []

sigmaReadExact : (x : V) → sigmaRead x ≡ sigma x
sigmaReadExact
  (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) = solve atoms
  where
    atoms : List ℚ
    atoms = ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ []

squareTraceRead : (x : V) → squareTrace x ≡ T x * T x - two * sigma x
squareTraceRead x = solve (T x ∷ squareTrace x ∷ [])

pairRead : V → V → ℚ
pairRead x y = ½ * (squareTrace (plus x y) - squareTrace x - squareTrace y)

pairReadExact : (x y : V) → pairRead x y ≡ pair x y
pairReadExact
  (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7)))
  (A.albert bd0 bd1 bd2
    (O.oct (Q.quat bx0 bx1 bx2 bx3) (Q.quat bx4 bx5 bx6 bx7))
    (O.oct (Q.quat by0 by1 by2 by3) (Q.quat by4 by5 by6 by7))
    (O.oct (Q.quat bz0 bz1 bz2 bz3) (Q.quat bz4 bz5 bz6 bz7))) = solve atoms
  where
    atoms : List ℚ
    atoms = ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ bd0 ∷ bd1 ∷ bd2 ∷ bx0 ∷ bx1 ∷ bx2 ∷ bx3 ∷ bx4 ∷ bx5 ∷ bx6 ∷ bx7 ∷ by0 ∷ by1 ∷ by2 ∷ by3 ∷ by4 ∷ by5 ∷ by6 ∷ by7 ∷ bz0 ∷ bz1 ∷ bz2 ∷ bz3 ∷ bz4 ∷ bz5 ∷ bz6 ∷ bz7 ∷ []

adjoint : V → V
adjoint x = plus (minus (square x) (A.scaleA (T x) x)) (A.scaleA (sigma x) unit)

gradient : V → V → ℚ
gradient x y = ½ * (N (plus x y) - N (minus x y)) - N y

-- Odd polarization cancels the cubic-in-y term and returns the
-- exact directional derivative of the native cubic at x.
gradientExact : (x y : V) → gradient x y ≡ pair (adjoint x) y
gradientExact
  (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7)))
  (A.albert bd0 bd1 bd2
    (O.oct (Q.quat bx0 bx1 bx2 bx3) (Q.quat bx4 bx5 bx6 bx7))
    (O.oct (Q.quat by0 by1 by2 by3) (Q.quat by4 by5 by6 by7))
    (O.oct (Q.quat bz0 bz1 bz2 bz3) (Q.quat bz4 bz5 bz6 bz7))) = solve atoms
  where
    atoms : List ℚ
    atoms = ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ bd0 ∷ bd1 ∷ bd2 ∷ bx0 ∷ bx1 ∷ bx2 ∷ bx3 ∷ bx4 ∷ bx5 ∷ bx6 ∷ bx7 ∷ by0 ∷ by1 ∷ by2 ∷ by3 ∷ by4 ∷ by5 ∷ by6 ∷ by7 ∷ bz0 ∷ bz1 ∷ bz2 ∷ bz3 ∷ bz4 ∷ bz5 ∷ bz6 ∷ bz7 ∷ []

squareRead : V → V
squareRead x = minus (plus (adjoint x) (A.scaleA (T x) x)) (A.scaleA (sigma x) unit)

squareReadExact : (x : V) → squareRead x ≡ square x
squareReadExact
  (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) = Laws.albertExt (solve atoms) (solve atoms) (solve atoms)
    (O.octonionExt
      (Q.quaternionExt (solve atoms) (solve atoms) (solve atoms) (solve atoms))
      (Q.quaternionExt (solve atoms) (solve atoms) (solve atoms) (solve atoms)))
    (O.octonionExt
      (Q.quaternionExt (solve atoms) (solve atoms) (solve atoms) (solve atoms))
      (Q.quaternionExt (solve atoms) (solve atoms) (solve atoms) (solve atoms)))
    (O.octonionExt
      (Q.quaternionExt (solve atoms) (solve atoms) (solve atoms) (solve atoms))
      (Q.quaternionExt (solve atoms) (solve atoms) (solve atoms) (solve atoms)))
  where
    atoms : List ℚ
    atoms = ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ []

productRead : V → V → V
productRead x y = A.scaleA ½ (minus (minus (square (plus x y)) (square x)) (square y))

productReadExact : (x y : V) → productRead x y ≡ J.jordanProduct x y
productReadExact
  (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7)))
  (A.albert bd0 bd1 bd2
    (O.oct (Q.quat bx0 bx1 bx2 bx3) (Q.quat bx4 bx5 bx6 bx7))
    (O.oct (Q.quat by0 by1 by2 by3) (Q.quat by4 by5 by6 by7))
    (O.oct (Q.quat bz0 bz1 bz2 bz3) (Q.quat bz4 bz5 bz6 bz7))) = Laws.albertExt (solve atoms) (solve atoms) (solve atoms)
    (O.octonionExt
      (Q.quaternionExt (solve atoms) (solve atoms) (solve atoms) (solve atoms))
      (Q.quaternionExt (solve atoms) (solve atoms) (solve atoms) (solve atoms)))
    (O.octonionExt
      (Q.quaternionExt (solve atoms) (solve atoms) (solve atoms) (solve atoms))
      (Q.quaternionExt (solve atoms) (solve atoms) (solve atoms) (solve atoms)))
    (O.octonionExt
      (Q.quaternionExt (solve atoms) (solve atoms) (solve atoms) (solve atoms))
      (Q.quaternionExt (solve atoms) (solve atoms) (solve atoms) (solve atoms)))
  where
    atoms : List ℚ
    atoms = ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ bd0 ∷ bd1 ∷ bd2 ∷ bx0 ∷ bx1 ∷ bx2 ∷ bx3 ∷ bx4 ∷ bx5 ∷ bx6 ∷ bx7 ∷ by0 ∷ by1 ∷ by2 ∷ by3 ∷ by4 ∷ by5 ∷ by6 ∷ by7 ∷ bz0 ∷ bz1 ∷ bz2 ∷ bz3 ∷ bz4 ∷ bz5 ∷ bz6 ∷ bz7 ∷ []

-- Nondegeneracy by the literal 27 Hermitian coordinate probes.
-- The off-diagonal probes carry 1/2 to account for trace multiplicity.
data Coordinate : Set where
  d0 d1 d2 x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 z0 z1 z2 z3 z4 z5 z6 z7 : Coordinate

coordinate : V → Coordinate → ℚ
coordinate (A.albert v _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) d0 = v
coordinate (A.albert _ v _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) d1 = v
coordinate (A.albert _ _ v
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) d2 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat v _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) x0 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ v _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) x1 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ v _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) x2 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ v) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) x3 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat v _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) x4 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ v _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) x5 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ v _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) x6 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ v))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) x7 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat v _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) y0 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ v _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) y1 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ v _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) y2 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ v) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) y3 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat v _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) y4 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ v _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) y5 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ v _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) y6 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ v))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))) y7 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat v _ _ _) (Q.quat _ _ _ _))) z0 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ v _ _) (Q.quat _ _ _ _))) z1 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ v _) (Q.quat _ _ _ _))) z2 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ v) (Q.quat _ _ _ _))) z3 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat v _ _ _))) z4 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ v _ _))) z5 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ v _))) z6 = v
coordinate (A.albert _ _ _
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ _))
    (O.oct (Q.quat _ _ _ _) (Q.quat _ _ _ v))) z7 = v

probe : Coordinate → V
probe d0 = (A.albert 1ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe d1 = (A.albert 0ℚ 1ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe d2 = (A.albert 0ℚ 0ℚ 1ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe x0 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat ½ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe x1 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ ½ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe x2 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ ½ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe x3 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ ½) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe x4 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat ½ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe x5 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ ½ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe x6 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ ½ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe x7 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ ½))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe y0 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat ½ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe y1 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ ½ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe y2 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ ½ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe y3 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ ½) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe y4 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat ½ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe y5 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ ½ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe y6 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ ½ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe y7 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ ½))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe z0 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat ½ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe z1 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ ½ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe z2 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ ½ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe z3 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ ½) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ)))
probe z4 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat ½ 0ℚ 0ℚ 0ℚ)))
probe z5 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ ½ 0ℚ 0ℚ)))
probe z6 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ ½ 0ℚ)))
probe z7 = (A.albert 0ℚ 0ℚ 0ℚ
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ))
    (O.oct (Q.quat 0ℚ 0ℚ 0ℚ 0ℚ) (Q.quat 0ℚ 0ℚ 0ℚ ½)))

coordinateProbe : (x : V) (i : Coordinate) → pair x (probe i) ≡ coordinate x i
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) d0 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) d1 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) d2 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) x0 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) x1 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) x2 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) x3 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) x4 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) x5 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) x6 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) x7 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) y0 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) y1 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) y2 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) y3 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) y4 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) y5 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) y6 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) y7 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) z0 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) z1 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) z2 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) z3 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) z4 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) z5 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) z6 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])
coordinateProbe (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) z7 = solve (ad0 ∷ ad1 ∷ ad2 ∷ ax0 ∷ ax1 ∷ ax2 ∷ ax3 ∷ ax4 ∷ ax5 ∷ ax6 ∷ ax7 ∷ ay0 ∷ ay1 ∷ ay2 ∷ ay3 ∷ ay4 ∷ ay5 ∷ ay6 ∷ ay7 ∷ az0 ∷ az1 ∷ az2 ∷ az3 ∷ az4 ∷ az5 ∷ az6 ∷ az7 ∷ [])

coordinateExt : (x y : V) → (∀ i → coordinate x i ≡ coordinate y i) → x ≡ y
coordinateExt (A.albert ad0 ad1 ad2
    (O.oct (Q.quat ax0 ax1 ax2 ax3) (Q.quat ax4 ax5 ax6 ax7))
    (O.oct (Q.quat ay0 ay1 ay2 ay3) (Q.quat ay4 ay5 ay6 ay7))
    (O.oct (Q.quat az0 az1 az2 az3) (Q.quat az4 az5 az6 az7))) (A.albert bd0 bd1 bd2
    (O.oct (Q.quat bx0 bx1 bx2 bx3) (Q.quat bx4 bx5 bx6 bx7))
    (O.oct (Q.quat by0 by1 by2 by3) (Q.quat by4 by5 by6 by7))
    (O.oct (Q.quat bz0 bz1 bz2 bz3) (Q.quat bz4 bz5 bz6 bz7))) eq =
  Laws.albertExt (eq d0) (eq d1) (eq d2)
    (O.octonionExt
      (Q.quaternionExt (eq x0) (eq x1) (eq x2) (eq x3))
      (Q.quaternionExt (eq x4) (eq x5) (eq x6) (eq x7)))
    (O.octonionExt
      (Q.quaternionExt (eq y0) (eq y1) (eq y2) (eq y3))
      (Q.quaternionExt (eq y4) (eq y5) (eq y6) (eq y7)))
    (O.octonionExt
      (Q.quaternionExt (eq z0) (eq z1) (eq z2) (eq z3))
      (Q.quaternionExt (eq z4) (eq z5) (eq z6) (eq z7)))

pairReflect : (x y : V) → (∀ z → pair x z ≡ pair y z) → x ≡ y
pairReflect x y eq = coordinateExt x y (λ i →
  trans (sym (coordinateProbe x i)) (trans (eq (probe i)) (coordinateProbe y i)))

-- Now apply the recovery to an ACTUAL typed linear cubic symmetry
-- fixing the original unit. No group classification is assumed.
module _ (s : L.UnitStabilizingCubicSymmetry) where
  cubic = L.symmetry s
  linear = L.linear cubic
  f = L.forward linear
  g = L.backward linear

  fPlus : (x y : V) → f (plus x y) ≡ plus (f x) (f y)
  fPlus = L.preservesAdd linear

  fScale : (q : ℚ) (x : V) → f (A.scaleA q x) ≡ A.scaleA q (f x)
  fScale = L.preservesScale linear

  fMinus : (x y : V) → f (minus x y) ≡ minus (f x) (f y)
  fMinus x y = trans (fPlus x (A.scaleA (- 1ℚ) y))
    (cong (plus (f x)) (fScale (- 1ℚ) y))

  fUnit : f unit ≡ unit
  fUnit = L.unitFixed s

  nPreserve : (x : V) → N (f x) ≡ N x
  nPreserve = L.preservesCubic cubic

  nPlus : (x y : V) → N (plus (f x) (f y)) ≡ N (plus x y)
  nPlus x y = trans (cong N (sym (fPlus x y))) (nPreserve (plus x y))

  nMinus : (x y : V) → N (minus (f x) (f y)) ≡ N (minus x y)
  nMinus x y = trans (cong N (sym (fMinus x y))) (nPreserve (minus x y))

  nPlusUnit : (x : V) → N (plus (f x) unit) ≡ N (plus x unit)
  nPlusUnit x = trans (cong (λ z → N (plus (f x) z)) (sym fUnit)) (nPlus x unit)

  nMinusUnit : (x : V) → N (minus (f x) unit) ≡ N (minus x unit)
  nMinusUnit x = trans (cong (λ z → N (minus (f x) z)) (sym fUnit)) (nMinus x unit)

  traceReadPreserve : (x : V) → traceRead (f x) ≡ traceRead x
  traceReadPreserve x rewrite nPlusUnit x | nMinusUnit x | nPreserve x = refl

  tracePreserve : (x : V) → T (f x) ≡ T x
  tracePreserve x = trans (sym (traceReadExact (f x)))
    (trans (traceReadPreserve x) (traceReadExact x))

  sigmaReadPreserve : (x : V) → sigmaRead (f x) ≡ sigmaRead x
  sigmaReadPreserve x rewrite nPlusUnit x | nMinusUnit x = refl

  sigmaPreserve : (x : V) → sigma (f x) ≡ sigma x
  sigmaPreserve x = trans (sym (sigmaReadExact (f x)))
    (trans (sigmaReadPreserve x) (sigmaReadExact x))

  squareTracePreserve : (x : V) → squareTrace (f x) ≡ squareTrace x
  squareTracePreserve x = trans (squareTraceRead (f x))
    (trans (cong₂ _-_ (cong₂ _*_ (tracePreserve x) (tracePreserve x))
      (cong (two *_) (sigmaPreserve x))) (sym (squareTraceRead x)))

  pairReadPreserve : (x y : V) → pairRead (f x) (f y) ≡ pairRead x y
  pairReadPreserve x y rewrite sym (fPlus x y) | squareTracePreserve (plus x y)
    | squareTracePreserve x | squareTracePreserve y = refl

  pairPreserve : (x y : V) → pair (f x) (f y) ≡ pair x y
  pairPreserve x y = trans (sym (pairReadExact (f x) (f y)))
    (trans (pairReadPreserve x y) (pairReadExact x y))

  gradientPreserve : (x y : V) → gradient (f x) (f y) ≡ gradient x y
  gradientPreserve x y rewrite nPlus x y | nMinus x y | nPreserve y = refl

  adjointPreserve : (x : V) → f (adjoint x) ≡ adjoint (f x)
  adjointPreserve x = pairReflect (f (adjoint x)) (adjoint (f x)) compare
    where
      compare : (z : V) → pair (f (adjoint x)) z ≡ pair (adjoint (f x)) z
      compare z =
        trans (cong (pair (f (adjoint x))) (sym (L.forwardBackward linear z)))
          (trans (pairPreserve (adjoint x) (g z))
            (trans (sym (gradientExact x (g z)))
              (trans (sym (gradientPreserve x (g z)))
                (trans (gradientExact (f x) (f (g z)))
                  (cong (pair (adjoint (f x))) (L.forwardBackward linear z))))))

  squareReadPreserve : (x : V) → f (squareRead x) ≡ squareRead (f x)
  squareReadPreserve x =
    trans (fMinus (plus (adjoint x) (A.scaleA (T x) x)) (A.scaleA (sigma x) unit))
      (cong₂ minus
        (trans (fPlus (adjoint x) (A.scaleA (T x) x))
          (cong₂ plus (adjointPreserve x)
            (trans (fScale (T x) x) (cong (λ t → A.scaleA t (f x)) (sym (tracePreserve x))))))
        (trans (fScale (sigma x) unit)
          (cong₂ A.scaleA (sym (sigmaPreserve x)) fUnit)))

  squarePreserve : (x : V) → f (square x) ≡ square (f x)
  squarePreserve x = trans (cong f (sym (squareReadExact x)))
    (trans (squareReadPreserve x) (squareReadExact (f x)))

  productReadPreserve : (x y : V) → f (productRead x y) ≡ productRead (f x) (f y)
  productReadPreserve x y =
    trans (fScale ½ (minus (minus (square (plus x y)) (square x)) (square y)))
      (cong (A.scaleA ½)
        (trans (fMinus (minus (square (plus x y)) (square x)) (square y))
          (cong₂ minus
            (trans (fMinus (square (plus x y)) (square x))
              (cong₂ minus
                (trans (squarePreserve (plus x y)) (cong square (fPlus x y)))
                (squarePreserve x)))
            (squarePreserve y))))

  jordanPreserve : (x y : V) → f (J.jordanProduct x y) ≡ J.jordanProduct (f x) (f y)
  jordanPreserve x y = trans (cong f (sym (productReadExact x y)))
    (trans (productReadPreserve x y) (productReadExact (f x) (f y)))

  actualJordan : L.JordanLinearAutomorphism
  actualJordan = record
    { cubicLinear = cubic
    ; preservesJordan = jordanPreserve
    }

  sameLinear : L.linear (L.cubicLinear actualJordan) ≡ linear
  sameLinear = refl

-- Reverse direction on the very same typed cubic-linear Jordan object:
-- bijectivity and Jordan unit laws force unit preservation.
jordanFixesUnit : (a : L.JordanLinearAutomorphism) →
  L.forward (L.linear (L.cubicLinear a)) unit ≡ unit
jordanFixesUnit a =
  trans (sym (Laws.jordanRightUnit (f unit)))
    (trans (cong (J.jordanProduct (f unit)) (sym (L.forwardBackward l unit)))
      (trans (sym (L.preservesJordan a unit (L.backward l unit)))
        (trans (cong f (Laws.jordanLeftUnit (L.backward l unit)))
          (L.forwardBackward l unit))))
  where
    l = L.linear (L.cubicLinear a)
    f = L.forward l

actualUnitStabilizer : L.JordanLinearAutomorphism → L.UnitStabilizingCubicSymmetry
actualUnitStabilizer a = record
  { symmetry = L.cubicLinear a
  ; unitFixed = jordanFixesUnit a
  }

sameCubicBack : (a : L.JordanLinearAutomorphism) →
  L.symmetry (actualUnitStabilizer a) ≡ L.cubicLinear a
sameCubicBack a = refl

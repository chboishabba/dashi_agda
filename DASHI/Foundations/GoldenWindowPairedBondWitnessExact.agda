module DASHI.Foundations.GoldenWindowPairedBondWitnessExact where

-- Actual fixed zero-shift acceptance window, not an independent
-- window centered separately on each candidate bond. Witnesses lie
-- in {-1,0,1}^6 and strictly satisfy all 15 original facet tests.
-- A pair is an available geometric displacement, not a proof of a
-- nonzero microscopic interaction weight.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Data.Integer using (+_; -[1+_])
import DASHI.Foundations.IcosahedralSO3RestrictionJ0To35Exact as G
import DASHI.Foundations.GoldenIcosahedralAxisActionExact as A
import DASHI.Foundations.GoldenIcosahedralCutProjectActionExact as C
import DASHI.Foundations.GoldenCutProjectWindowPhasonExact as W
open A using (Line; l0; l1; l2; l3; l4; l5; P; V3)

data Sign : Set where
  sum difference : Sign

record Bond : Set where
  constructor bond
  field
    start end : W.Lattice6
open Bond public

-- Literal witness producer on all ordered line pairs. Reversed
-- difference pairs use reversed endpoints; zero difference is the
-- harmless origin-origin entry.
witness : Sign → Line → Line → Bond
witness sum l0 l0 = bond (W.lattice (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 1) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0))
witness sum l0 l1 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 1) (+ 1) (+ 0) (+ 0) (+ 0) (+ 0))
witness sum l0 l2 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 1) (+ 0) (+ 1) (+ 0) (+ 0) (+ 0))
witness sum l0 l3 = bond (W.lattice (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 1) (+ 0) (+ 0))
witness sum l0 l4 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 1) (+ 0) (+ 0) (+ 0) (+ 1) (+ 0))
witness sum l0 l5 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 1) (+ 0) (+ 0) (+ 0) (+ 0) (+ 1))
witness sum l1 l0 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 1) (+ 1) (+ 0) (+ 0) (+ 0) (+ 0))
witness sum l1 l1 = bond (W.lattice (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 1) (+ 0) (+ 0) (+ 0) (+ 0))
witness sum l1 l2 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 1) (+ 1) (+ 0) (+ 0) (+ 0))
witness sum l1 l3 = bond (W.lattice (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 1) (+ 0) (+ 0))
witness sum l1 l4 = bond (W.lattice (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 1) (+ 0))
witness sum l1 l5 = bond (W.lattice (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 1))
witness sum l2 l0 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 1) (+ 0) (+ 1) (+ 0) (+ 0) (+ 0))
witness sum l2 l1 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 1) (+ 1) (+ 0) (+ 0) (+ 0))
witness sum l2 l2 = bond (W.lattice (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 1) (+ 0) (+ 0) (+ 0))
witness sum l2 l3 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 1) (+ 1) (+ 0) (+ 0))
witness sum l2 l4 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 1) (+ 0) (+ 1) (+ 0))
witness sum l2 l5 = bond (W.lattice (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 1))
witness sum l3 l0 = bond (W.lattice (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 1) (+ 0) (+ 0))
witness sum l3 l1 = bond (W.lattice (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 1) (+ 0) (+ 0))
witness sum l3 l2 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 1) (+ 1) (+ 0) (+ 0))
witness sum l3 l3 = bond (W.lattice (+ 0) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 1) (+ 0) (+ 0))
witness sum l3 l4 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 1) (+ 1) (+ 0))
witness sum l3 l5 = bond (W.lattice (+ 0) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 1))
witness sum l4 l0 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 1) (+ 0) (+ 0) (+ 0) (+ 1) (+ 0))
witness sum l4 l1 = bond (W.lattice (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 1) (+ 0))
witness sum l4 l2 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 1) (+ 0) (+ 1) (+ 0))
witness sum l4 l3 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 1) (+ 1) (+ 0))
witness sum l4 l4 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 1) (+ 0))
witness sum l4 l5 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 1) (+ 1))
witness sum l5 l0 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 1) (+ 0) (+ 0) (+ 0) (+ 0) (+ 1))
witness sum l5 l1 = bond (W.lattice (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 1))
witness sum l5 l2 = bond (W.lattice (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 1))
witness sum l5 l3 = bond (W.lattice (+ 0) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 1))
witness sum l5 l4 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 1) (+ 1))
witness sum l5 l5 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (-[1+ 0 ])) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 1))
witness difference l0 l0 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0))
witness difference l0 l1 = bond (W.lattice (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0))
witness difference l0 l2 = bond (W.lattice (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0))
witness difference l0 l3 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 1) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0))
witness difference l0 l4 = bond (W.lattice (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0))
witness difference l0 l5 = bond (W.lattice (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (-[1+ 0 ]))
witness difference l1 l0 = bond (W.lattice (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0))
witness difference l1 l1 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0))
witness difference l1 l2 = bond (W.lattice (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0))
witness difference l1 l3 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 1) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0))
witness difference l1 l4 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 1) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0))
witness difference l1 l5 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 1) (+ 0) (+ 0) (+ 0) (-[1+ 0 ]))
witness difference l2 l0 = bond (W.lattice (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0)) (W.lattice (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0))
witness difference l2 l1 = bond (W.lattice (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0))
witness difference l2 l2 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0))
witness difference l2 l3 = bond (W.lattice (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0))
witness difference l2 l4 = bond (W.lattice (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0))
witness difference l2 l5 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 1) (+ 0) (+ 0) (-[1+ 0 ]))
witness difference l3 l0 = bond (W.lattice (+ 1) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0))
witness difference l3 l1 = bond (W.lattice (+ 0) (+ 1) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0))
witness difference l3 l2 = bond (W.lattice (+ 0) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0))
witness difference l3 l3 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0))
witness difference l3 l4 = bond (W.lattice (+ 0) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0))
witness difference l3 l5 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 1) (+ 0) (-[1+ 0 ]))
witness difference l4 l0 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0)) (W.lattice (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0))
witness difference l4 l1 = bond (W.lattice (+ 0) (+ 1) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0))
witness difference l4 l2 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0)) (W.lattice (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0) (+ 0))
witness difference l4 l3 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0) (+ 0))
witness difference l4 l4 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0))
witness difference l4 l5 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (-[1+ 0 ]))
witness difference l5 l0 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (-[1+ 0 ])) (W.lattice (-[1+ 0 ]) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0))
witness difference l5 l1 = bond (W.lattice (+ 0) (+ 1) (+ 0) (+ 0) (+ 0) (-[1+ 0 ])) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0))
witness difference l5 l2 = bond (W.lattice (+ 0) (+ 0) (+ 1) (+ 0) (+ 0) (-[1+ 0 ])) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0))
witness difference l5 l3 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 1) (+ 0) (-[1+ 0 ])) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0))
witness difference l5 l4 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (-[1+ 0 ])) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (-[1+ 0 ]) (+ 0))
witness difference l5 l5 = bond (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)) (W.lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0))

zeroP : P → Bool
zeroP (G.phi-int (+ 0) (+ 0)) = true
zeroP _ = false

strictPositive : P → Bool
strictPositive p = W.and (W.nonnegative p) (W.not (zeroP p))

margin : V3 → Line → Line → P
margin doubled i j =
  A.addP (W.support n) (A.negP (W.absP (A.dot n doubled)))
  where n = W.cross (C.internal i) (C.internal j)

strictFacets : V3 → Bool
strictFacets p =
  W.and (strictPositive (margin p l0 l1)) (W.and (strictPositive (margin p l0 l2)) (W.and (strictPositive (margin p l0 l3)) (W.and (strictPositive (margin p l0 l4)) (W.and (strictPositive (margin p l0 l5)) (W.and (strictPositive (margin p l1 l2)) (W.and (strictPositive (margin p l1 l3)) (W.and (strictPositive (margin p l1 l4)) (W.and (strictPositive (margin p l1 l5)) (W.and (strictPositive (margin p l2 l3)) (W.and (strictPositive (margin p l2 l4)) (W.and (strictPositive (margin p l2 l5)) (W.and (strictPositive (margin p l3 l4)) (W.and (strictPositive (margin p l3 l5)) (strictPositive (margin p l4 l5)))))))))))))))

strictlyAccepted : W.Lattice6 → Bool
strictlyAccepted n = strictFacets (A.scaleV (+ 2) (W.internal n))

startAccepted : (s : Sign) (i j : Line) →
  W.accepted W.zeroV (start (witness s i j)) ≡ true
startAccepted sum l0 l0 = refl
startAccepted sum l0 l1 = refl
startAccepted sum l0 l2 = refl
startAccepted sum l0 l3 = refl
startAccepted sum l0 l4 = refl
startAccepted sum l0 l5 = refl
startAccepted sum l1 l0 = refl
startAccepted sum l1 l1 = refl
startAccepted sum l1 l2 = refl
startAccepted sum l1 l3 = refl
startAccepted sum l1 l4 = refl
startAccepted sum l1 l5 = refl
startAccepted sum l2 l0 = refl
startAccepted sum l2 l1 = refl
startAccepted sum l2 l2 = refl
startAccepted sum l2 l3 = refl
startAccepted sum l2 l4 = refl
startAccepted sum l2 l5 = refl
startAccepted sum l3 l0 = refl
startAccepted sum l3 l1 = refl
startAccepted sum l3 l2 = refl
startAccepted sum l3 l3 = refl
startAccepted sum l3 l4 = refl
startAccepted sum l3 l5 = refl
startAccepted sum l4 l0 = refl
startAccepted sum l4 l1 = refl
startAccepted sum l4 l2 = refl
startAccepted sum l4 l3 = refl
startAccepted sum l4 l4 = refl
startAccepted sum l4 l5 = refl
startAccepted sum l5 l0 = refl
startAccepted sum l5 l1 = refl
startAccepted sum l5 l2 = refl
startAccepted sum l5 l3 = refl
startAccepted sum l5 l4 = refl
startAccepted sum l5 l5 = refl
startAccepted difference l0 l0 = refl
startAccepted difference l0 l1 = refl
startAccepted difference l0 l2 = refl
startAccepted difference l0 l3 = refl
startAccepted difference l0 l4 = refl
startAccepted difference l0 l5 = refl
startAccepted difference l1 l0 = refl
startAccepted difference l1 l1 = refl
startAccepted difference l1 l2 = refl
startAccepted difference l1 l3 = refl
startAccepted difference l1 l4 = refl
startAccepted difference l1 l5 = refl
startAccepted difference l2 l0 = refl
startAccepted difference l2 l1 = refl
startAccepted difference l2 l2 = refl
startAccepted difference l2 l3 = refl
startAccepted difference l2 l4 = refl
startAccepted difference l2 l5 = refl
startAccepted difference l3 l0 = refl
startAccepted difference l3 l1 = refl
startAccepted difference l3 l2 = refl
startAccepted difference l3 l3 = refl
startAccepted difference l3 l4 = refl
startAccepted difference l3 l5 = refl
startAccepted difference l4 l0 = refl
startAccepted difference l4 l1 = refl
startAccepted difference l4 l2 = refl
startAccepted difference l4 l3 = refl
startAccepted difference l4 l4 = refl
startAccepted difference l4 l5 = refl
startAccepted difference l5 l0 = refl
startAccepted difference l5 l1 = refl
startAccepted difference l5 l2 = refl
startAccepted difference l5 l3 = refl
startAccepted difference l5 l4 = refl
startAccepted difference l5 l5 = refl

endAccepted : (s : Sign) (i j : Line) →
  W.accepted W.zeroV (end (witness s i j)) ≡ true
endAccepted sum l0 l0 = refl
endAccepted sum l0 l1 = refl
endAccepted sum l0 l2 = refl
endAccepted sum l0 l3 = refl
endAccepted sum l0 l4 = refl
endAccepted sum l0 l5 = refl
endAccepted sum l1 l0 = refl
endAccepted sum l1 l1 = refl
endAccepted sum l1 l2 = refl
endAccepted sum l1 l3 = refl
endAccepted sum l1 l4 = refl
endAccepted sum l1 l5 = refl
endAccepted sum l2 l0 = refl
endAccepted sum l2 l1 = refl
endAccepted sum l2 l2 = refl
endAccepted sum l2 l3 = refl
endAccepted sum l2 l4 = refl
endAccepted sum l2 l5 = refl
endAccepted sum l3 l0 = refl
endAccepted sum l3 l1 = refl
endAccepted sum l3 l2 = refl
endAccepted sum l3 l3 = refl
endAccepted sum l3 l4 = refl
endAccepted sum l3 l5 = refl
endAccepted sum l4 l0 = refl
endAccepted sum l4 l1 = refl
endAccepted sum l4 l2 = refl
endAccepted sum l4 l3 = refl
endAccepted sum l4 l4 = refl
endAccepted sum l4 l5 = refl
endAccepted sum l5 l0 = refl
endAccepted sum l5 l1 = refl
endAccepted sum l5 l2 = refl
endAccepted sum l5 l3 = refl
endAccepted sum l5 l4 = refl
endAccepted sum l5 l5 = refl
endAccepted difference l0 l0 = refl
endAccepted difference l0 l1 = refl
endAccepted difference l0 l2 = refl
endAccepted difference l0 l3 = refl
endAccepted difference l0 l4 = refl
endAccepted difference l0 l5 = refl
endAccepted difference l1 l0 = refl
endAccepted difference l1 l1 = refl
endAccepted difference l1 l2 = refl
endAccepted difference l1 l3 = refl
endAccepted difference l1 l4 = refl
endAccepted difference l1 l5 = refl
endAccepted difference l2 l0 = refl
endAccepted difference l2 l1 = refl
endAccepted difference l2 l2 = refl
endAccepted difference l2 l3 = refl
endAccepted difference l2 l4 = refl
endAccepted difference l2 l5 = refl
endAccepted difference l3 l0 = refl
endAccepted difference l3 l1 = refl
endAccepted difference l3 l2 = refl
endAccepted difference l3 l3 = refl
endAccepted difference l3 l4 = refl
endAccepted difference l3 l5 = refl
endAccepted difference l4 l0 = refl
endAccepted difference l4 l1 = refl
endAccepted difference l4 l2 = refl
endAccepted difference l4 l3 = refl
endAccepted difference l4 l4 = refl
endAccepted difference l4 l5 = refl
endAccepted difference l5 l0 = refl
endAccepted difference l5 l1 = refl
endAccepted difference l5 l2 = refl
endAccepted difference l5 l3 = refl
endAccepted difference l5 l4 = refl
endAccepted difference l5 l5 = refl

startStrict : (s : Sign) (i j : Line) →
  strictlyAccepted (start (witness s i j)) ≡ true
startStrict sum l0 l0 = refl
startStrict sum l0 l1 = refl
startStrict sum l0 l2 = refl
startStrict sum l0 l3 = refl
startStrict sum l0 l4 = refl
startStrict sum l0 l5 = refl
startStrict sum l1 l0 = refl
startStrict sum l1 l1 = refl
startStrict sum l1 l2 = refl
startStrict sum l1 l3 = refl
startStrict sum l1 l4 = refl
startStrict sum l1 l5 = refl
startStrict sum l2 l0 = refl
startStrict sum l2 l1 = refl
startStrict sum l2 l2 = refl
startStrict sum l2 l3 = refl
startStrict sum l2 l4 = refl
startStrict sum l2 l5 = refl
startStrict sum l3 l0 = refl
startStrict sum l3 l1 = refl
startStrict sum l3 l2 = refl
startStrict sum l3 l3 = refl
startStrict sum l3 l4 = refl
startStrict sum l3 l5 = refl
startStrict sum l4 l0 = refl
startStrict sum l4 l1 = refl
startStrict sum l4 l2 = refl
startStrict sum l4 l3 = refl
startStrict sum l4 l4 = refl
startStrict sum l4 l5 = refl
startStrict sum l5 l0 = refl
startStrict sum l5 l1 = refl
startStrict sum l5 l2 = refl
startStrict sum l5 l3 = refl
startStrict sum l5 l4 = refl
startStrict sum l5 l5 = refl
startStrict difference l0 l0 = refl
startStrict difference l0 l1 = refl
startStrict difference l0 l2 = refl
startStrict difference l0 l3 = refl
startStrict difference l0 l4 = refl
startStrict difference l0 l5 = refl
startStrict difference l1 l0 = refl
startStrict difference l1 l1 = refl
startStrict difference l1 l2 = refl
startStrict difference l1 l3 = refl
startStrict difference l1 l4 = refl
startStrict difference l1 l5 = refl
startStrict difference l2 l0 = refl
startStrict difference l2 l1 = refl
startStrict difference l2 l2 = refl
startStrict difference l2 l3 = refl
startStrict difference l2 l4 = refl
startStrict difference l2 l5 = refl
startStrict difference l3 l0 = refl
startStrict difference l3 l1 = refl
startStrict difference l3 l2 = refl
startStrict difference l3 l3 = refl
startStrict difference l3 l4 = refl
startStrict difference l3 l5 = refl
startStrict difference l4 l0 = refl
startStrict difference l4 l1 = refl
startStrict difference l4 l2 = refl
startStrict difference l4 l3 = refl
startStrict difference l4 l4 = refl
startStrict difference l4 l5 = refl
startStrict difference l5 l0 = refl
startStrict difference l5 l1 = refl
startStrict difference l5 l2 = refl
startStrict difference l5 l3 = refl
startStrict difference l5 l4 = refl
startStrict difference l5 l5 = refl

endStrict : (s : Sign) (i j : Line) →
  strictlyAccepted (end (witness s i j)) ≡ true
endStrict sum l0 l0 = refl
endStrict sum l0 l1 = refl
endStrict sum l0 l2 = refl
endStrict sum l0 l3 = refl
endStrict sum l0 l4 = refl
endStrict sum l0 l5 = refl
endStrict sum l1 l0 = refl
endStrict sum l1 l1 = refl
endStrict sum l1 l2 = refl
endStrict sum l1 l3 = refl
endStrict sum l1 l4 = refl
endStrict sum l1 l5 = refl
endStrict sum l2 l0 = refl
endStrict sum l2 l1 = refl
endStrict sum l2 l2 = refl
endStrict sum l2 l3 = refl
endStrict sum l2 l4 = refl
endStrict sum l2 l5 = refl
endStrict sum l3 l0 = refl
endStrict sum l3 l1 = refl
endStrict sum l3 l2 = refl
endStrict sum l3 l3 = refl
endStrict sum l3 l4 = refl
endStrict sum l3 l5 = refl
endStrict sum l4 l0 = refl
endStrict sum l4 l1 = refl
endStrict sum l4 l2 = refl
endStrict sum l4 l3 = refl
endStrict sum l4 l4 = refl
endStrict sum l4 l5 = refl
endStrict sum l5 l0 = refl
endStrict sum l5 l1 = refl
endStrict sum l5 l2 = refl
endStrict sum l5 l3 = refl
endStrict sum l5 l4 = refl
endStrict sum l5 l5 = refl
endStrict difference l0 l0 = refl
endStrict difference l0 l1 = refl
endStrict difference l0 l2 = refl
endStrict difference l0 l3 = refl
endStrict difference l0 l4 = refl
endStrict difference l0 l5 = refl
endStrict difference l1 l0 = refl
endStrict difference l1 l1 = refl
endStrict difference l1 l2 = refl
endStrict difference l1 l3 = refl
endStrict difference l1 l4 = refl
endStrict difference l1 l5 = refl
endStrict difference l2 l0 = refl
endStrict difference l2 l1 = refl
endStrict difference l2 l2 = refl
endStrict difference l2 l3 = refl
endStrict difference l2 l4 = refl
endStrict difference l2 l5 = refl
endStrict difference l3 l0 = refl
endStrict difference l3 l1 = refl
endStrict difference l3 l2 = refl
endStrict difference l3 l3 = refl
endStrict difference l3 l4 = refl
endStrict difference l3 l5 = refl
endStrict difference l4 l0 = refl
endStrict difference l4 l1 = refl
endStrict difference l4 l2 = refl
endStrict difference l4 l3 = refl
endStrict difference l4 l4 = refl
endStrict difference l4 l5 = refl
endStrict difference l5 l0 = refl
endStrict difference l5 l1 = refl
endStrict difference l5 l2 = refl
endStrict difference l5 l3 = refl
endStrict difference l5 l4 = refl
endStrict difference l5 l5 = refl

combine : Sign → V3 → V3 → V3
combine sum = C.addV
combine difference = A.subV

physicalDisplacement : (s : Sign) (i j : Line) →
  A.subV (W.physical (end (witness s i j))) (W.physical (start (witness s i j))) ≡
  combine s (A.axis i) (A.axis j)
physicalDisplacement sum l0 l0 = refl
physicalDisplacement sum l0 l1 = refl
physicalDisplacement sum l0 l2 = refl
physicalDisplacement sum l0 l3 = refl
physicalDisplacement sum l0 l4 = refl
physicalDisplacement sum l0 l5 = refl
physicalDisplacement sum l1 l0 = refl
physicalDisplacement sum l1 l1 = refl
physicalDisplacement sum l1 l2 = refl
physicalDisplacement sum l1 l3 = refl
physicalDisplacement sum l1 l4 = refl
physicalDisplacement sum l1 l5 = refl
physicalDisplacement sum l2 l0 = refl
physicalDisplacement sum l2 l1 = refl
physicalDisplacement sum l2 l2 = refl
physicalDisplacement sum l2 l3 = refl
physicalDisplacement sum l2 l4 = refl
physicalDisplacement sum l2 l5 = refl
physicalDisplacement sum l3 l0 = refl
physicalDisplacement sum l3 l1 = refl
physicalDisplacement sum l3 l2 = refl
physicalDisplacement sum l3 l3 = refl
physicalDisplacement sum l3 l4 = refl
physicalDisplacement sum l3 l5 = refl
physicalDisplacement sum l4 l0 = refl
physicalDisplacement sum l4 l1 = refl
physicalDisplacement sum l4 l2 = refl
physicalDisplacement sum l4 l3 = refl
physicalDisplacement sum l4 l4 = refl
physicalDisplacement sum l4 l5 = refl
physicalDisplacement sum l5 l0 = refl
physicalDisplacement sum l5 l1 = refl
physicalDisplacement sum l5 l2 = refl
physicalDisplacement sum l5 l3 = refl
physicalDisplacement sum l5 l4 = refl
physicalDisplacement sum l5 l5 = refl
physicalDisplacement difference l0 l0 = refl
physicalDisplacement difference l0 l1 = refl
physicalDisplacement difference l0 l2 = refl
physicalDisplacement difference l0 l3 = refl
physicalDisplacement difference l0 l4 = refl
physicalDisplacement difference l0 l5 = refl
physicalDisplacement difference l1 l0 = refl
physicalDisplacement difference l1 l1 = refl
physicalDisplacement difference l1 l2 = refl
physicalDisplacement difference l1 l3 = refl
physicalDisplacement difference l1 l4 = refl
physicalDisplacement difference l1 l5 = refl
physicalDisplacement difference l2 l0 = refl
physicalDisplacement difference l2 l1 = refl
physicalDisplacement difference l2 l2 = refl
physicalDisplacement difference l2 l3 = refl
physicalDisplacement difference l2 l4 = refl
physicalDisplacement difference l2 l5 = refl
physicalDisplacement difference l3 l0 = refl
physicalDisplacement difference l3 l1 = refl
physicalDisplacement difference l3 l2 = refl
physicalDisplacement difference l3 l3 = refl
physicalDisplacement difference l3 l4 = refl
physicalDisplacement difference l3 l5 = refl
physicalDisplacement difference l4 l0 = refl
physicalDisplacement difference l4 l1 = refl
physicalDisplacement difference l4 l2 = refl
physicalDisplacement difference l4 l3 = refl
physicalDisplacement difference l4 l4 = refl
physicalDisplacement difference l4 l5 = refl
physicalDisplacement difference l5 l0 = refl
physicalDisplacement difference l5 l1 = refl
physicalDisplacement difference l5 l2 = refl
physicalDisplacement difference l5 l3 = refl
physicalDisplacement difference l5 l4 = refl
physicalDisplacement difference l5 l5 = refl

internalDisplacement : (s : Sign) (i j : Line) →
  A.subV (W.internal (end (witness s i j))) (W.internal (start (witness s i j))) ≡
  combine s (C.internal i) (C.internal j)
internalDisplacement sum l0 l0 = refl
internalDisplacement sum l0 l1 = refl
internalDisplacement sum l0 l2 = refl
internalDisplacement sum l0 l3 = refl
internalDisplacement sum l0 l4 = refl
internalDisplacement sum l0 l5 = refl
internalDisplacement sum l1 l0 = refl
internalDisplacement sum l1 l1 = refl
internalDisplacement sum l1 l2 = refl
internalDisplacement sum l1 l3 = refl
internalDisplacement sum l1 l4 = refl
internalDisplacement sum l1 l5 = refl
internalDisplacement sum l2 l0 = refl
internalDisplacement sum l2 l1 = refl
internalDisplacement sum l2 l2 = refl
internalDisplacement sum l2 l3 = refl
internalDisplacement sum l2 l4 = refl
internalDisplacement sum l2 l5 = refl
internalDisplacement sum l3 l0 = refl
internalDisplacement sum l3 l1 = refl
internalDisplacement sum l3 l2 = refl
internalDisplacement sum l3 l3 = refl
internalDisplacement sum l3 l4 = refl
internalDisplacement sum l3 l5 = refl
internalDisplacement sum l4 l0 = refl
internalDisplacement sum l4 l1 = refl
internalDisplacement sum l4 l2 = refl
internalDisplacement sum l4 l3 = refl
internalDisplacement sum l4 l4 = refl
internalDisplacement sum l4 l5 = refl
internalDisplacement sum l5 l0 = refl
internalDisplacement sum l5 l1 = refl
internalDisplacement sum l5 l2 = refl
internalDisplacement sum l5 l3 = refl
internalDisplacement sum l5 l4 = refl
internalDisplacement sum l5 l5 = refl
internalDisplacement difference l0 l0 = refl
internalDisplacement difference l0 l1 = refl
internalDisplacement difference l0 l2 = refl
internalDisplacement difference l0 l3 = refl
internalDisplacement difference l0 l4 = refl
internalDisplacement difference l0 l5 = refl
internalDisplacement difference l1 l0 = refl
internalDisplacement difference l1 l1 = refl
internalDisplacement difference l1 l2 = refl
internalDisplacement difference l1 l3 = refl
internalDisplacement difference l1 l4 = refl
internalDisplacement difference l1 l5 = refl
internalDisplacement difference l2 l0 = refl
internalDisplacement difference l2 l1 = refl
internalDisplacement difference l2 l2 = refl
internalDisplacement difference l2 l3 = refl
internalDisplacement difference l2 l4 = refl
internalDisplacement difference l2 l5 = refl
internalDisplacement difference l3 l0 = refl
internalDisplacement difference l3 l1 = refl
internalDisplacement difference l3 l2 = refl
internalDisplacement difference l3 l3 = refl
internalDisplacement difference l3 l4 = refl
internalDisplacement difference l3 l5 = refl
internalDisplacement difference l4 l0 = refl
internalDisplacement difference l4 l1 = refl
internalDisplacement difference l4 l2 = refl
internalDisplacement difference l4 l3 = refl
internalDisplacement difference l4 l4 = refl
internalDisplacement difference l4 l5 = refl
internalDisplacement difference l5 l0 = refl
internalDisplacement difference l5 l1 = refl
internalDisplacement difference l5 l2 = refl
internalDisplacement difference l5 l3 = refl
internalDisplacement difference l5 l4 = refl
internalDisplacement difference l5 l5 = refl

module DASHI.Foundations.Paper9SPVNTTConcreteRootCoverExact where

-- Representative non-dyadic orders on all six admitted prime lanes.
-- Computations must reduce in Agda: neither word values nor exact order
-- are postulated. The generic cover extends to arbitrary factor lists.
open import DASHI.Core.Prelude
import DASHI.Foundations.Paper9SPVNTTPrimeLanesExact as Original
import DASHI.Foundations.Paper9SPVNTTExtraPrimeLanesExact as Extra
import DASHI.Foundations.Paper9SPVNTTRootFactorCoverExact as Cover

module P998244353N119Forward where
  module C = Cover.Character 998244351 Original.Lane0.prime
  module F = C.F
  module N = C.N

  root : F.Residue
  root = F.decode 470355006

  factorList : Cover.Factors 119
  factorList = Cover.factor Extra.P7.prime (Cover.factor Extra.P17.prime (Cover.unit))

  full : N.pow root 119 ≡ F.oneR
  full = F.certPow root F.oneR 119 (true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  excluded : C.CofactorWords factorList root
  excluded .(17) (Cover.head) = C.P.excludeWords root 17 (F.decode 779057549) (true ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(7) (Cover.tail (Cover.head)) = C.P.excludeWords root 7 (F.decode 337827833) (true ∷ true ∷ true ∷ []) refl refl (λ ())

  exact : ∀ k → (k ≡ zero → ⊥) → k < 119 → N.pow root k ≡ F.oneR → ⊥
  exact = C.exactOrder 118 factorList root full excluded

module P998244353N119Inverse where
  module C = Cover.Character 998244351 Original.Lane0.prime
  module F = C.F
  module N = C.N

  root : F.Residue
  root = F.decode 708756820

  factorList : Cover.Factors 119
  factorList = Cover.factor Extra.P7.prime (Cover.factor Extra.P17.prime (Cover.unit))

  full : N.pow root 119 ≡ F.oneR
  full = F.certPow root F.oneR 119 (true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  excluded : C.CofactorWords factorList root
  excluded .(17) (Cover.head) = C.P.excludeWords root 17 (F.decode 690489812) (true ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(7) (Cover.tail (Cover.head)) = C.P.excludeWords root 7 (F.decode 634461433) (true ∷ true ∷ true ∷ []) refl refl (λ ())

  exact : ∀ k → (k ≡ zero → ⊥) → k < 119 → N.pow root k ≡ F.oneR → ⊥
  exact = C.exactOrder 118 factorList root full excluded

module P1004535809N479Forward where
  module C = Cover.Character 1004535807 Original.Lane1.prime
  module F = C.F
  module N = C.N

  root : F.Residue
  root = F.decode 454889899

  factorList : Cover.Factors 479
  factorList = Cover.factor Extra.P479.prime (Cover.unit)

  full : N.pow root 479 ≡ F.oneR
  full = F.certPow root F.oneR 479 (true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  excluded : C.CofactorWords factorList root
  excluded .(1) (Cover.head) = C.P.excludeWords root 1 (F.decode 454889899) (true ∷ []) refl refl (λ ())

  exact : ∀ k → (k ≡ zero → ⊥) → k < 479 → N.pow root k ≡ F.oneR → ⊥
  exact = C.exactOrder 478 factorList root full excluded

module P1004535809N479Inverse where
  module C = Cover.Character 1004535807 Original.Lane1.prime
  module F = C.F
  module N = C.N

  root : F.Residue
  root = F.decode 890898541

  factorList : Cover.Factors 479
  factorList = Cover.factor Extra.P479.prime (Cover.unit)

  full : N.pow root 479 ≡ F.oneR
  full = F.certPow root F.oneR 479 (true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  excluded : C.CofactorWords factorList root
  excluded .(1) (Cover.head) = C.P.excludeWords root 1 (F.decode 890898541) (true ∷ []) refl refl (λ ())

  exact : ∀ k → (k ≡ zero → ⊥) → k < 479 → N.pow root k ≡ F.oneR → ⊥
  exact = C.exactOrder 478 factorList root full excluded

module P1811939329N27Forward where
  module C = Cover.Character 1811939327 Extra.P1811939329.prime
  module F = C.F
  module N = C.N

  root : F.Residue
  root = F.decode 1329567050

  factorList : Cover.Factors 27
  factorList = Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.unit)))

  full : N.pow root 27 ≡ F.oneR
  full = F.certPow root F.oneR 27 (true ∷ true ∷ false ∷ true ∷ true ∷ []) refl refl

  excluded : C.CofactorWords factorList root
  excluded .(9) (Cover.head) = C.P.excludeWords root 9 (F.decode 906006528) (true ∷ false ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(9) (Cover.tail (Cover.head)) = C.P.excludeWords root 9 (F.decode 906006528) (true ∷ false ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(9) (Cover.tail (Cover.tail (Cover.head))) = C.P.excludeWords root 9 (F.decode 906006528) (true ∷ false ∷ false ∷ true ∷ []) refl refl (λ ())

  exact : ∀ k → (k ≡ zero → ⊥) → k < 27 → N.pow root k ≡ F.oneR → ⊥
  exact = C.exactOrder 26 factorList root full excluded

module P1811939329N27Inverse where
  module C = Cover.Character 1811939327 Extra.P1811939329.prime
  module F = C.F
  module N = C.N

  root : F.Residue
  root = F.decode 11302730

  factorList : Cover.Factors 27
  factorList = Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.unit)))

  full : N.pow root 27 ≡ F.oneR
  full = F.certPow root F.oneR 27 (true ∷ true ∷ false ∷ true ∷ true ∷ []) refl refl

  excluded : C.CofactorWords factorList root
  excluded .(9) (Cover.head) = C.P.excludeWords root 9 (F.decode 905932800) (true ∷ false ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(9) (Cover.tail (Cover.head)) = C.P.excludeWords root 9 (F.decode 905932800) (true ∷ false ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(9) (Cover.tail (Cover.tail (Cover.head))) = C.P.excludeWords root 9 (F.decode 905932800) (true ∷ false ∷ false ∷ true ∷ []) refl refl (λ ())

  exact : ∀ k → (k ≡ zero → ⊥) → k < 27 → N.pow root k ≡ F.oneR → ⊥
  exact = C.exactOrder 26 factorList root full excluded

module P2013265921N15Forward where
  module C = Cover.Character 2013265919 Extra.P2013265921.prime
  module F = C.F
  module N = C.N

  root : F.Residue
  root = F.decode 1995471372

  factorList : Cover.Factors 15
  factorList = Cover.factor Extra.P3.prime (Cover.factor Extra.P5.prime (Cover.unit))

  full : N.pow root 15 ≡ F.oneR
  full = F.certPow root F.oneR 15 (true ∷ true ∷ true ∷ true ∷ []) refl refl

  excluded : C.CofactorWords factorList root
  excluded .(5) (Cover.head) = C.P.excludeWords root 5 (F.decode 1314723123) (true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(3) (Cover.tail (Cover.head)) = C.P.excludeWords root 3 (F.decode 645581151) (true ∷ true ∷ []) refl refl (λ ())

  exact : ∀ k → (k ≡ zero → ⊥) → k < 15 → N.pow root k ≡ F.oneR → ⊥
  exact = C.exactOrder 14 factorList root full excluded

module P2013265921N15Inverse where
  module C = Cover.Character 2013265919 Extra.P2013265921.prime
  module F = C.F
  module N = C.N

  root : F.Residue
  root = F.decode 621136167

  factorList : Cover.Factors 15
  factorList = Cover.factor Extra.P3.prime (Cover.factor Extra.P5.prime (Cover.unit))

  full : N.pow root 15 ≡ F.oneR
  full = F.certPow root F.oneR 15 (true ∷ true ∷ true ∷ true ∷ []) refl refl

  excluded : C.CofactorWords factorList root
  excluded .(5) (Cover.head) = C.P.excludeWords root 5 (F.decode 698542797) (true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(3) (Cover.tail (Cover.head)) = C.P.excludeWords root 3 (F.decode 815036133) (true ∷ true ∷ []) refl refl (λ ())

  exact : ∀ k → (k ≡ zero → ⊥) → k < 15 → N.pow root k ≡ F.oneR → ⊥
  exact = C.exactOrder 14 factorList root full excluded

module P483729409N243Forward where
  module C = Cover.Character 483729407 Extra.P483729409.prime
  module F = C.F
  module N = C.N

  root : F.Residue
  root = F.decode 392285300

  factorList : Cover.Factors 243
  factorList = Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.unit)))))

  full : N.pow root 243 ≡ F.oneR
  full = F.certPow root F.oneR 243 (true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ []) refl refl

  excluded : C.CofactorWords factorList root
  excluded .(81) (Cover.head) = C.P.excludeWords root 81 (F.decode 425523082) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(81) (Cover.tail (Cover.head)) = C.P.excludeWords root 81 (F.decode 425523082) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(81) (Cover.tail (Cover.tail (Cover.head))) = C.P.excludeWords root 81 (F.decode 425523082) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(81) (Cover.tail (Cover.tail (Cover.tail (Cover.head)))) = C.P.excludeWords root 81 (F.decode 425523082) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(81) (Cover.tail (Cover.tail (Cover.tail (Cover.tail (Cover.head))))) = C.P.excludeWords root 81 (F.decode 425523082) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())

  exact : ∀ k → (k ≡ zero → ⊥) → k < 243 → N.pow root k ≡ F.oneR → ⊥
  exact = C.exactOrder 242 factorList root full excluded

module P483729409N243Inverse where
  module C = Cover.Character 483729407 Extra.P483729409.prime
  module F = C.F
  module N = C.N

  root : F.Residue
  root = F.decode 451958813

  factorList : Cover.Factors 243
  factorList = Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.unit)))))

  full : N.pow root 243 ≡ F.oneR
  full = F.certPow root F.oneR 243 (true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ []) refl refl

  excluded : C.CofactorWords factorList root
  excluded .(81) (Cover.head) = C.P.excludeWords root 81 (F.decode 58206326) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(81) (Cover.tail (Cover.head)) = C.P.excludeWords root 81 (F.decode 58206326) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(81) (Cover.tail (Cover.tail (Cover.head))) = C.P.excludeWords root 81 (F.decode 58206326) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(81) (Cover.tail (Cover.tail (Cover.tail (Cover.head)))) = C.P.excludeWords root 81 (F.decode 58206326) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(81) (Cover.tail (Cover.tail (Cover.tail (Cover.tail (Cover.head))))) = C.P.excludeWords root 81 (F.decode 58206326) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())

  exact : ∀ k → (k ≡ zero → ⊥) → k < 243 → N.pow root k ≡ F.oneR → ⊥
  exact = C.exactOrder 242 factorList root full excluded

module P1088391169N243Forward where
  module C = Cover.Character 1088391167 Extra.P1088391169.prime
  module F = C.F
  module N = C.N

  root : F.Residue
  root = F.decode 957104779

  factorList : Cover.Factors 243
  factorList = Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.unit)))))

  full : N.pow root 243 ≡ F.oneR
  full = F.certPow root F.oneR 243 (true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ []) refl refl

  excluded : C.CofactorWords factorList root
  excluded .(81) (Cover.head) = C.P.excludeWords root 81 (F.decode 726637430) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(81) (Cover.tail (Cover.head)) = C.P.excludeWords root 81 (F.decode 726637430) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(81) (Cover.tail (Cover.tail (Cover.head))) = C.P.excludeWords root 81 (F.decode 726637430) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(81) (Cover.tail (Cover.tail (Cover.tail (Cover.head)))) = C.P.excludeWords root 81 (F.decode 726637430) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(81) (Cover.tail (Cover.tail (Cover.tail (Cover.tail (Cover.head))))) = C.P.excludeWords root 81 (F.decode 726637430) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())

  exact : ∀ k → (k ≡ zero → ⊥) → k < 243 → N.pow root k ≡ F.oneR → ⊥
  exact = C.exactOrder 242 factorList root full excluded

module P1088391169N243Inverse where
  module C = Cover.Character 1088391167 Extra.P1088391169.prime
  module F = C.F
  module N = C.N

  root : F.Residue
  root = F.decode 117438713

  factorList : Cover.Factors 243
  factorList = Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.factor Extra.P3.prime (Cover.unit)))))

  full : N.pow root 243 ≡ F.oneR
  full = F.certPow root F.oneR 243 (true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ []) refl refl

  excluded : C.CofactorWords factorList root
  excluded .(81) (Cover.head) = C.P.excludeWords root 81 (F.decode 361753738) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(81) (Cover.tail (Cover.head)) = C.P.excludeWords root 81 (F.decode 361753738) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(81) (Cover.tail (Cover.tail (Cover.head))) = C.P.excludeWords root 81 (F.decode 361753738) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(81) (Cover.tail (Cover.tail (Cover.tail (Cover.head)))) = C.P.excludeWords root 81 (F.decode 361753738) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())
  excluded .(81) (Cover.tail (Cover.tail (Cover.tail (Cover.tail (Cover.head))))) = C.P.excludeWords root 81 (F.decode 361753738) (true ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) refl refl (λ ())

  exact : ∀ k → (k ≡ zero → ⊥) → k < 243 → N.pow root k ≡ F.oneR → ⊥
  exact = C.exactOrder 242 factorList root full excluded


module DASHI.Physics.YangMills.YMClaySU3ConcreteMatrix3TheoryExact where

------------------------------------------------------------------------
-- Concrete funext-free 9-field SU(3) matrix carrier and
-- `CertifiedSUNMatrixTheory 3 ConcreteMatrix3 ComplexPair` instance.
--
-- Primary sources / provenance:
--   * `DASHI/Physics/YangMills/SUNMatrixCarrier.agda`
--     (`ComplexMatrixOperations`, `IsSpecialUnitary`, `CertifiedSUNMatrixTheory`)
--   * `DASHI/Physics/YangMills/YMClaySUNConcreteUnitaryTraceRangeExact.agda`
--     (`C.ComplexPair`, `ConcreteMatrix`, `concreteDagger`, `concreteMultiply`,
--      `concreteIdentityMatrix`)
--   * `DASHI/Physics/YangMills/SU3LieAlgebraCoordinateCarrier.agda`
--     (9-field record `Matrix3` pattern avoiding function extensionality)
--   * Standard 3x3 Sarrus/Leibniz determinant and SU(3) group closure;
--     this module is a DASHI formalization over `RealAnalysisAxioms.ℝ` with
--     zero new postulates.
--
-- Scope:
--   * Proves the algebraic SU(3) matrix, unitary, and determinant-one closure
--     laws on `ConcreteMatrix3` without function extensionality or postulates.
--   * Does NOT claim Borel Haar measure, matrix exponential, Jacobian, or
--     one-link chart-ball volume lower bounds; those remain conditional.
--   * `clayYangMillsPromoted` remains `false`.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (_,_)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Bundles.Raw using (RawRing)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base as ℕ using ()
import Data.Nat.Properties as ℕP
open import Data.Sign.Base as Sign using ()
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (WeaklyDecidable)
open import Relation.Binary.PropositionalEquality using
  (cong; cong₂; sym; trans; subst; isEquivalence)
open import Relation.Nullary.Decidable.Core using (yes; no)
import Algebra.Properties.Semiring.Mult.TCOptimised as NaturalMultiplication
import Algebra.Properties.Ring as RingProperties
import Algebra.Solver.Ring as LegacyRingSolver
import Algebra.Solver.Ring.AlmostCommutativeRing as LegacyACR

open import DASHI.Foundations.RealAnalysisAxioms using
  ( ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; -ℝ_
  ; +-comm; +-assoc; +-identityˡ; +-identityʳ
  ; *-comm; *-assoc; *-distribˡ-+; *-distribʳ-+
  ; mulOneʳ; mulZeroʳ; mulZeroˡ
  ; subSelf; subEqAddNeg; negEqSubZero; negℝ-involutive; negℝ-add; negℝ-mulˡ; negℝ-mulʳ; negℝ-mul-neg
  )
open import DASHI.Geometry.Gauge.SUNPrimitives using
  (clayYangMillsPromoted; clayYangMillsPromotedIsFalse)
import DASHI.Physics.YangMills.CompactLieGroupCore as Core
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNConcreteUnitaryTraceRangeExact as ConcreteRange

open ConcreteRange.C using (ComplexPair; complex; re; im; zeroC; _+C_; _*C_; conjugateC)

------------------------------------------------------------------------
-- 1. Commutative-ring structure on RealAnalysisAxioms.ℝ (zero postulates)
------------------------------------------------------------------------

private
  zeroR : ℝ
  zeroR = 0ℝ

  oneR : ℝ
  oneR = 1ℝ

  _+R_ : ℝ → ℝ → ℝ
  _+R_ = _+ℝ_

  _*R_ : ℝ → ℝ → ℝ
  _*R_ = _*ℝ_

  -R_ : ℝ → ℝ
  -R_ = -ℝ_

  negInvR : ∀ x → (x +R (-R x)) ≡ zeroR
  negInvR x = trans (sym (subEqAddNeg x x)) (subSelf x)

  negInvL : ∀ x → ((-R x) +R x) ≡ zeroR
  negInvL x = trans (+-comm (-ℝ x) x) (negInvR x)

  mulOneL : ∀ x → (oneR *R x) ≡ x
  mulOneL x = trans (*-comm 1ℝ x) (mulOneʳ x)

  distribR : ∀ x y z → ((y +R z) *R x) ≡ ((y *R x) +R (z *R x))
  distribR x y z = *-distribʳ-+ y z x

  realIsCommutativeRing :
    IsCommutativeRing _≡_ _+R_ _*R_ -R_ zeroR oneR
  realIsCommutativeRing = record
    { isRing = record
        { +-isAbelianGroup = record
            { isGroup = record
                { isMonoid = record
                    { isSemigroup = record
                        { isMagma = record
                            { isEquivalence = isEquivalence
                            ; ∙-cong = cong₂ _+R_
                            }
                        ; assoc = +-assoc
                        }
                    ; identity = +-identityˡ , +-identityʳ
                    }
                ; inverse = negInvL , negInvR
                ; ⁻¹-cong = cong -R_
                }
            ; comm = +-comm
            }
        ; *-cong = cong₂ _*R_
        ; *-assoc = *-assoc
        ; *-identity = mulOneL , mulOneʳ
        ; distrib = *-distribˡ-+ , distribR
        }
    ; *-comm = *-comm
    }

  realCommutativeRing : CommutativeRing 0ℓ 0ℓ
  realCommutativeRing = record
    { Carrier = ℝ
    ; _≈_ = _≡_
    ; _+_ = _+R_
    ; _*_ = _*R_
    ; -_ = -R_
    ; 0# = zeroR
    ; 1# = oneR
    ; isCommutativeRing = realIsCommutativeRing
    }

  regroup4R : ∀ a b c d → ((a +R b) +R (c +R d)) ≡ ((a +R c) +R (b +R d))
  regroup4R a b c d =
    trans (+-assoc a b (c +R d))
      (trans
        (cong (a +R_)
          (trans (sym (+-assoc b c d))
            (trans (cong (_+R d) (+-comm b c))
              (+-assoc c b d))))
        (sym (+-assoc a c (b +R d))))

  negAddDistR : ∀ a b → (-R (a +R b)) ≡ ((-R a) +R (-R b))
  negAddDistR = negℝ-add

  negMulR : ∀ a b → (-R (a *R b)) ≡ (a *R (-R b))
  negMulR a b = sym (negℝ-mulʳ a b)

  negMulL : ∀ a b → (-R (a *R b)) ≡ ((-R a) *R b)
  negMulL a b = sym (negℝ-mulˡ a b)

  negZeroR : (-R zeroR) ≡ zeroR
  negZeroR = trans (negEqSubZero zeroR) (subSelf zeroR)

------------------------------------------------------------------------
-- 2. Commutative-ring structure and conjugation on ComplexPair
------------------------------------------------------------------------

oneC3 : ComplexPair
oneC3 = complex 1ℝ 0ℝ

negC : ComplexPair → ComplexPair
negC (complex a b) = complex (-ℝ a) (-ℝ b)

_-C_ : ComplexPair → ComplexPair → ComplexPair
x -C y = x +C negC y

infixl 20 _-C_

private
  mkComplexEq : ∀ {a₁ b₁ a₂ b₂ : ℝ} →
    a₁ ≡ a₂ → b₁ ≡ b₂ → complex a₁ b₁ ≡ complex a₂ b₂
  mkComplexEq refl refl = refl

  +C-assoc : ∀ x y z → ((x +C y) +C z) ≡ (x +C (y +C z))
  +C-assoc (complex a b) (complex c d) (complex e f) =
    mkComplexEq (+-assoc a c e) (+-assoc b d f)

  +C-comm : ∀ x y → (x +C y) ≡ (y +C x)
  +C-comm (complex a b) (complex c d) =
    mkComplexEq (+-comm a c) (+-comm b d)

  +C-idL : ∀ x → (zeroC +C x) ≡ x
  +C-idL (complex a b) = mkComplexEq (+-identityˡ a) (+-identityˡ b)

  +C-idR : ∀ x → (x +C zeroC) ≡ x
  +C-idR (complex a b) = mkComplexEq (+-identityʳ a) (+-identityʳ b)

  +C-invR : ∀ x → (x +C negC x) ≡ zeroC
  +C-invR (complex a b) = mkComplexEq (negInvR a) (negInvR b)

  +C-invL : ∀ x → (negC x +C x) ≡ zeroC
  +C-invL (complex a b) = mkComplexEq (negInvL a) (negInvL b)

  *C-assoc-re : ∀ a b c d e f →
    ((((a *R c) -ℝ (b *R d)) *R e) -ℝ (((a *R d) +R (b *R c)) *R f))
    ≡ ((a *R ((c *R e) -ℝ (d *R f))) -ℝ (b *R ((c *R f) +R (d *R e))))
  *C-assoc-re a b c d e f =
    let
      lhs1 =
        trans
          (cong₂ _-ℝ_
            (trans (cong (_*R e) (subEqAddNeg (a *R c) (b *R d)))
              (trans (*-distribʳ-+ (a *R c) (-R (b *R d)) e)
                (cong₂ _+R_ (*-assoc a c e) (trans (sym (negMulL (b *R d) e)) (cong -R_ (*-assoc b d e))))))
            (trans (*-distribʳ-+ (a *R d) (b *R c) f)
              (cong₂ _+R_ (*-assoc a d f) (*-assoc b c f))))
          (trans (subEqAddNeg ((a *R (c *R e)) +R (-R (b *R (d *R e)))) ((a *R (d *R f)) +R (b *R (c *R f))))
            (cong (((a *R (c *R e)) +R (-R (b *R (d *R e)))) +R_) (negAddDistR (a *R (d *R f)) (b *R (c *R f)))))
      lhs2 =
        trans lhs1
          (regroup4R (a *R (c *R e)) (-R (b *R (d *R e))) (-R (a *R (d *R f))) (-R (b *R (c *R f))))
      rhs1 =
        trans
          (cong₂ _-ℝ_
            (trans (cong (a *R_) (subEqAddNeg (c *R e) (d *R f)))
              (trans (*-distribˡ-+ a (c *R e) (-R (d *R f)))
                (cong ((a *R (c *R e)) +R_) (sym (negMulR a (d *R f))))))
            (*-distribˡ-+ b (c *R f) (d *R e)))
          (trans (subEqAddNeg ((a *R (c *R e)) +R (-R (a *R (d *R f)))) ((b *R (c *R f)) +R (b *R (d *R e))))
            (cong (((a *R (c *R e)) +R (-R (a *R (d *R f)))) +R_)
              (trans (negAddDistR (b *R (c *R f)) (b *R (d *R e)))
                (+-comm (-R (b *R (c *R f))) (-R (b *R (d *R e)))))))
    in
    trans lhs2 (sym rhs1)

  *C-assoc-im : ∀ a b c d e f →
    ((((a *R c) -ℝ (b *R d)) *R f) +R (((a *R d) +R (b *R c)) *R e))
    ≡ ((a *R ((c *R f) +R (d *R e))) +R (b *R ((c *R e) -ℝ (d *R f))))
  *C-assoc-im a b c d e f =
    let
      lhs1 =
        cong₂ _+R_
          (trans (cong (_*R f) (subEqAddNeg (a *R c) (b *R d)))
            (trans (*-distribʳ-+ (a *R c) (-R (b *R d)) f)
              (cong₂ _+R_ (*-assoc a c f) (trans (sym (negMulL (b *R d) f)) (cong -R_ (*-assoc b d f))))))
          (trans (*-distribʳ-+ (a *R d) (b *R c) e)
            (cong₂ _+R_ (*-assoc a d e) (*-assoc b c e)))
      lhs2 =
        trans lhs1
          (regroup4R (a *R (c *R f)) (-R (b *R (d *R f))) (a *R (d *R e)) (b *R (c *R e)))
      rhs1 =
        cong₂ _+R_
          (*-distribˡ-+ a (c *R f) (d *R e))
          (trans (cong (b *R_) (subEqAddNeg (c *R e) (d *R f)))
            (trans (*-distribˡ-+ b (c *R e) (-R (d *R f)))
              (trans (cong ((b *R (c *R e)) +R_) (sym (negMulR b (d *R f))))
                (+-comm (b *R (c *R e)) (-R (b *R (d *R f)))))))
    in
    trans lhs2 (sym rhs1)

  *C-assoc : ∀ x y z → ((x *C y) *C z) ≡ (x *C (y *C z))
  *C-assoc (complex a b) (complex c d) (complex e f) =
    mkComplexEq (*C-assoc-re a b c d e f) (*C-assoc-im a b c d e f)

  *C-comm : ∀ x y → (x *C y) ≡ (y *C x)
  *C-comm (complex a b) (complex c d) =
    mkComplexEq
      (cong₂ _-ℝ_ (*-comm a c) (*-comm b d))
      (trans (cong₂ _+R_ (*-comm a d) (*-comm b c)) (+-comm (d *R a) (c *R b)))

  *C-idL : ∀ x → (oneC3 *C x) ≡ x
  *C-idL (complex a b) =
    mkComplexEq
      (trans (cong₂ _-ℝ_ (mulOneL a) (mulZeroˡ b))
        (trans (subEqAddNeg a zeroR)
          (trans (cong (a +R_) negZeroR)
            (+-identityʳ a))))
      (trans (cong₂ _+R_ (mulOneL b) (mulZeroˡ a)) (+-identityʳ b))

  *C-idR : ∀ x → (x *C oneC3) ≡ x
  *C-idR x = trans (*C-comm x oneC3) (*C-idL x)

  *C-zeroL : ∀ x → (zeroC *C x) ≡ zeroC
  *C-zeroL (complex a b) =
    mkComplexEq
      (trans (cong₂ _-ℝ_ (mulZeroˡ a) (mulZeroˡ b)) (subSelf zeroR))
      (trans (cong₂ _+R_ (mulZeroˡ b) (mulZeroˡ a)) (+-identityˡ zeroR))

  *C-zeroR : ∀ x → (x *C zeroC) ≡ zeroC
  *C-zeroR x = trans (*C-comm x zeroC) (*C-zeroL x)

  *C-distribL : ∀ x y z → (x *C (y +C z)) ≡ ((x *C y) +C (x *C z))
  *C-distribL (complex a b) (complex c d) (complex e f) =
    mkComplexEq
      (trans
        (cong₂ _-ℝ_ (*-distribˡ-+ a c e) (*-distribˡ-+ b d f))
        (trans (subEqAddNeg ((a *R c) +R (a *R e)) ((b *R d) +R (b *R f)))
          (trans (cong (((a *R c) +R (a *R e)) +R_) (negAddDistR (b *R d) (b *R f)))
            (trans (regroup4R (a *R c) (a *R e) (-R (b *R d)) (-R (b *R f)))
              (cong₂ _+R_
                (sym (subEqAddNeg (a *R c) (b *R d)))
                (sym (subEqAddNeg (a *R e) (b *R f))))))))
      (trans (cong₂ _+R_ (*-distribˡ-+ a d f) (*-distribˡ-+ b c e))
        (regroup4R (a *R d) (a *R f) (b *R c) (b *R e)))

  *C-distribR : ∀ x y z → ((y +C z) *C x) ≡ ((y *C x) +C (z *C x))
  *C-distribR x y z =
    trans (*C-comm (y +C z) x)
      (trans (*C-distribL x y z)
        (cong₂ _+C_ (*C-comm x y) (*C-comm x z)))

  complexIsCommutativeRing :
    IsCommutativeRing _≡_ _+C_ _*C_ negC zeroC oneC3
  complexIsCommutativeRing = record
    { isRing = record
        { +-isAbelianGroup = record
            { isGroup = record
                { isMonoid = record
                    { isSemigroup = record
                        { isMagma = record
                            { isEquivalence = isEquivalence
                            ; ∙-cong = cong₂ _+C_
                            }
                        ; assoc = +C-assoc
                        }
                    ; identity = +C-idL , +C-idR
                    }
                ; inverse = +C-invL , +C-invR
                ; ⁻¹-cong = cong negC
                }
            ; comm = +C-comm
            }
        ; *-cong = cong₂ _*C_
        ; *-assoc = *C-assoc
        ; *-identity = *C-idL , *C-idR
        ; distrib = *C-distribL , *C-distribR
        }
    ; *-comm = *C-comm
    }

  complexCommutativeRing : CommutativeRing 0ℓ 0ℓ
  complexCommutativeRing = record
    { Carrier = ComplexPair
    ; _≈_ = _≡_
    ; _+_ = _+C_
    ; _*_ = _*C_
    ; -_ = negC
    ; 0# = zeroC
    ; 1# = oneC3
    ; isCommutativeRing = complexIsCommutativeRing
    }

  module CComm = CommutativeRing complexCommutativeRing
  module CRingProps = RingProperties CComm.ring
  module CNatMul = NaturalMultiplication CComm.semiring

  complexLegacyRing : LegacyACR.AlmostCommutativeRing 0ℓ 0ℓ
  complexLegacyRing = LegacyACR.fromCommutativeRing complexCommutativeRing

  intRawRing : RawRing 0ℓ 0ℓ
  intRawRing = record
    { Carrier = ℤ
    ; _≈_ = _≡_
    ; _+_ = ℤ._+_
    ; _*_ = ℤ._*_
    ; -_ = ℤ.-_
    ; 0# = + 0
    ; 1# = + 1
    }

  interpInt : ℤ → ComplexPair
  interpInt (+ n) = n CNatMul.× oneC3
  interpInt -[1+ n ] = negC (suc n CNatMul.× oneC3)

  interpNegNat : ∀ n → interpInt (ℤ.- (+ n)) ≡ negC (n CNatMul.× oneC3)
  interpNegNat zero = sym CRingProps.-0#≈0#
  interpNegNat (suc n) = refl

  interpNeg : ∀ z → interpInt (ℤ.- z) ≡ negC (interpInt z)
  interpNeg (+ n) = interpNegNat n
  interpNeg -[1+ n ] = sym (CRingProps.-‿involutive (suc n CNatMul.× oneC3))

  negCAdd : ∀ x y → negC (x +C y) ≡ (negC x +C negC y)
  negCAdd (complex a b) (complex c d) = mkComplexEq (negℝ-add a c) (negℝ-add b d)

  interpSub : ∀ m n → interpInt (m ℤ.⊖ n) ≡ ((m CNatMul.× oneC3) +C negC (n CNatMul.× oneC3))
  interpSub zero zero = sym (trans (cong (zeroC +C_) CRingProps.-0#≈0#) (+C-idL zeroC))
  interpSub zero (suc n) = sym (+C-idL (negC (suc n CNatMul.× oneC3)))
  interpSub (suc m) zero = sym (trans (cong ((suc m CNatMul.× oneC3) +C_) CRingProps.-0#≈0#) (+C-idR (suc m CNatMul.× oneC3)))
  interpSub (suc m) (suc n) =
    trans (cong interpInt (ℤP.[1+m]⊖[1+n]≡m⊖n m n))
      (trans (interpSub m n)
      (sym
        (trans
          (cong₂ _+C_ (CNatMul.×-homo-+ oneC3 1 m) (trans (cong negC (CNatMul.×-homo-+ oneC3 1 n)) (negCAdd (1 CNatMul.× oneC3) (n CNatMul.× oneC3))))
          (trans
            (CComm.+-assoc (1 CNatMul.× oneC3) (m CNatMul.× oneC3) (negC (1 CNatMul.× oneC3) +C negC (n CNatMul.× oneC3)))
            (trans
              (cong ((1 CNatMul.× oneC3) +C_)
                (trans (sym (CComm.+-assoc (m CNatMul.× oneC3) (negC (1 CNatMul.× oneC3)) (negC (n CNatMul.× oneC3))))
                  (trans (cong (_+C negC (n CNatMul.× oneC3)) (+C-comm (m CNatMul.× oneC3) (negC (1 CNatMul.× oneC3))))
                    (CComm.+-assoc (negC (1 CNatMul.× oneC3)) (m CNatMul.× oneC3) (negC (n CNatMul.× oneC3))))))
              (trans
                (sym (CComm.+-assoc (1 CNatMul.× oneC3) (negC (1 CNatMul.× oneC3)) ((m CNatMul.× oneC3) +C negC (n CNatMul.× oneC3))))
                (trans (cong (_+C ((m CNatMul.× oneC3) +C negC (n CNatMul.× oneC3))) (+C-invR (1 CNatMul.× oneC3)))
                  (+C-idL ((m CNatMul.× oneC3) +C negC (n CNatMul.× oneC3))))))))))

  interpAdd : ∀ x y → interpInt (x ℤ.+ y) ≡ (interpInt x +C interpInt y)
  interpAdd (+ m) (+ n) = CNatMul.×-homo-+ oneC3 m n
  interpAdd (+ m) -[1+ n ] = interpSub m (suc n)
  interpAdd -[1+ m ] (+ n) = trans (interpSub n (suc m)) (+C-comm (n CNatMul.× oneC3) (negC (suc m CNatMul.× oneC3)))
  interpAdd -[1+ m ] -[1+ n ] =
    trans (cong (λ k → negC (suc k CNatMul.× oneC3)) (sym (ℕP.+-suc m n)))
      (trans (cong negC (CNatMul.×-homo-+ oneC3 (suc m) (suc n)))
        (negCAdd (suc m CNatMul.× oneC3) (suc n CNatMul.× oneC3)))

  interpMul : ∀ x y → interpInt (x ℤ.* y) ≡ (interpInt x *C interpInt y)
  interpMul (+ zero) (+ n) = sym (*C-zeroL (n CNatMul.× oneC3))
  interpMul (+ (suc m)) (+ zero) =
    trans (cong (λ k → interpInt (Sign.+ ℤ.◃ k)) (ℕP.*-zeroʳ (suc m)))
      (sym (*C-zeroR (suc m CNatMul.× oneC3)))
  interpMul (+ (suc m)) (+ (suc n)) = CNatMul.×1-homo-* (suc m) (suc n)
  interpMul (+ zero) -[1+ n ] = sym (*C-zeroL (negC (suc n CNatMul.× oneC3)))
  interpMul (+ (suc m)) -[1+ n ] =
    trans (interpNegNat (suc m ℕ.* suc n))
      (trans (cong negC (CNatMul.×1-homo-* (suc m) (suc n)))
        (CRingProps.-‿distribʳ-* (suc m CNatMul.× oneC3) (suc n CNatMul.× oneC3)))
  interpMul -[1+ m ] (+ zero) =
    trans (cong (λ k → interpInt (Sign.- ℤ.◃ k)) (ℕP.*-zeroʳ (suc m)))
      (sym (*C-zeroR (negC (suc m CNatMul.× oneC3))))
  interpMul -[1+ m ] (+ (suc n)) =
    trans (interpNegNat (suc m ℕ.* suc n))
      (trans (cong negC (CNatMul.×1-homo-* (suc m) (suc n)))
        (CRingProps.-‿distribˡ-* (suc m CNatMul.× oneC3) (suc n CNatMul.× oneC3)))
  interpMul -[1+ m ] -[1+ n ] =
    trans (CNatMul.×1-homo-* (suc m) (suc n))
      (sym (CRingProps.[-x][-y]≈xy (suc m CNatMul.× oneC3) (suc n CNatMul.× oneC3)))

  intMorphism : intRawRing LegacyACR.-Raw-AlmostCommutative⟶ complexLegacyRing
  intMorphism = record
    { ⟦_⟧ = interpInt
    ; +-homo = interpAdd
    ; *-homo = interpMul
    ; -‿homo = interpNeg
    ; 0-homo = refl
    ; 1-homo = refl
    }

  intWeakEq : WeaklyDecidable (LegacyACR.Induced-equivalence intMorphism)
  intWeakEq x y with x ℤP.≟ y
  ... | yes refl = just refl
  ... | no _ = nothing

  module ComplexSolver =
    LegacyRingSolver intRawRing complexLegacyRing intMorphism intWeakEq
  open ComplexSolver using (solve; _:=_; _:+_; _:*_; :-_; con)

  conjInvol : ∀ z → conjugateC (conjugateC z) ≡ z
  conjInvol (complex a b) = mkComplexEq refl (negℝ-involutive b)

  conjOne : conjugateC oneC3 ≡ oneC3
  conjOne = mkComplexEq refl negZeroR

  conjNeg : ∀ z → conjugateC (negC z) ≡ negC (conjugateC z)
  conjNeg (complex a b) = refl

  conjAdd : ∀ x y → conjugateC (x +C y) ≡ (conjugateC x +C conjugateC y)
  conjAdd (complex a b) (complex c d) = mkComplexEq refl (negℝ-add b d)

  conjMul : ∀ x y → conjugateC (x *C y) ≡ (conjugateC x *C conjugateC y)
  conjMul (complex a b) (complex c d) =
    mkComplexEq
      (cong (λ t → (a *R c) -ℝ t) (sym (negℝ-mul-neg b d)))
      (trans (negAddDistR (a *R d) (b *R c))
        (cong₂ _+R_ (negMulR a d) (negMulL b c)))

------------------------------------------------------------------------
-- 3. Funext-free 9-field ConcreteMatrix3 carrier and round-trip
------------------------------------------------------------------------

record ConcreteMatrix3 : Set where
  constructor matrix3
  field
    m00 m01 m02 : ComplexPair
    m10 m11 m12 : ComplexPair
    m20 m21 m22 : ComplexPair

open ConcreteMatrix3 public

private
  f0 f1 f2 : Fin 3
  f0 = zero
  f1 = suc zero
  f2 = suc (suc zero)

toConcreteMatrix : ConcreteMatrix3 → ConcreteRange.ConcreteMatrix 3
toConcreteMatrix A zero zero = m00 A
toConcreteMatrix A zero (suc zero) = m01 A
toConcreteMatrix A zero (suc (suc zero)) = m02 A
toConcreteMatrix A (suc zero) zero = m10 A
toConcreteMatrix A (suc zero) (suc zero) = m11 A
toConcreteMatrix A (suc zero) (suc (suc zero)) = m12 A
toConcreteMatrix A (suc (suc zero)) zero = m20 A
toConcreteMatrix A (suc (suc zero)) (suc zero) = m21 A
toConcreteMatrix A (suc (suc zero)) (suc (suc zero)) = m22 A

fromConcreteMatrix : ConcreteRange.ConcreteMatrix 3 → ConcreteMatrix3
fromConcreteMatrix M =
  matrix3
    (M f0 f0) (M f0 f1) (M f0 f2)
    (M f1 f0) (M f1 f1) (M f1 f2)
    (M f2 f0) (M f2 f1) (M f2 f2)

fromToConcreteMatrix : ∀ A → fromConcreteMatrix (toConcreteMatrix A) ≡ A
fromToConcreteMatrix (matrix3 _ _ _ _ _ _ _ _ _) = refl

toFromConcreteMatrix :
  ∀ M (i j : Fin 3) → toConcreteMatrix (fromConcreteMatrix M) i j ≡ M i j
toFromConcreteMatrix M zero zero = refl
toFromConcreteMatrix M zero (suc zero) = refl
toFromConcreteMatrix M zero (suc (suc zero)) = refl
toFromConcreteMatrix M (suc zero) zero = refl
toFromConcreteMatrix M (suc zero) (suc zero) = refl
toFromConcreteMatrix M (suc zero) (suc (suc zero)) = refl
toFromConcreteMatrix M (suc (suc zero)) zero = refl
toFromConcreteMatrix M (suc (suc zero)) (suc zero) = refl
toFromConcreteMatrix M (suc (suc zero)) (suc (suc zero)) = refl

------------------------------------------------------------------------
-- 4. Operations and 3x3 Sarrus determinant
------------------------------------------------------------------------

identityM3 : ConcreteMatrix3
identityM3 =
  matrix3
    oneC3 zeroC zeroC
    zeroC oneC3 zeroC
    zeroC zeroC oneC3

daggerM3 : ConcreteMatrix3 → ConcreteMatrix3
daggerM3 A =
  matrix3
    (conjugateC (m00 A)) (conjugateC (m10 A)) (conjugateC (m20 A))
    (conjugateC (m01 A)) (conjugateC (m11 A)) (conjugateC (m21 A))
    (conjugateC (m02 A)) (conjugateC (m12 A)) (conjugateC (m22 A))

private
  dot3 : ComplexPair → ComplexPair → ComplexPair →
         ComplexPair → ComplexPair → ComplexPair → ComplexPair
  dot3 a0 a1 a2 b0 b1 b2 = ((a0 *C b0) +C (a1 *C b1)) +C (a2 *C b2)

multiplyM3 : ConcreteMatrix3 → ConcreteMatrix3 → ConcreteMatrix3
multiplyM3 A B =
  matrix3
    (dot3 (m00 A) (m01 A) (m02 A) (m00 B) (m10 B) (m20 B))
    (dot3 (m00 A) (m01 A) (m02 A) (m01 B) (m11 B) (m21 B))
    (dot3 (m00 A) (m01 A) (m02 A) (m02 B) (m12 B) (m22 B))
    (dot3 (m10 A) (m11 A) (m12 A) (m00 B) (m10 B) (m20 B))
    (dot3 (m10 A) (m11 A) (m12 A) (m01 B) (m11 B) (m21 B))
    (dot3 (m10 A) (m11 A) (m12 A) (m02 B) (m12 B) (m22 B))
    (dot3 (m20 A) (m21 A) (m22 A) (m00 B) (m10 B) (m20 B))
    (dot3 (m20 A) (m21 A) (m22 A) (m01 B) (m11 B) (m21 B))
    (dot3 (m20 A) (m21 A) (m22 A) (m02 B) (m12 B) (m22 B))

detM3 : ConcreteMatrix3 → ComplexPair
detM3 A =
  ((m00 A *C ((m11 A *C m22 A) -C (m12 A *C m21 A)))
  -C (m01 A *C ((m10 A *C m22 A) -C (m12 A *C m20 A))))
  +C (m02 A *C ((m10 A *C m21 A) -C (m11 A *C m20 A)))

concreteMatrix3Operations :
  SUN.ComplexMatrixOperations ConcreteMatrix3 ComplexPair
concreteMatrix3Operations = record
  { identityM = identityM3
  ; multiplyM = multiplyM3
  ; daggerM = daggerM3
  ; determinant = detM3
  ; oneC = oneC3
  }

------------------------------------------------------------------------
-- 5. Algebraic SU(3) group and determinant-one closure laws
------------------------------------------------------------------------

private
  matrix3Eq : ∀ {A B : ConcreteMatrix3} →
    m00 A ≡ m00 B → m01 A ≡ m01 B → m02 A ≡ m02 B →
    m10 A ≡ m10 B → m11 A ≡ m11 B → m12 A ≡ m12 B →
    m20 A ≡ m20 B → m21 A ≡ m21 B → m22 A ≡ m22 B →
    A ≡ B
  matrix3Eq {matrix3 _ _ _ _ _ _ _ _ _} {matrix3 _ _ _ _ _ _ _ _ _}
    refl refl refl refl refl refl refl refl refl = refl

  row0IdL : ∀ x y z → (((oneC3 *C x) +C (zeroC *C y)) +C (zeroC *C z)) ≡ x
  row0IdL = solve 3 (λ x y z → (((con (+ 1) :* x) :+ (con (+ 0) :* y)) :+ (con (+ 0) :* z)) := x) refl

  row1IdL : ∀ x y z → (((zeroC *C x) +C (oneC3 *C y)) +C (zeroC *C z)) ≡ y
  row1IdL = solve 3 (λ x y z → (((con (+ 0) :* x) :+ (con (+ 1) :* y)) :+ (con (+ 0) :* z)) := y) refl

  row2IdL : ∀ x y z → (((zeroC *C x) +C (zeroC *C y)) +C (oneC3 *C z)) ≡ z
  row2IdL = solve 3 (λ x y z → (((con (+ 0) :* x) :+ (con (+ 0) :* y)) :+ (con (+ 1) :* z)) := z) refl

  col0IdR : ∀ x y z → (((x *C oneC3) +C (y *C zeroC)) +C (z *C zeroC)) ≡ x
  col0IdR = solve 3 (λ x y z → (((x :* con (+ 1)) :+ (y :* con (+ 0))) :+ (z :* con (+ 0))) := x) refl

  col1IdR : ∀ x y z → (((x *C zeroC) +C (y *C oneC3)) +C (z *C zeroC)) ≡ y
  col1IdR = solve 3 (λ x y z → (((x :* con (+ 0)) :+ (y :* con (+ 1))) :+ (z :* con (+ 0))) := y) refl

  col2IdR : ∀ x y z → (((x *C zeroC) +C (y *C zeroC)) +C (z *C oneC3)) ≡ z
  col2IdR = solve 3 (λ x y z → (((x :* con (+ 0)) :+ (y :* con (+ 0))) :+ (z :* con (+ 1))) := z) refl

  dotAssoc : ∀ a0 a1 a2 b00 b01 b02 b10 b11 b12 b20 b21 b22 c0 c1 c2 →
    dot3 (dot3 a0 a1 a2 b00 b10 b20) (dot3 a0 a1 a2 b01 b11 b21) (dot3 a0 a1 a2 b02 b12 b22) c0 c1 c2
    ≡ dot3 a0 a1 a2 (dot3 b00 b01 b02 c0 c1 c2) (dot3 b10 b11 b12 c0 c1 c2) (dot3 b20 b21 b22 c0 c1 c2)
  dotAssoc = solve 15
    (λ a0 a1 a2 b00 b01 b02 b10 b11 b12 b20 b21 b22 c0 c1 c2 →
      ((((((a0 :* b00) :+ (a1 :* b10)) :+ (a2 :* b20)) :* c0)
       :+ ((((a0 :* b01) :+ (a1 :* b11)) :+ (a2 :* b21)) :* c1))
       :+ ((((a0 :* b02) :+ (a1 :* b12)) :+ (a2 :* b22)) :* c2))
      :=
      ((((a0 :* (((b00 :* c0) :+ (b01 :* c1)) :+ (b02 :* c2)))
       :+ (a1 :* (((b10 :* c0) :+ (b11 :* c1)) :+ (b12 :* c2))))
       :+ (a2 :* (((b20 :* c0) :+ (b21 :* c1)) :+ (b22 :* c2))))))
    refl

  conjDot3 : ∀ a0 a1 a2 b0 b1 b2 →
    conjugateC (dot3 a0 a1 a2 b0 b1 b2)
    ≡ dot3 (conjugateC b0) (conjugateC b1) (conjugateC b2)
           (conjugateC a0) (conjugateC a1) (conjugateC a2)
  conjDot3 a0 a1 a2 b0 b1 b2 =
    trans (conjAdd ((a0 *C b0) +C (a1 *C b1)) (a2 *C b2))
      (trans (cong₂ _+C_ (conjAdd (a0 *C b0) (a1 *C b1)) (conjMul a2 b2))
        (trans (cong₂ _+C_ (cong₂ _+C_ (conjMul a0 b0) (conjMul a1 b1)) refl)
          (cong₂ _+C_ (cong₂ _+C_ (*C-comm (conjugateC a0) (conjugateC b0)) (*C-comm (conjugateC a1) (conjugateC b1))) (*C-comm (conjugateC a2) (conjugateC b2)))))

daggerInvolutive3 : ∀ A → daggerM3 (daggerM3 A) ≡ A
daggerInvolutive3 A =
  matrix3Eq
    (conjInvol (m00 A)) (conjInvol (m01 A)) (conjInvol (m02 A))
    (conjInvol (m10 A)) (conjInvol (m11 A)) (conjInvol (m12 A))
    (conjInvol (m20 A)) (conjInvol (m21 A)) (conjInvol (m22 A))

identityLeft3 : ∀ A → multiplyM3 identityM3 A ≡ A
identityLeft3 A =
  matrix3Eq
    (row0IdL (m00 A) (m10 A) (m20 A))
    (row0IdL (m01 A) (m11 A) (m21 A))
    (row0IdL (m02 A) (m12 A) (m22 A))
    (row1IdL (m00 A) (m10 A) (m20 A))
    (row1IdL (m01 A) (m11 A) (m21 A))
    (row1IdL (m02 A) (m12 A) (m22 A))
    (row2IdL (m00 A) (m10 A) (m20 A))
    (row2IdL (m01 A) (m11 A) (m21 A))
    (row2IdL (m02 A) (m12 A) (m22 A))

identityRight3 : ∀ A → multiplyM3 A identityM3 ≡ A
identityRight3 A =
  matrix3Eq
    (col0IdR (m00 A) (m01 A) (m02 A))
    (col1IdR (m00 A) (m01 A) (m02 A))
    (col2IdR (m00 A) (m01 A) (m02 A))
    (col0IdR (m10 A) (m11 A) (m12 A))
    (col1IdR (m10 A) (m11 A) (m12 A))
    (col2IdR (m10 A) (m11 A) (m12 A))
    (col0IdR (m20 A) (m21 A) (m22 A))
    (col1IdR (m20 A) (m21 A) (m22 A))
    (col2IdR (m20 A) (m21 A) (m22 A))

multiplyAssociative3 : ∀ A B C →
  multiplyM3 (multiplyM3 A B) C ≡ multiplyM3 A (multiplyM3 B C)
multiplyAssociative3 A B C =
  matrix3Eq
    (dotAssoc (m00 A) (m01 A) (m02 A) (m00 B) (m01 B) (m02 B) (m10 B) (m11 B) (m12 B) (m20 B) (m21 B) (m22 B) (m00 C) (m10 C) (m20 C))
    (dotAssoc (m00 A) (m01 A) (m02 A) (m00 B) (m01 B) (m02 B) (m10 B) (m11 B) (m12 B) (m20 B) (m21 B) (m22 B) (m01 C) (m11 C) (m21 C))
    (dotAssoc (m00 A) (m01 A) (m02 A) (m00 B) (m01 B) (m02 B) (m10 B) (m11 B) (m12 B) (m20 B) (m21 B) (m22 B) (m02 C) (m12 C) (m22 C))
    (dotAssoc (m10 A) (m11 A) (m12 A) (m00 B) (m01 B) (m02 B) (m10 B) (m11 B) (m12 B) (m20 B) (m21 B) (m22 B) (m00 C) (m10 C) (m20 C))
    (dotAssoc (m10 A) (m11 A) (m12 A) (m00 B) (m01 B) (m02 B) (m10 B) (m11 B) (m12 B) (m20 B) (m21 B) (m22 B) (m01 C) (m11 C) (m21 C))
    (dotAssoc (m10 A) (m11 A) (m12 A) (m00 B) (m01 B) (m02 B) (m10 B) (m11 B) (m12 B) (m20 B) (m21 B) (m22 B) (m02 C) (m12 C) (m22 C))
    (dotAssoc (m20 A) (m21 A) (m22 A) (m00 B) (m01 B) (m02 B) (m10 B) (m11 B) (m12 B) (m20 B) (m21 B) (m22 B) (m00 C) (m10 C) (m20 C))
    (dotAssoc (m20 A) (m21 A) (m22 A) (m00 B) (m01 B) (m02 B) (m10 B) (m11 B) (m12 B) (m20 B) (m21 B) (m22 B) (m01 C) (m11 C) (m21 C))
    (dotAssoc (m20 A) (m21 A) (m22 A) (m00 B) (m01 B) (m02 B) (m10 B) (m11 B) (m12 B) (m20 B) (m21 B) (m22 B) (m02 C) (m12 C) (m22 C))

daggerMul3 : ∀ A B →
  daggerM3 (multiplyM3 A B) ≡ multiplyM3 (daggerM3 B) (daggerM3 A)
daggerMul3 A B =
  matrix3Eq
    (conjDot3 (m00 A) (m01 A) (m02 A) (m00 B) (m10 B) (m20 B))
    (conjDot3 (m10 A) (m11 A) (m12 A) (m00 B) (m10 B) (m20 B))
    (conjDot3 (m20 A) (m21 A) (m22 A) (m00 B) (m10 B) (m20 B))
    (conjDot3 (m00 A) (m01 A) (m02 A) (m01 B) (m11 B) (m21 B))
    (conjDot3 (m10 A) (m11 A) (m12 A) (m01 B) (m11 B) (m21 B))
    (conjDot3 (m20 A) (m21 A) (m22 A) (m01 B) (m11 B) (m21 B))
    (conjDot3 (m00 A) (m01 A) (m02 A) (m02 B) (m12 B) (m22 B))
    (conjDot3 (m10 A) (m11 A) (m12 A) (m02 B) (m12 B) (m22 B))
    (conjDot3 (m20 A) (m21 A) (m22 A) (m02 B) (m12 B) (m22 B))

private
  record Row3 : Set where
    constructor row3
    field
      c0 c1 c2 : ComplexPair

  detRow3 : Row3 → Row3 → Row3 → ComplexPair
  detRow3 (row3 a0 a1 a2) (row3 b0 b1 b2) (row3 c0 c1 c2) =
    ((a0 *C ((b1 *C c2) -C (b2 *C c1)))
    -C (a1 *C ((b0 *C c2) -C (b2 *C c0))))
    +C (a2 *C ((b0 *C c1) -C (b1 *C c0)))

  addRow3 : Row3 → Row3 → Row3
  addRow3 (row3 a0 a1 a2) (row3 b0 b1 b2) = row3 (a0 +C b0) (a1 +C b1) (a2 +C b2)

  scaleRow3 : ComplexPair → Row3 → Row3
  scaleRow3 s (row3 a0 a1 a2) = row3 (s *C a0) (s *C a1) (s *C a2)

  linRow3 : ComplexPair → ComplexPair → ComplexPair → Row3 → Row3 → Row3 → Row3
  linRow3 s0 s1 s2 r0 r1 r2 = addRow3 (addRow3 (scaleRow3 s0 r0) (scaleRow3 s1 r1)) (scaleRow3 s2 r2)

  detRow3Add0 : ∀ u v r1 r2 → detRow3 (addRow3 u v) r1 r2 ≡ detRow3 u r1 r2 +C detRow3 v r1 r2
  detRow3Add0 (row3 u0 u1 u2) (row3 v0 v1 v2) (row3 b0 b1 b2) (row3 c0 c1 c2) =
    solve 12
      (λ u0 u1 u2 v0 v1 v2 b0 b1 b2 c0 c1 c2 →
        ((((u0 :+ v0) :* ((b1 :* c2) :+ (:- (b2 :* c1))))
         :+ (:- ((u1 :+ v1) :* ((b0 :* c2) :+ (:- (b2 :* c0))))))
         :+ ((u2 :+ v2) :* ((b0 :* c1) :+ (:- (b1 :* c0)))))
        :=
        ((((u0 :* ((b1 :* c2) :+ (:- (b2 :* c1))))
          :+ (:- (u1 :* ((b0 :* c2) :+ (:- (b2 :* c0))))))
          :+ (u2 :* ((b0 :* c1) :+ (:- (b1 :* c0)))))
         :+
         (((v0 :* ((b1 :* c2) :+ (:- (b2 :* c1))))
          :+ (:- (v1 :* ((b0 :* c2) :+ (:- (b2 :* c0))))))
          :+ (v2 :* ((b0 :* c1) :+ (:- (b1 :* c0)))))))
      refl u0 u1 u2 v0 v1 v2 b0 b1 b2 c0 c1 c2

  detRow3Scale0 : ∀ s u r1 r2 → detRow3 (scaleRow3 s u) r1 r2 ≡ s *C detRow3 u r1 r2
  detRow3Scale0 s (row3 u0 u1 u2) (row3 b0 b1 b2) (row3 c0 c1 c2) =
    solve 10
      (λ s u0 u1 u2 b0 b1 b2 c0 c1 c2 →
        ((((s :* u0) :* ((b1 :* c2) :+ (:- (b2 :* c1))))
         :+ (:- ((s :* u1) :* ((b0 :* c2) :+ (:- (b2 :* c0))))))
         :+ ((s :* u2) :* ((b0 :* c1) :+ (:- (b1 :* c0)))))
        :=
        (s :* (((u0 :* ((b1 :* c2) :+ (:- (b2 :* c1))))
               :+ (:- (u1 :* ((b0 :* c2) :+ (:- (b2 :* c0))))))
               :+ (u2 :* ((b0 :* c1) :+ (:- (b1 :* c0)))))))
      refl s u0 u1 u2 b0 b1 b2 c0 c1 c2

  detRow3Add1 : ∀ r0 u v r2 → detRow3 r0 (addRow3 u v) r2 ≡ detRow3 r0 u r2 +C detRow3 r0 v r2
  detRow3Add1 (row3 a0 a1 a2) (row3 u0 u1 u2) (row3 v0 v1 v2) (row3 c0 c1 c2) =
    solve 12
      (λ a0 a1 a2 u0 u1 u2 v0 v1 v2 c0 c1 c2 →
        (((a0 :* (((u1 :+ v1) :* c2) :+ (:- ((u2 :+ v2) :* c1))))
         :+ (:- (a1 :* (((u0 :+ v0) :* c2) :+ (:- ((u2 :+ v2) :* c0))))))
         :+ (a2 :* (((u0 :+ v0) :* c1) :+ (:- ((u1 :+ v1) :* c0)))))
        :=
        ((((a0 :* ((u1 :* c2) :+ (:- (u2 :* c1))))
          :+ (:- (a1 :* ((u0 :* c2) :+ (:- (u2 :* c0))))))
          :+ (a2 :* ((u0 :* c1) :+ (:- (u1 :* c0)))))
         :+
         (((a0 :* ((v1 :* c2) :+ (:- (v2 :* c1))))
          :+ (:- (a1 :* ((v0 :* c2) :+ (:- (v2 :* c0))))))
          :+ (a2 :* ((v0 :* c1) :+ (:- (v1 :* c0)))))))
      refl a0 a1 a2 u0 u1 u2 v0 v1 v2 c0 c1 c2

  detRow3Scale1 : ∀ r0 s u r2 → detRow3 r0 (scaleRow3 s u) r2 ≡ s *C detRow3 r0 u r2
  detRow3Scale1 (row3 a0 a1 a2) s (row3 u0 u1 u2) (row3 c0 c1 c2) =
    solve 10
      (λ a0 a1 a2 s u0 u1 u2 c0 c1 c2 →
        (((a0 :* (((s :* u1) :* c2) :+ (:- ((s :* u2) :* c1))))
         :+ (:- (a1 :* (((s :* u0) :* c2) :+ (:- ((s :* u2) :* c0))))))
         :+ (a2 :* (((s :* u0) :* c1) :+ (:- ((s :* u1) :* c0)))))
        :=
        (s :* (((a0 :* ((u1 :* c2) :+ (:- (u2 :* c1))))
               :+ (:- (a1 :* ((u0 :* c2) :+ (:- (u2 :* c0))))))
               :+ (a2 :* ((u0 :* c1) :+ (:- (u1 :* c0)))))))
      refl a0 a1 a2 s u0 u1 u2 c0 c1 c2

  detRow3Add2 : ∀ r0 r1 u v → detRow3 r0 r1 (addRow3 u v) ≡ detRow3 r0 r1 u +C detRow3 r0 r1 v
  detRow3Add2 (row3 a0 a1 a2) (row3 b0 b1 b2) (row3 u0 u1 u2) (row3 v0 v1 v2) =
    solve 12
      (λ a0 a1 a2 b0 b1 b2 u0 u1 u2 v0 v1 v2 →
        (((a0 :* ((b1 :* (u2 :+ v2)) :+ (:- (b2 :* (u1 :+ v1)))))
         :+ (:- (a1 :* ((b0 :* (u2 :+ v2)) :+ (:- (b2 :* (u0 :+ v0)))))))
         :+ (a2 :* ((b0 :* (u1 :+ v1)) :+ (:- (b1 :* (u0 :+ v0))))))
        :=
        ((((a0 :* ((b1 :* u2) :+ (:- (b2 :* u1))))
          :+ (:- (a1 :* ((b0 :* u2) :+ (:- (b2 :* u0))))))
          :+ (a2 :* ((b0 :* u1) :+ (:- (b1 :* u0)))))
         :+
         (((a0 :* ((b1 :* v2) :+ (:- (b2 :* v1))))
          :+ (:- (a1 :* ((b0 :* v2) :+ (:- (b2 :* v0))))))
          :+ (a2 :* ((b0 :* v1) :+ (:- (b1 :* v0)))))))
      refl a0 a1 a2 b0 b1 b2 u0 u1 u2 v0 v1 v2

  detRow3Scale2 : ∀ r0 r1 s u → detRow3 r0 r1 (scaleRow3 s u) ≡ s *C detRow3 r0 r1 u
  detRow3Scale2 (row3 a0 a1 a2) (row3 b0 b1 b2) s (row3 u0 u1 u2) =
    solve 10
      (λ a0 a1 a2 b0 b1 b2 s u0 u1 u2 →
        (((a0 :* ((b1 :* (s :* u2)) :+ (:- (b2 :* (s :* u1)))))
         :+ (:- (a1 :* ((b0 :* (s :* u2)) :+ (:- (b2 :* (s :* u0)))))))
         :+ (a2 :* ((b0 :* (s :* u1)) :+ (:- (b1 :* (s :* u0))))))
        :=
        (s :* (((a0 :* ((b1 :* u2) :+ (:- (b2 :* u1))))
               :+ (:- (a1 :* ((b0 :* u2) :+ (:- (b2 :* u0))))))
               :+ (a2 :* ((b0 :* u1) :+ (:- (b1 :* u0)))))))
      refl a0 a1 a2 b0 b1 b2 s u0 u1 u2

  detRow3Lin0 : ∀ s0 s1 s2 u0 u1 u2 r1 r2 →
    detRow3 (linRow3 s0 s1 s2 u0 u1 u2) r1 r2
    ≡ ((s0 *C detRow3 u0 r1 r2) +C (s1 *C detRow3 u1 r1 r2)) +C (s2 *C detRow3 u2 r1 r2)
  detRow3Lin0 s0 s1 s2 u0 u1 u2 r1 r2 =
    trans (detRow3Add0 (addRow3 (scaleRow3 s0 u0) (scaleRow3 s1 u1)) (scaleRow3 s2 u2) r1 r2)
      (cong₂ _+C_
        (trans (detRow3Add0 (scaleRow3 s0 u0) (scaleRow3 s1 u1) r1 r2)
          (cong₂ _+C_ (detRow3Scale0 s0 u0 r1 r2) (detRow3Scale0 s1 u1 r1 r2)))
        (detRow3Scale0 s2 u2 r1 r2))

  detRow3Lin1 : ∀ r0 s0 s1 s2 u0 u1 u2 r2 →
    detRow3 r0 (linRow3 s0 s1 s2 u0 u1 u2) r2
    ≡ ((s0 *C detRow3 r0 u0 r2) +C (s1 *C detRow3 r0 u1 r2)) +C (s2 *C detRow3 r0 u2 r2)
  detRow3Lin1 r0 s0 s1 s2 u0 u1 u2 r2 =
    trans (detRow3Add1 r0 (addRow3 (scaleRow3 s0 u0) (scaleRow3 s1 u1)) (scaleRow3 s2 u2) r2)
      (cong₂ _+C_
        (trans (detRow3Add1 r0 (scaleRow3 s0 u0) (scaleRow3 s1 u1) r2)
          (cong₂ _+C_ (detRow3Scale1 r0 s0 u0 r2) (detRow3Scale1 r0 s1 u1 r2)))
        (detRow3Scale1 r0 s2 u2 r2))

  detRow3Lin2 : ∀ r0 r1 s0 s1 s2 u0 u1 u2 →
    detRow3 r0 r1 (linRow3 s0 s1 s2 u0 u1 u2)
    ≡ ((s0 *C detRow3 r0 r1 u0) +C (s1 *C detRow3 r0 r1 u1)) +C (s2 *C detRow3 r0 r1 u2)
  detRow3Lin2 r0 r1 s0 s1 s2 u0 u1 u2 =
    trans (detRow3Add2 r0 r1 (addRow3 (scaleRow3 s0 u0) (scaleRow3 s1 u1)) (scaleRow3 s2 u2))
      (cong₂ _+C_
        (trans (detRow3Add2 r0 r1 (scaleRow3 s0 u0) (scaleRow3 s1 u1))
          (cong₂ _+C_ (detRow3Scale2 r0 r1 s0 u0) (detRow3Scale2 r0 r1 s1 u1)))
        (detRow3Scale2 r0 r1 s2 u2))

  detRow3Alt01 : ∀ u w → detRow3 u u w ≡ zeroC
  detRow3Alt01 (row3 u0 u1 u2) (row3 w0 w1 w2) =
    solve 6
      (λ u0 u1 u2 w0 w1 w2 →
        (((u0 :* ((u1 :* w2) :+ (:- (u2 :* w1))))
         :+ (:- (u1 :* ((u0 :* w2) :+ (:- (u2 :* w0))))))
         :+ (u2 :* ((u0 :* w1) :+ (:- (u1 :* w0)))))
        := con (+ 0))
      refl u0 u1 u2 w0 w1 w2

  detRow3Alt02 : ∀ u w → detRow3 u w u ≡ zeroC
  detRow3Alt02 (row3 u0 u1 u2) (row3 w0 w1 w2) =
    solve 6
      (λ u0 u1 u2 w0 w1 w2 →
        (((u0 :* ((w1 :* u2) :+ (:- (w2 :* u1))))
         :+ (:- (u1 :* ((w0 :* u2) :+ (:- (w2 :* u0))))))
         :+ (u2 :* ((w0 :* u1) :+ (:- (w1 :* u0)))))
        := con (+ 0))
      refl u0 u1 u2 w0 w1 w2

  detRow3Alt12 : ∀ w u → detRow3 w u u ≡ zeroC
  detRow3Alt12 (row3 w0 w1 w2) (row3 u0 u1 u2) =
    solve 6
      (λ w0 w1 w2 u0 u1 u2 →
        (((w0 :* ((u1 :* u2) :+ (:- (u2 :* u1))))
         :+ (:- (w1 :* ((u0 :* u2) :+ (:- (u2 :* u0))))))
         :+ (w2 :* ((u0 :* u1) :+ (:- (u1 :* u0)))))
        := con (+ 0))
      refl w0 w1 w2 u0 u1 u2

  detRow3Swap01 : ∀ r0 r1 r2 → detRow3 r1 r0 r2 ≡ negC (detRow3 r0 r1 r2)
  detRow3Swap01 (row3 a0 a1 a2) (row3 b0 b1 b2) (row3 c0 c1 c2) =
    solve 9
      (λ a0 a1 a2 b0 b1 b2 c0 c1 c2 →
        (((b0 :* ((a1 :* c2) :+ (:- (a2 :* c1))))
         :+ (:- (b1 :* ((a0 :* c2) :+ (:- (a2 :* c0))))))
         :+ (b2 :* ((a0 :* c1) :+ (:- (a1 :* c0)))))
        :=
        (:- (((a0 :* ((b1 :* c2) :+ (:- (b2 :* c1))))
             :+ (:- (a1 :* ((b0 :* c2) :+ (:- (b2 :* c0))))))
             :+ (a2 :* ((b0 :* c1) :+ (:- (b1 :* c0)))))))
      refl a0 a1 a2 b0 b1 b2 c0 c1 c2

  detRow3Swap12 : ∀ r0 r1 r2 → detRow3 r0 r2 r1 ≡ negC (detRow3 r0 r1 r2)
  detRow3Swap12 (row3 a0 a1 a2) (row3 b0 b1 b2) (row3 c0 c1 c2) =
    solve 9
      (λ a0 a1 a2 b0 b1 b2 c0 c1 c2 →
        (((a0 :* ((c1 :* b2) :+ (:- (c2 :* b1))))
         :+ (:- (a1 :* ((c0 :* b2) :+ (:- (c2 :* b0))))))
         :+ (a2 :* ((c0 :* b1) :+ (:- (c1 :* b0)))))
        :=
        (:- (((a0 :* ((b1 :* c2) :+ (:- (b2 :* c1))))
             :+ (:- (a1 :* ((b0 :* c2) :+ (:- (b2 :* c0))))))
             :+ (a2 :* ((b0 :* c1) :+ (:- (b1 :* c0)))))))
      refl a0 a1 a2 b0 b1 b2 c0 c1 c2

  detRow3Swap02 : ∀ r0 r1 r2 → detRow3 r2 r1 r0 ≡ negC (detRow3 r0 r1 r2)
  detRow3Swap02 (row3 a0 a1 a2) (row3 b0 b1 b2) (row3 c0 c1 c2) =
    solve 9
      (λ a0 a1 a2 b0 b1 b2 c0 c1 c2 →
        (((c0 :* ((b1 :* a2) :+ (:- (b2 :* a1))))
         :+ (:- (c1 :* ((b0 :* a2) :+ (:- (b2 :* a0))))))
         :+ (c2 :* ((b0 :* a1) :+ (:- (b1 :* a0)))))
        :=
        (:- (((a0 :* ((b1 :* c2) :+ (:- (b2 :* c1))))
             :+ (:- (a1 :* ((b0 :* c2) :+ (:- (b2 :* c0))))))
             :+ (a2 :* ((b0 :* c1) :+ (:- (b1 :* c0)))))))
      refl a0 a1 a2 b0 b1 b2 c0 c1 c2

  detRow3Cyc1 : ∀ r0 r1 r2 → detRow3 r1 r2 r0 ≡ detRow3 r0 r1 r2
  detRow3Cyc1 (row3 a0 a1 a2) (row3 b0 b1 b2) (row3 c0 c1 c2) =
    solve 9
      (λ a0 a1 a2 b0 b1 b2 c0 c1 c2 →
        (((b0 :* ((c1 :* a2) :+ (:- (c2 :* a1))))
         :+ (:- (b1 :* ((c0 :* a2) :+ (:- (c2 :* a0))))))
         :+ (b2 :* ((c0 :* a1) :+ (:- (c1 :* a0)))))
        :=
        (((a0 :* ((b1 :* c2) :+ (:- (b2 :* c1))))
         :+ (:- (a1 :* ((b0 :* c2) :+ (:- (b2 :* c0))))))
         :+ (a2 :* ((b0 :* c1) :+ (:- (b1 :* c0))))))
      refl a0 a1 a2 b0 b1 b2 c0 c1 c2

  detRow3Cyc2 : ∀ r0 r1 r2 → detRow3 r2 r0 r1 ≡ detRow3 r0 r1 r2
  detRow3Cyc2 (row3 a0 a1 a2) (row3 b0 b1 b2) (row3 c0 c1 c2) =
    solve 9
      (λ a0 a1 a2 b0 b1 b2 c0 c1 c2 →
        (((c0 :* ((a1 :* b2) :+ (:- (a2 :* b1))))
         :+ (:- (c1 :* ((a0 :* b2) :+ (:- (a2 :* b0))))))
         :+ (c2 :* ((a0 :* b1) :+ (:- (a1 :* b0)))))
        :=
        (((a0 :* ((b1 :* c2) :+ (:- (b2 :* c1))))
         :+ (:- (a1 :* ((b0 :* c2) :+ (:- (b2 :* c0))))))
         :+ (a2 :* ((b0 :* c1) :+ (:- (b1 :* c0))))))
      refl a0 a1 a2 b0 b1 b2 c0 c1 c2

  detRow3Collect :
    ∀ a00 a01 a02 a10 a11 a12 a20 a21 a22 d →
    ((a00 *C (((a10 *C (((a20 *C zeroC) +C (a21 *C zeroC)) +C (a22 *C zeroC)))
             +C (a11 *C (((a20 *C zeroC) +C (a21 *C zeroC)) +C (a22 *C d))))
            +C (a12 *C (((a20 *C zeroC) +C (a21 *C negC d)) +C (a22 *C zeroC)))))
    +C (a01 *C (((a10 *C (((a20 *C zeroC) +C (a21 *C zeroC)) +C (a22 *C negC d)))
              +C (a11 *C (((a20 *C zeroC) +C (a21 *C zeroC)) +C (a22 *C zeroC))))
             +C (a12 *C (((a20 *C d) +C (a21 *C zeroC)) +C (a22 *C zeroC))))))
    +C (a02 *C (((a10 *C (((a20 *C zeroC) +C (a21 *C d)) +C (a22 *C zeroC)))
              +C (a11 *C (((a20 *C negC d) +C (a21 *C zeroC)) +C (a22 *C zeroC))))
             +C (a12 *C (((a20 *C zeroC) +C (a21 *C zeroC)) +C (a22 *C zeroC)))))
    ≡
    (((a00 *C ((a11 *C a22) -C (a12 *C a21)))
     -C (a01 *C ((a10 *C a22) -C (a12 *C a20))))
     +C (a02 *C ((a10 *C a21) -C (a11 *C a20)))) *C d
  detRow3Collect = solve 10
    (λ a00 a01 a02 a10 a11 a12 a20 a21 a22 d →
      ((a00 :* (((a10 :* (((a20 :* con (+ 0)) :+ (a21 :* con (+ 0))) :+ (a22 :* con (+ 0))))
               :+ (a11 :* (((a20 :* con (+ 0)) :+ (a21 :* con (+ 0))) :+ (a22 :* d))))
              :+ (a12 :* (((a20 :* con (+ 0)) :+ (a21 :* (:- d))) :+ (a22 :* con (+ 0))))))
      :+ (a01 :* (((a10 :* (((a20 :* con (+ 0)) :+ (a21 :* con (+ 0))) :+ (a22 :* (:- d))))
                :+ (a11 :* (((a20 :* con (+ 0)) :+ (a21 :* con (+ 0))) :+ (a22 :* con (+ 0)))))
               :+ (a12 :* (((a20 :* d) :+ (a21 :* con (+ 0))) :+ (a22 :* con (+ 0)))))))
      :+ (a02 :* (((a10 :* (((a20 :* con (+ 0)) :+ (a21 :* d)) :+ (a22 :* con (+ 0))))
                :+ (a11 :* (((a20 :* (:- d)) :+ (a21 :* con (+ 0))) :+ (a22 :* con (+ 0)))))
               :+ (a12 :* (((a20 :* con (+ 0)) :+ (a21 :* con (+ 0))) :+ (a22 :* con (+ 0))))))
      :=
      (((a00 :* ((a11 :* a22) :+ (:- (a12 :* a21))))
       :+ (:- (a01 :* ((a10 :* a22) :+ (:- (a12 :* a20))))))
       :+ (a02 :* ((a10 :* a21) :+ (:- (a11 :* a20))))) :* d)
    refl

  row0M3 row1M3 row2M3 : ConcreteMatrix3 → Row3
  row0M3 A = row3 (m00 A) (m01 A) (m02 A)
  row1M3 A = row3 (m10 A) (m11 A) (m12 A)
  row2M3 A = row3 (m20 A) (m21 A) (m22 A)

  detM3Transpose : ∀ a00 a01 a02 a10 a11 a12 a20 a21 a22 →
    detRow3 (row3 a00 a10 a20) (row3 a01 a11 a21) (row3 a02 a12 a22)
    ≡ detRow3 (row3 a00 a01 a02) (row3 a10 a11 a12) (row3 a20 a21 a22)
  detM3Transpose = solve 9
    (λ a00 a01 a02 a10 a11 a12 a20 a21 a22 →
      (((a00 :* ((a11 :* a22) :+ (:- (a21 :* a12))))
       :+ (:- (a10 :* ((a01 :* a22) :+ (:- (a21 :* a02))))))
       :+ (a20 :* ((a01 :* a12) :+ (:- (a11 :* a02)))))
      :=
      (((a00 :* ((a11 :* a22) :+ (:- (a12 :* a21))))
       :+ (:- (a01 :* ((a10 :* a22) :+ (:- (a12 :* a20))))))
       :+ (a02 :* ((a10 :* a21) :+ (:- (a11 :* a20))))))
    refl

  conjDetRaw : ∀ a00 a01 a02 a10 a11 a12 a20 a21 a22 →
    conjugateC (detRow3 (row3 a00 a01 a02) (row3 a10 a11 a12) (row3 a20 a21 a22))
    ≡ detRow3
        (row3 (conjugateC a00) (conjugateC a01) (conjugateC a02))
        (row3 (conjugateC a10) (conjugateC a11) (conjugateC a12))
        (row3 (conjugateC a20) (conjugateC a21) (conjugateC a22))
  conjDetRaw a00 a01 a02 a10 a11 a12 a20 a21 a22 =
    let
      c = conjugateC
      t0 = conjMul a00 ((a11 *C a22) -C (a12 *C a21))
      t1 = conjMul a01 ((a10 *C a22) -C (a12 *C a20))
      t2 = conjMul a02 ((a10 *C a21) -C (a11 *C a20))
      m0 = trans (conjAdd (a11 *C a22) (negC (a12 *C a21))) (cong₂ _+C_ (conjMul a11 a22) (trans (conjNeg (a12 *C a21)) (cong negC (conjMul a12 a21))))
      m1 = trans (conjAdd (a10 *C a22) (negC (a12 *C a20))) (cong₂ _+C_ (conjMul a10 a22) (trans (conjNeg (a12 *C a20)) (cong negC (conjMul a12 a20))))
      m2 = trans (conjAdd (a10 *C a21) (negC (a11 *C a20))) (cong₂ _+C_ (conjMul a10 a21) (trans (conjNeg (a11 *C a20)) (cong negC (conjMul a11 a20))))
    in
    trans (conjAdd _ _)
      (cong₂ _+C_
        (trans (conjAdd _ _)
          (cong₂ _+C_
            (trans t0 (cong (c a00 *C_) m0))
            (trans (conjNeg _) (cong negC (trans t1 (cong (c a01 *C_) m1))))))
        (trans t2 (cong (c a02 *C_) m2)))

detM3Identity : detM3 identityM3 ≡ oneC3
detM3Identity =
  solve 0
    ((((con (+ 1) :* ((con (+ 1) :* con (+ 1)) :+ (:- (con (+ 0) :* con (+ 0)))))
     :+ (:- (con (+ 0) :* ((con (+ 0) :* con (+ 1)) :+ (:- (con (+ 0) :* con (+ 0)))))))
     :+ (con (+ 0) :* ((con (+ 0) :* con (+ 0)) :+ (:- (con (+ 1) :* con (+ 0))))))
    := con (+ 1))
    refl

detM3Dagger : ∀ A → detM3 (daggerM3 A) ≡ conjugateC (detM3 A)
detM3Dagger A =
  trans
    (detM3Transpose
      (conjugateC (m00 A)) (conjugateC (m01 A)) (conjugateC (m02 A))
      (conjugateC (m10 A)) (conjugateC (m11 A)) (conjugateC (m12 A))
      (conjugateC (m20 A)) (conjugateC (m21 A)) (conjugateC (m22 A)))
    (sym (conjDetRaw (m00 A) (m01 A) (m02 A) (m10 A) (m11 A) (m12 A) (m20 A) (m21 A) (m22 A)))

detM3Mul : ∀ A B → detM3 (multiplyM3 A B) ≡ detM3 A *C detM3 B
detM3Mul A B =
  let
    b0 = row0M3 B
    b1 = row1M3 B
    b2 = row2M3 B
    r0 = linRow3 (m00 A) (m01 A) (m02 A) b0 b1 b2
    r1 = linRow3 (m10 A) (m11 A) (m12 A) b0 b1 b2
    r2 = linRow3 (m20 A) (m21 A) (m22 A) b0 b1 b2
    d = detRow3 b0 b1 b2
    expand2 : ∀ u v →
      detRow3 u v r2
      ≡ ((m20 A *C detRow3 u v b0) +C (m21 A *C detRow3 u v b1)) +C (m22 A *C detRow3 u v b2)
    expand2 u v = detRow3Lin2 u v (m20 A) (m21 A) (m22 A) b0 b1 b2
    expand12 : ∀ u →
      detRow3 u r1 r2
      ≡ ((m10 A *C detRow3 u b0 r2) +C (m11 A *C detRow3 u b1 r2)) +C (m12 A *C detRow3 u b2 r2)
    expand12 u = detRow3Lin1 u (m10 A) (m11 A) (m12 A) b0 b1 b2 r2
    step0 = detRow3Lin0 (m00 A) (m01 A) (m02 A) b0 b1 b2 r1 r2
    step1 =
      cong₂ _+C_
        (cong₂ _+C_
          (cong (m00 A *C_) (expand12 b0))
          (cong (m01 A *C_) (expand12 b1)))
        (cong (m02 A *C_) (expand12 b2))
    step2 =
      cong₂ _+C_
        (cong₂ _+C_
          (cong (m00 A *C_)
            (cong₂ _+C_
              (cong₂ _+C_
                (cong (m10 A *C_) (trans (expand2 b0 b0) (cong₂ _+C_ (cong₂ _+C_ (cong (m20 A *C_) (detRow3Alt01 b0 b0)) (cong (m21 A *C_) (detRow3Alt01 b0 b1))) (cong (m22 A *C_) (detRow3Alt01 b0 b2)))))
                (cong (m11 A *C_) (trans (expand2 b0 b1) (cong₂ _+C_ (cong₂ _+C_ (cong (m20 A *C_) (detRow3Alt02 b0 b1)) (cong (m21 A *C_) (detRow3Alt12 b0 b1))) (cong (m22 A *C_) refl)))))
              (cong (m12 A *C_) (trans (expand2 b0 b2) (cong₂ _+C_ (cong₂ _+C_ (cong (m20 A *C_) (detRow3Alt02 b0 b2)) (cong (m21 A *C_) (detRow3Swap12 b0 b1 b2))) (cong (m22 A *C_) (detRow3Alt12 b0 b2)))))))
          (cong (m01 A *C_)
            (cong₂ _+C_
              (cong₂ _+C_
                (cong (m10 A *C_) (trans (expand2 b1 b0) (cong₂ _+C_ (cong₂ _+C_ (cong (m20 A *C_) (detRow3Alt12 b1 b0)) (cong (m21 A *C_) (detRow3Alt02 b1 b0))) (cong (m22 A *C_) (detRow3Swap01 b0 b1 b2)))))
                (cong (m11 A *C_) (trans (expand2 b1 b1) (cong₂ _+C_ (cong₂ _+C_ (cong (m20 A *C_) (detRow3Alt01 b1 b0)) (cong (m21 A *C_) (detRow3Alt01 b1 b1))) (cong (m22 A *C_) (detRow3Alt01 b1 b2))))))
              (cong (m12 A *C_) (trans (expand2 b1 b2) (cong₂ _+C_ (cong₂ _+C_ (cong (m20 A *C_) (detRow3Cyc1 b0 b1 b2)) (cong (m21 A *C_) (detRow3Alt02 b1 b2))) (cong (m22 A *C_) (detRow3Alt12 b1 b2))))))))
        (cong (m02 A *C_)
          (cong₂ _+C_
            (cong₂ _+C_
              (cong (m10 A *C_) (trans (expand2 b2 b0) (cong₂ _+C_ (cong₂ _+C_ (cong (m20 A *C_) (detRow3Alt12 b2 b0)) (cong (m21 A *C_) (detRow3Cyc2 b0 b1 b2))) (cong (m22 A *C_) (detRow3Alt02 b2 b0)))))
              (cong (m11 A *C_) (trans (expand2 b2 b1) (cong₂ _+C_ (cong₂ _+C_ (cong (m20 A *C_) (detRow3Swap02 b0 b1 b2)) (cong (m21 A *C_) (detRow3Alt12 b2 b1))) (cong (m22 A *C_) (detRow3Alt02 b2 b1))))))
            (cong (m12 A *C_) (trans (expand2 b2 b2) (cong₂ _+C_ (cong₂ _+C_ (cong (m20 A *C_) (detRow3Alt01 b2 b0)) (cong (m21 A *C_) (detRow3Alt01 b2 b1))) (cong (m22 A *C_) (detRow3Alt01 b2 b2)))))))
  in
  trans step0 (trans step1 (trans step2 (detRow3Collect (m00 A) (m01 A) (m02 A) (m10 A) (m11 A) (m12 A) (m20 A) (m21 A) (m22 A) d)))

private
  conjZero : conjugateC zeroC ≡ zeroC
  conjZero = mkComplexEq refl negZeroR

  daggerIdentity3 : daggerM3 identityM3 ≡ identityM3
  daggerIdentity3 =
    matrix3Eq
      conjOne conjZero conjZero
      conjZero conjOne conjZero
      conjZero conjZero conjOne

identitySpecial3 : SUN.IsSpecialUnitary concreteMatrix3Operations identityM3
identitySpecial3 = record
  { unitaryLeft =
      trans (cong (λ X → multiplyM3 X identityM3) daggerIdentity3)
        (identityLeft3 identityM3)
  ; unitaryRight =
      trans (cong (multiplyM3 identityM3) daggerIdentity3)
        (identityLeft3 identityM3)
  ; specialDeterminant = record { determinantOne = detM3Identity }
  }

multiplySpecial3 : ∀ {A B} →
  SUN.IsSpecialUnitary concreteMatrix3Operations A →
  SUN.IsSpecialUnitary concreteMatrix3Operations B →
  SUN.IsSpecialUnitary concreteMatrix3Operations (multiplyM3 A B)
multiplySpecial3 {A} {B} sA sB = record
  { unitaryLeft =
      trans (cong (λ X → multiplyM3 X (multiplyM3 A B)) (daggerMul3 A B))
        (trans (multiplyAssociative3 (daggerM3 B) (daggerM3 A) (multiplyM3 A B))
          (trans (cong (multiplyM3 (daggerM3 B)) (sym (multiplyAssociative3 (daggerM3 A) A B)))
            (trans (cong (λ X → multiplyM3 (daggerM3 B) (multiplyM3 X B)) (SUN.IsSpecialUnitary.unitaryLeft sA))
              (trans (cong (multiplyM3 (daggerM3 B)) (identityLeft3 B))
                (SUN.IsSpecialUnitary.unitaryLeft sB)))))
  ; unitaryRight =
      trans (cong (multiplyM3 (multiplyM3 A B)) (daggerMul3 A B))
        (trans (multiplyAssociative3 A B (multiplyM3 (daggerM3 B) (daggerM3 A)))
          (trans (cong (multiplyM3 A) (sym (multiplyAssociative3 B (daggerM3 B) (daggerM3 A))))
            (trans (cong (λ X → multiplyM3 A (multiplyM3 X (daggerM3 A))) (SUN.IsSpecialUnitary.unitaryRight sB))
              (trans (cong (multiplyM3 A) (identityLeft3 (daggerM3 A)))
                (SUN.IsSpecialUnitary.unitaryRight sA)))))
  ; specialDeterminant = record
      { determinantOne =
          trans (detM3Mul A B)
            (trans (cong₂ _*C_
              (SUN.IsUnitDeterminant.determinantOne (SUN.IsSpecialUnitary.specialDeterminant sA))
              (SUN.IsUnitDeterminant.determinantOne (SUN.IsSpecialUnitary.specialDeterminant sB)))
              (*C-idL oneC3))
      }
  }

daggerSpecial3 : ∀ {A} →
  SUN.IsSpecialUnitary concreteMatrix3Operations A →
  SUN.IsSpecialUnitary concreteMatrix3Operations (daggerM3 A)
daggerSpecial3 {A} sA = record
  { unitaryLeft =
      trans (cong (λ X → multiplyM3 X (daggerM3 A)) (daggerInvolutive3 A))
        (SUN.IsSpecialUnitary.unitaryRight sA)
  ; unitaryRight =
      trans (cong (multiplyM3 (daggerM3 A)) (daggerInvolutive3 A))
        (SUN.IsSpecialUnitary.unitaryLeft sA)
  ; specialDeterminant = record
      { determinantOne =
          trans (detM3Dagger A)
            (trans (cong conjugateC
              (SUN.IsUnitDeterminant.determinantOne (SUN.IsSpecialUnitary.specialDeterminant sA)))
              conjOne)
      }
  }

concreteSU3MatrixTheory :
  SUN.CertifiedSUNMatrixTheory 3 ConcreteMatrix3 ComplexPair
concreteSU3MatrixTheory = record
  { operations = concreteMatrix3Operations
  ; multiplyAssociative = multiplyAssociative3
  ; identityLeft = identityLeft3
  ; identityRight = identityRight3
  ; daggerInvolutive = daggerInvolutive3
  ; identitySpecial = identitySpecial3
  ; multiplySpecial = multiplySpecial3
  ; daggerSpecial = daggerSpecial3
  }

concreteSU3Group : Core.Group (SUN.SUNMatrixElement concreteSU3MatrixTheory)
concreteSU3Group = SUN.sunMatrixGroup concreteSU3MatrixTheory

clayYangMillsPromotedRemainsFalse : clayYangMillsPromoted ≡ false
clayYangMillsPromotedRemainsFalse = clayYangMillsPromotedIsFalse

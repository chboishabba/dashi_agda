module DASHI.Mathematics.CrossPollination.LoewnerBishopDirectionalObserverExact where

-- JMD/DASHI: continuous extension of original directional observer.
-- Uses original Bishop real setoid and half coefficient, no comparison
-- decision on arbitrary constructive reals. The pair below is in
-- Eisenstein coefficients, NOT Cartesian complex coordinates.
-- Source-written, kernel pending.

open import Data.Product using (_×_; _,_; proj₁; proj₂)
import Real as R
import RealProperties as RP
import DASHI.Foundations.BishopConstructiveRealBridgeExact as B
import DASHI.Moonshine.AbelBishopLogQuadraticHalfCoefficientExact as Half

Coeff : Set
Coeff = B.Bishopℝ × B.Bishopℝ

infix 4 _≈_
_≈_ : Coeff → Coeff → Set
(a , b) ≈ (c , d) = R._≃_ a c × R._≃_ b d

scalar : B.Bishopℝ → B.Bishopℝ → B.Bishopℝ
scalar a b = R._*_ Half.bishopHalf
  (R._-_ (R._+_ a (R.∣ R._-_ a b ∣)) (R.∣ b ∣))

observe : Coeff → Coeff
observe (a , b) = scalar a b , scalar b a

anti : Coeff → Coeff
anti (a , b) = R.- a , R.- b

sub : Coeff → Coeff → Coeff
sub (a , b) (c , d) = R._-_ a c , R._-_ b d

scalarCong : ∀ {a a′ b b′} →
  R._≃_ a a′ → R._≃_ b b′ → R._≃_ (scalar a b) (scalar a′ b′)
scalarCong aa bb = RP.*-cong RP.≃-refl
  (RP.+-cong
    (RP.+-cong aa (RP.∣-∣-cong (RP.+-cong aa (RP.-‿cong bb))))
    (RP.-‿cong (RP.∣-∣-cong bb)))

observeCong : ∀ {x y} → x ≈ y → observe x ≈ observe y
observeCong (aa , bb) = scalarCong aa bb , scalarCong bb aa

antiDifferenceAbs : ∀ a b →
  R._≃_ (R.∣ R._-_ (R.- a) (R.- b) ∣) (R.∣ R._-_ a b ∣)
antiDifferenceAbs a b =
  RP.≃-trans
    (RP.∣-∣-cong
      (let open RP.ℝ-Solver in
       solve 2 (λ x y → (⊝ x) ⊖ (⊝ y) ⊜ ⊝ (x ⊖ y))
         RP.≃-refl a b))
    RP.∣-x∣≃∣x∣

scalarAntiNormalize : ∀ a b →
  R._≃_ (scalar (R.- a) (R.- b))
    (R._*_ Half.bishopHalf
      (R._-_ (R._+_ (R.- a) (R.∣ R._-_ a b ∣)) (R.∣ b ∣)))
scalarAntiNormalize a b = RP.*-cong RP.≃-refl
  (RP.+-cong
    (RP.+-cong RP.≃-refl (antiDifferenceAbs a b))
    (RP.-‿cong RP.∣-x∣≃∣x∣))

scalarReopen : ∀ a b →
  R._≃_ (R._-_ (scalar a b) (scalar (R.- a) (R.- b))) a
scalarReopen a b =
  RP.≃-trans
    (RP.+-cong RP.≃-refl (RP.-‿cong (scalarAntiNormalize a b)))
    (let open RP.ℝ-Solver in
     solve 3
       (λ x d e →
         (Κ Half.halfRational ⊗ ((x ⊕ d) ⊖ e))
         ⊖ (Κ Half.halfRational ⊗ (((⊝ x) ⊕ d) ⊖ e))
         ⊜ x)
       RP.≃-refl a (R.∣ R._-_ a b ∣) (R.∣ b ∣))

antipodalExact : ∀ x → sub (observe x) (observe (anti x)) ≈ x
antipodalExact (a , b) = scalarReopen a b , scalarReopen b a

-- Constructive recovery in the real setoid, not equality of Cauchy codes.
paired : Coeff → Coeff × Coeff
paired x = observe x , observe (anti x)

decode : Coeff × Coeff → Coeff
decode (c , d) = sub c d

decodeExact : ∀ x → decode (paired x) ≈ x
decodeExact = antipodalExact

pairSeparates : ∀ x y →
  observe x ≈ observe y → observe (anti x) ≈ observe (anti y) → x ≈ y
pairSeparates x y (a , b) (c , d) =
  RP.≃-trans (RP.≃-symm (proj₁ (decodeExact x)))
    (RP.≃-trans (RP.+-cong a (RP.-‿cong c)) (proj₁ (decodeExact y)))
  ,
  RP.≃-trans (RP.≃-symm (proj₂ (decodeExact x)))
    (RP.≃-trans (RP.+-cong b (RP.-‿cong d)) (proj₂ (decodeExact y)))

-- No claim yet that this coefficient pair has been transported through
-- the actual Cartesian complex Loewner chart. That requires the
-- original omega embedding, real-order parity and analytic inverse.

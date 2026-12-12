module DASHI.Geometry.SSP369CylinderIntegerScaleExact where

-- Cut78: input-derived positive common integer scale for the literal
-- Cut72 path-power table. No enumeration of the fine field to acquire D.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
import Data.Integer.Base as I
import Data.Integer.Properties as IP
import Data.Nat.Base as N
import Data.Nat.Properties as NP
import Data.Nat.Coprimality as C
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; _<_)
import Data.Rational.Base as Q
import Data.Rational.Properties as RP
import Data.Rational.Unnormalised.Base as U
import Data.Rational.Unnormalised.Properties as UP
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst; subst₂)
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
import DASHI.Foundations.RecursiveRadixHypervoxel as H
open import DASHI.Geometry.SSP369CylinderPathOperatorExact
open import DASHI.Geometry.SSP369CylinderMassExact
open import DASHI.Geometry.SSP369CylinderFactorContractionExact
open import DASHI.Geometry.SSP369CylinderSparseTableExact
open import DASHI.Geometry.SSP369CylinderObservationExact
open H using (Axis3; axis-low; axis-mid; axis-high; address-root; address-refine; block-cons; block-root)
open Inside
open Receipt

embed : ℤ → ℚ
embed z = Q.mkℚ z zero (C.sym (C.1-coprimeTo (I.∣ z ∣)))

-- Standard library rational normalization is the sole arithmetic
-- authority. In denominator-one coordinates these are integer laws.
embedAdd : ∀ z w → embed z + embed w ≡ embed (z I.+ w)
embedAdd z w = RP.toℚᵘ-injective
  (UP.≃-trans (RP.toℚᵘ-homo-+ (embed z) (embed w))
    (U.*≡* (cong (I._* (+ 1))
      (cong₂ I._+_ (IP.*-identityʳ z) (IP.*-identityʳ w)))))

embedMul : ∀ z w → embed z * embed w ≡ embed (z I.* w)
embedMul z w = RP.toℚᵘ-injective
  (UP.≃-trans (RP.toℚᵘ-homo-* (embed z) (embed w)) (U.*≡* refl))

embedNeg : ∀ z → neg (embed z) ≡ embed (I.- z)
embedNeg (+ zero) = refl
embedNeg (+ suc n) = refl
embedNeg -[1+ n ] = refl

Integral : ℚ → Set
Integral q = Σ ℤ (λ z → q ≡ embed z)

iZero : Integral 0ℚ
iZero = + 0 , refl

iOne : Integral 1ℚ
iOne = + 1 , refl

iAdd : ∀ {a b} → Integral a → Integral b → Integral (a + b)
iAdd (z , h) (w , k) = z I.+ w , trans (cong₂ _+_ h k) (embedAdd z w)

iMul : ∀ {a b} → Integral a → Integral b → Integral (a * b)
iMul (z , h) (w , k) = z I.* w , trans (cong₂ _*_ h k) (embedMul z w)

iNeg : ∀ {a} → Integral a → Integral (neg a)
iNeg (z , h) = I.- z , trans (cong neg h) (embedNeg z)

iSq : ∀ {a} → Integral a → Integral (sq a)
iSq h = iMul h h

iPower : ∀ {a} → Integral a → ∀ n → Integral (power a n)
iPower h zero = iOne
iPower h (suc n) = iMul (iPower h n) h

iTwo : Integral two
iTwo = iAdd iOne iOne

iThree : Integral three
iThree = iAdd iTwo iOne

iSix : Integral six
iSix = iAdd iThree iThree

den : ℚ → ℚ
den q = embed (Q.↧ q)

denInt : ∀ q → Integral (den q)
denInt q = Q.↧ q , refl

denPos : ∀ q → Q.Positive (den q)
denPos (Q.mkℚ z d c) = Q.pos

denClears : ∀ q → Integral (q * den q)
denClears (Q.mkℚ z d c) = z , RP.toℚᵘ-injective
  (UP.≃-trans (RP.toℚᵘ-homo-* (Q.mkℚ z d c) (den (Q.mkℚ z d c)))
    (U.*≡* (trans (IP.*-identityʳ (z I.* (+ suc d)))
      (cong (z I.*_) (cong +_ (sym (NP.*-identityʳ (suc d))))))))

record Clear {A : Set} (f : A → ℚ) : Set where
  constructor clearing
  field
    scale : ℚ
    scaleInt : Integral scale
    scalePos : Q.Positive scale
    cleared : ∀ p → Integral (f p * scale)
open Clear

unitClear : ∀ {A : Set} {f : A → ℚ} → (∀ p → Integral (f p)) → Clear f
unitClear h = clearing 1ℚ iOne Q.pos
  (λ p → subst Integral (sym (RP.*-identityʳ _)) (h p))

-- Product rather than LCM is sufficient; this is compact in the
-- bit length of the supplied list. No site enumeration.
axisClear : (u : Axis3 → ℚ) → Clear u
axisClear u = clearing (l * (m * h))
  (iMul (denInt (u axis-low)) (iMul (denInt (u axis-mid)) (denInt (u axis-high))))
  (RP.pos*pos⇒pos l {{denPos (u axis-low)}} (m * h)
    {{RP.pos*pos⇒pos m {{denPos (u axis-mid)}} h {{denPos (u axis-high)}}}})
  acquire
  where
  l = den (u axis-low)
  m = den (u axis-mid)
  h = den (u axis-high)
  acquire : ∀ a → Integral (u a * (l * (m * h)))
  acquire axis-low = subst Integral (RP.*-assoc (u axis-low) l (m * h))
    (iMul (denClears (u axis-low)) (iMul (denInt (u axis-mid)) (denInt (u axis-high))))
  acquire axis-mid = subst Integral
    (solve 4 (λ a b c d → (a :* c) :* (b :* d) := a :* (b :* (c :* d)))
      refl (u axis-mid) l m h)
    (iMul (denClears (u axis-mid)) (iMul (denInt (u axis-low)) (denInt (u axis-high))))
  acquire axis-high = subst Integral
    (solve 4 (λ a b c d → (a :* d) :* (b :* c) := a :* (b :* (c :* d)))
      refl (u axis-high) l m h)
    (iMul (denClears (u axis-high)) (iMul (denInt (u axis-low)) (denInt (u axis-mid))))

factorClear : ∀ {n} (f : Factors n) → Clear (factorField f)
factorClear unit = unitClear (λ { address-root → iOne })
factorClear (snoc f u) with factorClear f | axisClear u
... | F | Uc = clearing (scale F * scale Uc)
  (iMul (scaleInt F) (scaleInt Uc))
  (RP.pos*pos⇒pos (scale F) {{scalePos F}} (scale Uc) {{scalePos Uc}})
  (λ { (address-refine p (block-cons a block-root)) →
    subst Integral
      (solve 4 (λ x y z w → (x :* z) :* (y :* w) := (x :* y) :* (z :* w))
        refl (factorField f p) (u a) (scale F) (scale Uc))
      (iMul (cleared F p) (cleared Uc a)) })

listClear : ∀ {n} (fs : List (Factors n)) → Clear (fieldSum fs)
listClear [] = unitClear (λ _ → iZero)
listClear (f ∷ fs) with factorClear f | listClear fs
... | F | G = clearing (scale F * scale G)
  (iMul (scaleInt F) (scaleInt G))
  (RP.pos*pos⇒pos (scale F) {{scalePos F}} (scale G) {{scalePos G}})
  (λ p → subst Integral
    (solve 4 (λ x y a b → (x :* a) :* b :+ (y :* b) :* a := (x :+ y) :* (a :* b))
      refl (factorField f p) (fieldSum fs p) (scale F) (scale G))
    (iAdd (iMul (cleared F p) (scaleInt G)) (iMul (cleared G p) (scaleInt F))))

iSum : ∀ {A : Set} (f : A → ℚ) → (∀ a → Integral (f a)) →
  ∀ xs → Integral (sum f xs)
iSum f h [] = iZero
iSum f h (x ∷ xs) = iAdd (h x) (iSum f h xs)

iShift : ∀ {n} (f : Field n) → (∀ p → Integral (f p)) →
  ∀ p → Integral (shift f p)
iShift f h p = iAdd (iMul iThree (h p)) (iNeg
  (subst Integral (graphExact f p)
    (iSum (λ q → diff (f p) (f q)) (λ q → iAdd (h p) (iNeg (h q))) (neighbours p))))

iIterate : ∀ {n} t (f : Field n) → (∀ p → Integral (f p)) →
  ∀ p → Integral (iterate t f p)
iIterate zero f h p = h p
iIterate (suc t) f h p = iShift (iterate t f) (iIterate t f h) p

scaledEvolved : ∀ {n} t (f : Field n) (F : Clear f) p →
  Integral (iterate t f p * scale F)
scaledEvolved t f F p = subst Integral (iterateScale t f (scale F) p)
  (iIterate t (λ q → f q * scale F) (cleared F) p)

iCylinder : ∀ {n} (c : Cylinder n) (f : Field n) →
  (∀ p → Integral (f p)) → Integral (cylinderSum c f)
iCylinder (leaf p) f h = h p
iCylinder (free c) f h = iCylinder c _
  (λ p → iAdd (h (append p axis-low))
    (iAdd (h (append p axis-mid)) (h (append p axis-high))))

massScaled : ∀ {n} (c : Cylinder n) (f : Field n) D →
  mass c (λ p → f p * D) ≡ mass c f * sq D
massScaled c f D =
  trans (cylCong c _ _ (λ p →
    solve 2 (λ a b → (a :* b) :* (a :* b) := (a :* a) :* (b :* b)) refl (f p) D))
    (cylScale c (λ p → sq (f p)) (sq D))

massScale : ∀ {n} → List (Factors n) → ℚ
massScale fs = sq (scale (listClear fs))

massScalePos : ∀ {n} (fs : List (Factors n)) → Q.Positive (massScale fs)
massScalePos fs = RP.pos*pos⇒pos _ {{scalePos (listClear fs)}} _ {{scalePos (listClear fs)}}

-- The existing triangle is already multiplied by 6^(2n).
-- Thus only the square of the input scale is additionally required.
triangleIntegral : ∀ {n} (c : Cylinder n) t (fs : List (Factors n)) →
  Integral (triangle c t fs * massScale fs)
triangleIntegral {n} c t fs =
  subst Integral
    (trans (solve 3 (λ a b k → (a :* b) :* k := (a :* k) :* b)
      refl (mass c f) (sq D) (sq (power six n)))
      (cong (_* sq D) (sym (triangleExact c t fs))))
    (iMul (subst Integral (massScaled c f D)
      (iCylinder c _ (λ p → iSq (scaledEvolved t (fieldSum fs) F p))))
      (iSq (iPower iSix n)))
  where
  F = listClear fs
  D = scale F
  f = iterate t (fieldSum fs)

beforeIntegral : ∀ {n} (c : Cylinder n) t (fs : List (Factors (suc n))) a →
  Integral (before (childWeight c t fs) a * massScale fs)
beforeIntegral c t fs axis-low = subst Integral
  (sym (RP.*-zeroˡ (massScale fs))) iZero
beforeIntegral c t fs axis-mid = triangleIntegral (splitChild (free c) axis-low) t fs
beforeIntegral c t fs axis-high = subst Integral
  (sym (RP.*-distribʳ-+ (massScale fs) (childWeight c t fs axis-low) (childWeight c t fs axis-mid)))
  (iAdd (triangleIntegral (splitChild (free c) axis-low) t fs)
        (triangleIntegral (splitChild (free c) axis-mid) t fs))

offsetIntegral : ∀ {n} {c : Cylinder n} {p : Site n} (r : Route c p) t fs →
  Integral (routeOffset r t fs * massScale fs)
offsetIntegral (atLeaf p) t fs = subst Integral
  (sym (RP.*-zeroˡ (massScale fs))) iZero
offsetIntegral (through {c = c} a r) t fs =
  subst Integral
    (sym (RP.*-distribʳ-+ (massScale fs) (before (childWeight c t fs) a) (routeOffset r t fs)))
    (iAdd (beforeIntegral c t fs a) (offsetIntegral r t fs))

beforeNN : ∀ {n} (c : Cylinder n) t (fs : List (Factors (suc n))) a →
  0ℚ ≤ before (childWeight c t fs) a
beforeNN c t fs axis-low = RP.≤-refl
beforeNN c t fs axis-mid = childNN c t fs axis-low
beforeNN c t fs axis-high = RP.+-mono-≤ (childNN c t fs axis-low) (childNN c t fs axis-mid)

offsetNN : ∀ {n} {c : Cylinder n} {p : Site n} (r : Route c p) t fs →
  0ℚ ≤ routeOffset r t fs
offsetNN (atLeaf p) t fs = RP.≤-refl
offsetNN (through {c = c} a r) t fs = RP.+-mono-≤ (beforeNN c t fs a) (offsetNN r t fs)

embedLe : ∀ z w → embed z ≤ embed w → z I.≤ w
embedLe z w h = subst₂ I._≤_ (IP.*-identityʳ z) (IP.*-identityʳ w) (RP.drop-*≤* h)

embedLt : ∀ z w → embed z < embed w → z I.< w
embedLt z w h = subst₂ I._<_ (IP.*-identityʳ z) (IP.*-identityʳ w) (RP.drop-*<* h)

fromEmbedLe : ∀ z w → z I.≤ w → embed z ≤ embed w
fromEmbedLe z w h = Q.*≤* (subst₂ I._≤_ (sym (IP.*-identityʳ z)) (sym (IP.*-identityʳ w)) h)

fromEmbedLt : ∀ z w → z I.< w → embed z < embed w
fromEmbedLt z w h = Q.*<* (subst₂ I._<_ (sym (IP.*-identityʳ z)) (sym (IP.*-identityʳ w)) h)

naturalCount : ∀ {q} → Integral q → 0ℚ ≤ q → Σ Nat (λ n → q ≡ embed (+ n))
naturalCount (+ n , eq) h = n , eq
naturalCount (-[1+ n ] , eq) h with embedLe (+ 0) (-[1+ n ]) (subst (0ℚ ≤_) eq h)
... | ()

scaledNN : ∀ q s → 0ℚ ≤ q → Q.Positive s → 0ℚ ≤ q * s
scaledNN q s h pos = subst (_≤ (q * s)) (RP.*-zeroˡ s)
  (RP.*-monoʳ-≤-nonNeg s {{Q.nonNegative (RP.<⇒≤ (RP.positive⁻¹ s {{pos}}))}} h)

cylinderCount : ∀ {n} (c : Cylinder n) t (fs : List (Factors n)) →
  Σ Nat (λ N → triangle c t fs * massScale fs ≡ embed (+ N))
cylinderCount c t fs = naturalCount (triangleIntegral c t fs)
  (scaledNN _ _ (triangleNonneg c t fs) (massScalePos fs))

routeCount : ∀ {n} {c : Cylinder n} {p : Site n} (r : Route c p) t fs →
  Σ Nat (λ L → (0ℚ + routeOffset r t fs) * massScale fs ≡ embed (+ L))
routeCount r t fs = naturalCount
  (subst Integral (cong (_* massScale fs) (sym (RP.+-identityˡ (routeOffset r t fs))))
    (offsetIntegral r t fs))
  (scaledNN _ _ (RP.+-mono-≤ RP.≤-refl (offsetNN r t fs)) (massScalePos fs))

-- Native positive scaling of the actual half-open interval.
scaleInside : ∀ u lo w s → Q.Positive s → Inside u lo w → Inside (u * s) (lo * s) (w * s)
scaleInside u lo w s pos h = inside
  (RP.*-monoʳ-≤-nonNeg s {{Q.nonNegative (RP.<⇒≤ (RP.positive⁻¹ s {{pos}}))}} (lower h))
  (subst (u * s <_) (RP.*-distribʳ-+ s lo w)
    (RP.*-monoˡ-<-pos s {{pos}} (upper h)))

unscaleInside : ∀ u lo w s → Q.Positive s → Inside (u * s) (lo * s) (w * s) → Inside u lo w
unscaleInside u lo w s pos h = inside
  (RP.*-cancelʳ-≤-pos s {{pos}} (lower h))
  (RP.*-cancelʳ-<-nonNeg s {{Q.nonNegative (RP.<⇒≤ (RP.positive⁻¹ s {{pos}}))}}
    (subst (u * s <_) (sym (RP.*-distribʳ-+ s lo w)) (upper h)))

-- The ticket is formed by the same positive acquired scale, not by a
-- separate supplied probability table.
ticket : ∀ s → Q.Positive s → Nat → ℚ
ticket s pos u = embed (+ u) * (Q.1/ s) {{Q.>-nonZero (RP.positive⁻¹ s {{pos}})}}

ticketExact : ∀ s pos u → ticket s pos u * s ≡ embed (+ u)
ticketExact s pos u =
  trans (RP.*-assoc (embed (+ u)) _ s)
    (trans (cong (embed (+ u) *_) (RP.*-inverseˡ s {{Q.>-nonZero (RP.positive⁻¹ s {{pos}})}}))
      (RP.*-identityʳ (embed (+ u))))

natInside : ∀ u lo w → Set
natInside u lo w = (lo N.≤ u) × (u N.< (lo N.+ w))

toNatInside : ∀ u lo w → Inside (embed (+ u)) (embed (+ lo)) (embed (+ w)) → natInside u lo w
toNatInside u lo w h with embedLe (+ lo) (+ u) (lower h) |
  embedLt (+ u) (+ (lo N.+ w)) (subst (embed (+ u) <_) (embedAdd (+ lo) (+ w)) (upper h))
... | I.+≤+ l | I.+<+ k = l , k

fromNatInside : ∀ u lo w → natInside u lo w → Inside (embed (+ u)) (embed (+ lo)) (embed (+ w))
fromNatInside u lo w (l , k) = inside (fromEmbedLe (+ lo) (+ u) (I.+≤+ l))
  (subst (embed (+ u) <_) (sym (embedAdd (+ lo) (+ w))) (fromEmbedLt (+ u) (+ (lo N.+ w)) (I.+<+ k)))

-- Same native observer event on a natural ticket, with actual endpoint
-- equalities supplied by cylinderCount and routeCount above.
integerLeafSound : ∀ {n} (p : Site n) t (fs : List (Factors n)) u L W →
  (0ℚ + routeOffset (siteRoute p) t fs) * massScale fs ≡ embed (+ L) →
  triangle (leaf p) t fs * massScale fs ≡ embed (+ W) →
  Σ (Receipt (whole n) t fs (ticket (massScale fs) (massScalePos fs) u) 0ℚ)
    (λ h → (observe t fs (ticket (massScale fs) (massScalePos fs) u) ≡ just h) × (site h ≡ p)) →
  natInside u L W
integerLeafSound p t fs u L W l w h =
  toNatInside u L W
    (subst₂ (λ lo width → Inside (embed (+ u)) lo width) l w
      (subst (λ q → Inside q ((0ℚ + routeOffset (siteRoute p) t fs) * massScale fs)
        (triangle (leaf p) t fs * massScale fs))
        (ticketExact (massScale fs) (massScalePos fs) u)
        (scaleInside _ _ _ _ (massScalePos fs) (observeLeafSound p t fs _ h))))

integerLeafConverse : ∀ {n} (p : Site n) t (fs : List (Factors n)) u L W →
  (0ℚ + routeOffset (siteRoute p) t fs) * massScale fs ≡ embed (+ L) →
  triangle (leaf p) t fs * massScale fs ≡ embed (+ W) →
  natInside u L W →
  Σ (Receipt (whole n) t fs (ticket (massScale fs) (massScalePos fs) u) 0ℚ)
    (λ h → (observe t fs (ticket (massScale fs) (massScalePos fs) u) ≡ just h) × (site h ≡ p))
integerLeafConverse p t fs u L W l w h =
  observeLeafConverse p t fs _
    (unscaleInside _ _ _ _ (massScalePos fs)
      (subst (λ q → Inside q ((0ℚ + routeOffset (siteRoute p) t fs) * massScale fs)
        (triangle (leaf p) t fs * massScale fs))
        (sym (ticketExact (massScale fs) (massScalePos fs) u))
        (subst₂ (λ lo width → Inside (embed (+ u)) lo width) (sym l) (sym w)
          (fromNatInside u L W h))))


-- Bound the endpoint of every route, including empty intervals.
-- This does not use the existence of an admitted ticket.
childStopBound : ∀ {n} (c : Cylinder n) t (fs : List (Factors (suc n))) a lo →
  (lo + before (childWeight c t fs) a) + childWeight c t fs a ≤
  lo + triangle (free c) t fs
childStopBound c t fs axis-low lo = subst
  (_≤ (lo + triangle (free c) t fs)) (sym (lowStop (childWeight c t fs) lo))
  (RP.≤-trans (boundaryStep (childWeight c t fs) lo (childNN c t fs axis-mid))
    (parentBound c t fs lo))
childStopBound c t fs axis-mid lo = subst
  (_≤ (lo + triangle (free c) t fs)) (sym (midStop (childWeight c t fs) lo))
  (parentBound c t fs lo)
childStopBound c t fs axis-high lo = RP.≤-reflexive (highStop c t fs lo)

routeStopBound : ∀ {n} {c : Cylinder n} {p : Site n}
  (r : Route c p) t fs lo →
  (lo + routeOffset r t fs) + triangle (leaf p) t fs ≤ lo + triangle c t fs
routeStopBound (atLeaf p) t fs lo =
  RP.≤-reflexive (cong (_+ triangle (leaf p) t fs) (RP.+-identityʳ lo))
routeStopBound {p = p} (through {c = c} a r) t fs lo =
  subst (_≤ (lo + triangle (free c) t fs))
    (cong (_+ triangle (leaf p) t fs)
      (RP.+-assoc lo (before (childWeight c t fs) a) (routeOffset r t fs)))
    (RP.≤-trans (routeStopBound r t fs (lo + before (childWeight c t fs) a))
      (childStopBound c t fs a lo))

integerRootBound : ∀ {n} (p : Site n) t (fs : List (Factors n)) L W N₀ →
  (0ℚ + routeOffset (siteRoute p) t fs) * massScale fs ≡ embed (+ L) →
  triangle (leaf p) t fs * massScale fs ≡ embed (+ W) →
  triangle (whole n) t fs * massScale fs ≡ embed (+ N₀) →
  (L N.+ W) N.≤ N₀
integerRootBound {n} p t fs L W N₀ l w root = toNat
  (embedLe (+ (L N.+ W)) (+ N₀) bound)
  where
  toNat : (+ (L N.+ W)) I.≤ (+ N₀) → (L N.+ W) N.≤ N₀
  toNat (I.+≤+ h) = h
  s = massScale fs
  lo = 0ℚ + routeOffset (siteRoute p) t fs
  width = triangle (leaf p) t fs
  bound : embed (+ (L N.+ W)) ≤ embed (+ N₀)
  bound = subst₂ _≤_
    (trans (RP.*-distribʳ-+ s lo width)
      (trans (cong₂ _+_ l w) (embedAdd (+ L) (+ W))))
    (trans (cong (_* s) (RP.+-identityˡ (triangle (whole n) t fs))) root)
    (RP.*-monoʳ-≤-nonNeg s
      {{Q.nonNegative (RP.<⇒≤ (RP.positive⁻¹ s {{massScalePos fs}}))}}
      (routeStopBound (siteRoute p) t fs 0ℚ))

-- The exact selector consumed by the finite-law receiver: forget
-- the proof-carrying receipt only after running the original observer.
integerSite : ∀ {n} t (fs : List (Factors n)) u → Maybe (Site n)
integerSite t fs u with observe t fs (ticket (massScale fs) (massScalePos fs) u)
... | nothing = nothing
... | just h = just (site h)

justSiteInjective : ∀ {n} {p q : Site n} → just p ≡ just q → p ≡ q
justSiteInjective refl = refl

integerSiteSound : ∀ {n} (p : Site n) t (fs : List (Factors n)) u L W →
  (0ℚ + routeOffset (siteRoute p) t fs) * massScale fs ≡ embed (+ L) →
  triangle (leaf p) t fs * massScale fs ≡ embed (+ W) →
  integerSite t fs u ≡ just p → natInside u L W
integerSiteSound p t fs u L W l w h with
  observe t fs (ticket (massScale fs) (massScalePos fs) u) in eq
... | nothing = impossible h
  where
  impossible : nothing ≡ just p → natInside u L W
  impossible ()
... | just r =
  integerLeafSound p t fs u L W l w (r , (eq , justSiteInjective h))

integerSiteConverse : ∀ {n} (p : Site n) t (fs : List (Factors n)) u L W →
  (0ℚ + routeOffset (siteRoute p) t fs) * massScale fs ≡ embed (+ L) →
  triangle (leaf p) t fs * massScale fs ≡ embed (+ W) →
  natInside u L W → integerSite t fs u ≡ just p
integerSiteConverse p t fs u L W l w h with integerLeafConverse p t fs u L W l w h
... | r , (eq , sp) rewrite eq = cong just sp

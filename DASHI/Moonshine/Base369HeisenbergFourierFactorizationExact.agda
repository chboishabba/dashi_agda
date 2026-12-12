module DASHI.Moonshine.Base369HeisenbergFourierFactorizationExact where

-- Original X6 and cocycle; classical finite Heisenberg Fourier, Terras/Serre.
-- Johl Brown / DASHI, ChatGPT-assisted, 2026-12-12.
-- Pointwise chart and finite row factorization, not a new carrier or full
-- Monster identification. Kernel acceptance remains a separate gate.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
open import DASHI.Algebra.Trit using (Trit; neg; zer; pos)
import DASHI.Moonshine.Monster3BFiniteHeisenbergGeneratorsExact as G
import DASHI.Moonshine.Monster3BFiniteHeisenbergCentralExtensionExact as H
import DASHI.Moonshine.Monster3BF3AlgebraExact as F3
import DASHI.Moonshine.Monster3BFiniteHeisenbergInverseExact as Inv
import DASHI.Moonshine.Monster3BFiniteSchrodingerHeisenbergActionExact as A
import DASHI.Moonshine.Monster3BFiniteSchrodingerArbitraryWeylExact as W
import DASHI.Moonshine.Monster3BFiniteSchrodingerFunctionModuleExact as S
import DASHI.Moonshine.C3CyclotomicAmplitudeAlgebraExact as C

addSub3 : (y x : Trit) → G._+3_ (G._+3_ y (G.negate3 x)) x ≡ y
addSub3 neg neg = refl
addSub3 neg zer = refl
addSub3 neg pos = refl
addSub3 zer neg = refl
addSub3 zer zer = refl
addSub3 zer pos = refl
addSub3 pos neg = refl
addSub3 pos zer = refl
addSub3 pos pos = refl

subAdd3 : (y x : Trit) → G._+3_ (G._+3_ y x) (G.negate3 x) ≡ y
subAdd3 neg neg = refl
subAdd3 neg zer = refl
subAdd3 neg pos = refl
subAdd3 zer neg = refl
subAdd3 zer zer = refl
subAdd3 zer pos = refl
subAdd3 pos neg = refl
subAdd3 pos zer = refl
subAdd3 pos pos = refl

subLeft3 : (y x : Trit) → G._+3_ (G._+3_ y x) (G.negate3 y) ≡ x
subLeft3 neg neg = refl
subLeft3 neg zer = refl
subLeft3 neg pos = refl
subLeft3 zer neg = refl
subLeft3 zer zer = refl
subLeft3 zer pos = refl
subLeft3 pos neg = refl
subLeft3 pos zer = refl
subLeft3 pos pos = refl

addSub : (y x : G.X6) → H.addX6 (H.addX6 y (H.negX6 x)) x ≡ y
addSub (G.x6 y0 y1 y2 y3 y4 y5) (G.x6 x0 x1 x2 x3 x4 x5)
  rewrite addSub3 y0 x0 | addSub3 y1 x1 | addSub3 y2 x2 | addSub3 y3 x3 | addSub3 y4 x4 | addSub3 y5 x5 = refl

subAdd : (y x : G.X6) → H.addX6 (H.addX6 y x) (H.negX6 x) ≡ y
subAdd (G.x6 y0 y1 y2 y3 y4 y5) (G.x6 x0 x1 x2 x3 x4 x5)
  rewrite subAdd3 y0 x0 | subAdd3 y1 x1 | subAdd3 y2 x2 | subAdd3 y3 x3 | subAdd3 y4 x4 | subAdd3 y5 x5 = refl

subLeft : (y x : G.X6) → H.addX6 (H.addX6 y x) (H.negX6 y) ≡ x
subLeft (G.x6 y0 y1 y2 y3 y4 y5) (G.x6 x0 x1 x2 x3 x4 x5)
  rewrite subLeft3 y0 x0 | subLeft3 y1 x1 | subLeft3 y2 x2 | subLeft3 y3 x3 | subLeft3 y4 x4 | subLeft3 y5 x5 = refl

data Sector : Set where
  plus minus : Sector

signed : Sector → Trit → Trit
signed plus t = t
signed minus t = G.negate3 t

signedX : Sector → G.X6 → G.X6
signedX plus x = x
signedX minus x = H.negX6 x

negTwice3 : (t : Trit) → G.negate3 (G.negate3 t) ≡ t
negTwice3 neg = refl
negTwice3 zer = refl
negTwice3 pos = refl

signedTwice : (s : Sector) (x : G.X6) → signedX s (signedX s x) ≡ x
signedTwice plus x = refl
signedTwice minus (G.x6 a b c d e f)
  rewrite negTwice3 a | negTwice3 b | negTwice3 c
        | negTwice3 d | negTwice3 e | negTwice3 f = refl

record Pair : Set where
  constructor pair
  field left right : G.X6

pack : Sector → Pair → Pair
pack s (pair y x) = pair (H.addX6 y (H.negX6 x)) (signedX s x)

unpack : Sector → Pair → Pair
unpack s (pair a k) = pair (H.addX6 a (signedX s k)) (signedX s k)

unpackPack : (s : Sector) (p : Pair) → unpack s (pack s p) ≡ p
unpackPack s (pair y x)
  rewrite signedTwice s x | addSub y x = refl

packUnpack : (s : Sector) (p : Pair) → pack s (unpack s p) ≡ p
packUnpack s (pair a k)
  rewrite subAdd a (signedX s k) | signedTwice s k = refl

-- On the actual group coordinate (a,b,c), output y=a+x reads input x.
actionAtTranslatedPoint : (a b x : G.X6) (c : Trit) →
  A.actionExponent (H.heisenberg6 (H.symplectic12 a b) c) (H.addX6 a x)
  ≡ G._+3_ c (H.dot6 b x)
actionAtTranslatedPoint a b x c rewrite subLeft a x = refl

phaseSplit : (s : Sector) (b x : G.X6) (c : Trit) →
  signed s (G._+3_ c (H.dot6 b x))
  ≡ G._+3_ (H.dot6 b (signedX s x)) (signed s c)
phaseSplit plus b x c = F3.plusComm c (H.dot6 b x)
phaseSplit minus b x c
  rewrite F3.negateAdd c (H.dot6 b x) | Inv.dotNegRight b x =
  F3.plusComm (G.negate3 c) (G.negate3 (H.dot6 b x))

Term : Set
Term = G.X6 → G.X6 → Trit → C.Cyclotomic3

weighted : Sector → Term → G.X6 → G.X6 → G.X6 → Trit → C.Cyclotomic3
weighted s f a b x c =
  C.multiply (S.phase (signed s (G._+3_ c (H.dot6 b x)))) (f a b c)

centralTerm : Sector → Term → G.X6 → G.X6 → Trit → C.Cyclotomic3
centralTerm s f a b c = C.multiply (S.phase (signed s c)) (f a b c)

centralRow : Sector → Term → G.X6 → G.X6 → C.Cyclotomic3
centralRow s f a b =
  S.addC3 (S.addC3 (centralTerm s f a b zer) (centralTerm s f a b pos))
    (centralTerm s f a b neg)

modulation : Sector → G.X6 → G.X6 → C.Cyclotomic3
modulation s b x = S.phase (H.dot6 b (signedX s x))

termFactor : (s : Sector) (f : Term) (a b x : G.X6) (c : Trit) →
  weighted s f a b x c ≡ C.multiply (modulation s b x) (centralTerm s f a b c)
termFactor s f a b x c =
  trans (cong (λ e → C.multiply (S.phase e) (f a b c)) (phaseSplit s b x c))
    (trans (cong (λ z → C.multiply z (f a b c))
      (A.phaseProduct (H.dot6 b (signedX s x)) (signed s c)))
      (sym (W.multiplyAssociative (modulation s b x) (S.phase (signed s c)) (f a b c))))

directRow : Sector → Term → G.X6 → G.X6 → G.X6 → C.Cyclotomic3
directRow s f a b x =
  S.addC3 (S.addC3 (weighted s f a b x zer) (weighted s f a b x pos))
    (weighted s f a b x neg)

rowFactor : (s : Sector) (f : Term) (a b x : G.X6) →
  directRow s f a b x ≡ C.multiply (modulation s b x) (centralRow s f a b)
rowFactor s f a b x
  rewrite termFactor s f a b x zer | termFactor s f a b x pos
        | termFactor s f a b x neg
        | A.multiplyDistributesAdd (modulation s b x)
            (S.addC3 (centralTerm s f a b zer) (centralTerm s f a b pos))
            (centralTerm s f a b neg)
        | A.multiplyDistributesAdd (modulation s b x)
            (centralTerm s f a b zer) (centralTerm s f a b pos) = refl

-- Arbitrary enumerated modulation list: no assumed finite-sum interchange.
directRows : Sector → Term → G.X6 → G.X6 → List G.X6 → C.Cyclotomic3
directRows s f a x [] = C.zero
directRows s f a x (b ∷ bs) = S.addC3 (directRow s f a b x) (directRows s f a x bs)

factoredRows : Sector → Term → G.X6 → G.X6 → List G.X6 → C.Cyclotomic3
factoredRows s f a x [] = C.zero
factoredRows s f a x (b ∷ bs) =
  S.addC3 (C.multiply (modulation s b x) (centralRow s f a b))
    (factoredRows s f a x bs)

rowsFactor : (s : Sector) (f : Term) (a x : G.X6) (bs : List G.X6) →
  directRows s f a x bs ≡ factoredRows s f a x bs
rowsFactor s f a x [] = refl
rowsFactor s f a x (b ∷ bs)
  rewrite rowFactor s f a b x | rowsFactor s f a x bs = refl

matrixBlockFactor : (s : Sector) (f : Term) (y x : G.X6) (bs : List G.X6) →
  directRows s f (H.addX6 y (H.negX6 x)) x bs ≡
  factoredRows s f (H.addX6 y (H.negX6 x)) x bs
matrixBlockFactor s f y x bs = rowsFactor s f (H.addX6 y (H.negX6 x)) x bs

module DASHI.Programmes.RTXVirtualRadixGeometryExact where

-- DASHI / Johl Brown: reuse the rank-indexed hypervoxel address and finite
-- visibility reducer. These proofs are for closed axis intervals, grouped
-- ordered hits and the declared RGB-only error envelope. They are not a
-- proof of floating GPU arithmetic or arbitrary simplified mesh proxies.
open import DASHI.Core.Prelude
open import DASHI.Foundations.RecursiveRadixHypervoxel
  using (Axis3; axis-low; axis-mid; axis-high; AxisBlock; block-root;
         block-cons; TernaryAddress; address-refine; coarsen; fineBlock;
         coarsenAfterRefine; fineBlockAfterRefine)
open import DASHI.Programmes.RTXFiniteVisibilityFrontierExact
  using (Hit; choose; best; append; bestAppend; chooseIdem; rightMiss)
open import Agda.Builtin.Maybe using (nothing)

record Cuts : Set where
  constructor cuts
  field
    lo c1 c2 hi : Nat
    lo≤c1 : lo ≤ c1
    c1≤c2 : c1 ≤ c2
    c2≤hi : c2 ≤ hi
open Cuts public

WithinParent : Cuts → Nat → Set
WithinParent c x = (lo c ≤ x) × (x ≤ hi c)

WithinChild : Cuts → Axis3 → Nat → Set
WithinChild c axis-low x = (lo c ≤ x) × (x ≤ c1 c)
WithinChild c axis-mid x = (c1 c ≤ x) × (x ≤ c2 c)
WithinChild c axis-high x = (c2 c ≤ x) × (x ≤ hi c)

-- Closed children cover the parent; equality on a shared face is allowed.
axisCover : ∀ c x → WithinParent c x → Σ Axis3 (λ a → WithinChild c a x)
axisCover c x (l , h) with ≤-total x (c1 c)
... | inj₁ p = axis-low , (l , p)
... | inj₂ p with ≤-total x (c2 c)
...   | inj₁ q = axis-mid , (p , q)
...   | inj₂ q = axis-high , (q , h)

axisContained : ∀ c a x → WithinChild c a x → WithinParent c x
axisContained c axis-low x (l , h) =
  l , ≤-trans h (≤-trans (c1≤c2 c) (c2≤hi c))
axisContained c axis-mid x (l , h) =
  ≤-trans (lo≤c1 c) l , ≤-trans h (c2≤hi c)
axisContained c axis-high x (l , h) =
  ≤-trans (≤-trans (lo≤c1 c) (c1≤c2 c)) l , h

record Cube (cx cy cz : Cuts) (x y z : Nat) : Set where
  constructor cube
  field
    ax ay az : Axis3
    inX : WithinChild cx ax x
    inY : WithinChild cy ay y
    inZ : WithinChild cz az z
open Cube public

cubeCover : ∀ cx cy cz x y z →
  WithinParent cx x → WithinParent cy y → WithinParent cz z →
  Cube cx cy cz x y z
cubeCover cx cy cz x y z px py pz
  with axisCover cx x px | axisCover cy y py | axisCover cz z pz
... | (a , p) | (b , q) | (c , r) = cube a b c p q r

cubeBlock : ∀ {cx cy cz x y z} → Cube cx cy cz x y z → AxisBlock 3
cubeBlock w = block-cons (ax w) (block-cons (ay w) (block-cons (az w) block-root))

-- The same grammar node at two distinct prefixes is not the same placement.
placeChild : ∀ {depth cx cy cz x y z} →
  TernaryAddress 3 depth → Cube cx cy cz x y z → TernaryAddress 3 (suc depth)
placeChild parent w = address-refine parent (cubeBlock w)

placeParent : ∀ {depth cx cy cz x y z}
  (p : TernaryAddress 3 depth) (w : Cube cx cy cz x y z) →
  coarsen (placeChild p w) ≡ p
placeParent p w = coarsenAfterRefine p (cubeBlock w)

placeSuffix : ∀ {depth cx cy cz x y z}
  (p : TernaryAddress 3 depth) (w : Cube cx cy cz x y z) →
  fineBlock (placeChild p w) ≡ cubeBlock w
placeSuffix p w = fineBlockAfterRefine p (cubeBlock w)

-- Grouping actual fine hits into any hierarchy does not change the nearest
-- rank. A 27-child branch is a fold of join; rank includes stable tie order.
data Cluster : Set where
  terminal : Hit → Cluster
  join : Cluster → Cluster → Cluster

flatten : Cluster → List Hit
flatten (terminal h) = h ∷ []
flatten (join l r) = append (flatten l) (flatten r)

acquire : Cluster → Hit
acquire (terminal h) = h
acquire (join l r) = choose (acquire l) (acquire r)

groupedExact : ∀ c → best (flatten c) ≡ acquire c
groupedExact (terminal h) = rightMiss h
groupedExact (join l r) =
  trans (bestAppend (flatten l) (flatten r))
        (cong₂ choose (groupedExact l) (groupedExact r))

-- Equal observations can collapse without acquiring the rest of a fibre.
data Homogeneous (h : Hit) : Cluster → Set where
  same : Homogeneous h (terminal h)
  siblings : ∀ {l r} → Homogeneous h l → Homogeneous h r → Homogeneous h (join l r)

collapse : ∀ {h c} → Homogeneous h c → acquire c ≡ h
collapse same = refl
collapse {h} (siblings l r) =
  trans (cong₂ choose (collapse l) (collapse r)) (chooseIdem h)

collapseFine : ∀ {h c} → Homogeneous h c → best (flatten c) ≡ h
collapseFine {c = c} proof = trans (groupedExact c) (collapse proof)

-- Integer pointwise RGB bound. A palette contains every possible winner
-- (including background unless coverage has been admitted). If both endpoint
-- inequalities hold, every actual channel is within the stated radius.
record Band : Set where
  constructor band
  field
    low high : Nat
open Band public

InBand : Band → Nat → Set
InBand b x = (low b ≤ x) × (x ≤ high b)

Admits : Band → Nat → Nat → Set
Admits b centre epsilon =
  (high b ≤ centre + epsilon) × (centre ≤ low b + epsilon)

WithinError : Nat → Nat → Nat → Set
WithinError epsilon centre x =
  (x ≤ centre + epsilon) × (centre ≤ x + epsilon)

paletteSound : ∀ b centre epsilon x →
  InBand b x → Admits b centre epsilon → WithinError epsilon centre x
paletteSound b centre epsilon x (l , h) (upper , lower) =
  ≤-trans h upper , ≤-trans lower (+-monoˡ-≤ epsilon l)

RGBWithin : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Set
RGBWithin e r g b x y z =
  WithinError e r x × (WithinError e g y × WithinError e b z)

rgbPaletteSound : ∀ br bg bb e r g b x y z →
  InBand br x → InBand bg y → InBand bb z →
  Admits br r e → Admits bg g e → Admits bb b e →
  RGBWithin e r g b x y z
rgbPaletteSound br bg bb e r g b x y z px py pz ar ag ab =
  paletteSound br r e x px ar ,
  (paletteSound bg g e y py ag , paletteSound bb b e z pz ab)

-- Unknown is not a hit or a miss. A partial budget cannot manufacture one.
data Acquisition : Set where
  unresolved : Acquisition
  admitted : Hit → Acquisition

retain : Acquisition → Acquisition → Acquisition
retain unresolved next = next
retain (admitted h) next = admitted h

knownRetains : ∀ h next → retain (admitted h) next ≡ admitted h
knownRetains h next = refl

resumeUnknown : ∀ next → retain unresolved next ≡ next
resumeUnknown next = refl

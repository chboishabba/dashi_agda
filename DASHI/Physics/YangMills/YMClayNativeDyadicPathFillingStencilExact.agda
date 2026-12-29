{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.YMClayNativeDyadicPathFillingStencilExact where

-- Finite local stencil of the actual 2^4 dyadic path homotopy.
-- Each fine positive edge is compared to the path through its coarse
-- roots. The adjacent positive-path exchanges are literal plaquettes.
-- The analytic transport and coercivity argument is in the companion
-- source note. This file computes the finite incidence constants;
-- it does not assert a continuum physical gap.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

infixr 5 _++_
_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

map : ∀ {A B : Set} → (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs

concatMap : ∀ {A B : Set} → (A → List B) → List A → List B
concatMap f [] = []
concatMap f (x ∷ xs) = f x ++ concatMap f xs

eqNat : Nat → Nat → Bool
eqNat zero zero = true
eqNat zero (suc b) = false
eqNat (suc a) zero = false
eqNat (suc a) (suc b) = eqNat a b

less : Nat → Nat → Bool
less zero zero = false
less zero (suc b) = true
less (suc a) zero = false
less (suc a) (suc b) = less a b

and : Bool → Bool → Bool
and true b = b
and false b = false

eqList : List Nat → List Nat → Bool
eqList [] [] = true
eqList [] (_ ∷ _) = false
eqList (_ ∷ _) [] = false
eqList (a ∷ as) (b ∷ bs) = and (eqNat a b) (eqList as bs)

len : ∀ {A : Set} → List A → Nat
len [] = zero
len (_ ∷ xs) = suc (len xs)

all : ∀ {A : Set} → (A → Bool) → List A → Bool
all f [] = true
all f (x ∷ xs) = and (f x) (all f xs)

max : Nat → Nat → Nat
max a b with less a b
... | true = b
... | false = a

maximum : List Nat → Nat
maximum [] = zero
maximum (x ∷ xs) = max x (maximum xs)

bits : Nat → List (List Nat)
bits zero = [] ∷ []
bits (suc n) = map (λ xs → 0 ∷ xs) (bits n) ++
               map (λ xs → 1 ∷ xs) (bits n)

axes : List Nat
axes = 0 ∷ 1 ∷ 2 ∷ 3 ∷ []

offsets : List (List Nat)
offsets = bits 4

origin : List Nat
origin = 0 ∷ 0 ∷ 0 ∷ 0 ∷ []

step : List Nat → Nat → List Nat
step [] axis = []
step (x ∷ xs) zero = suc x ∷ xs
step (x ∷ xs) (suc axis) = x ∷ step xs axis

toggle : List Nat → Nat → List Nat
toggle [] axis = []
toggle (zero ∷ xs) zero = 1 ∷ xs
toggle (suc x ∷ xs) zero = 0 ∷ xs
toggle (x ∷ xs) (suc axis) = x ∷ toggle xs axis

oddAt : List Nat → Nat → Bool
oddAt [] axis = false
oddAt (zero ∷ xs) zero = false
oddAt (suc x ∷ xs) zero = true
oddAt (x ∷ xs) (suc axis) = oddAt xs axis

path : Nat → List Nat → List Nat
path i [] = []
path i (zero ∷ xs) = path (suc i) xs
path i (suc x ∷ xs) = i ∷ path (suc i) xs

source : List Nat → Nat → List Nat
source x i = path zero x ++ (i ∷ [])

target : List Nat → Nat → List Nat
target x i with oddAt x i
... | true = i ∷ i ∷ path zero (toggle x i)
... | false = path zero (toggle x i)

record Face : Set where
  constructor face
  field
    base : List Nat
    low high : Nat
open Face

swapFace : List Nat → Nat → Nat → Face
swapFace z i j with less i j
... | true = face z i j
... | false = face z j i

sameFace : Face → Face → Bool
sameFace (face x i j) (face y k l) =
  and (eqList x y) (and (eqNat i k) (eqNat j l))

record Bring : Set where
  constructor brought
  field
    rest : List Nat
    swaps : List Face
open Bring

-- Bring the first occurrence of axis a to the front. Recurse on
-- the suffix, then exchange the adjacent distinct axes at this base.
bring : Nat → List Nat → List Nat → Maybe Bring
bring a z [] = nothing
bring a z (i ∷ is) with eqNat a i
... | true = just (brought is [])
... | false with bring a (step z i) is
...   | nothing = nothing
...   | just (brought tail events) =
  just (brought (i ∷ tail) (events ++ (swapFace z i a ∷ [])))

fill : List Nat → List Nat → List Nat → Maybe (List Face)
fill z [] [] = just []
fill z (_ ∷ _) [] = nothing
fill z word (a ∷ as) with bring a z word
... | nothing = nothing
... | just (brought tail events) with fill (step z a) tail as
...   | nothing = nothing
...   | just remaining = just (events ++ remaining)

stencil : List Nat → Nat → Maybe (List Face)
stencil x i = fill origin (source x i) (target x i)

rows : List (Maybe (List Face))
rows = concatMap (λ x → map (stencil x) axes) offsets

successful : Maybe (List Face) → Bool
successful nothing = false
successful (just _) = true

events : Maybe (List Face) → List Face
events nothing = []
events (just xs) = xs

allEvents : List Face
allEvents = concatMap events rows

within : Nat → Bool
within n = less n 2

anchorInBlock : Face → Bool
anchorInBlock f = and (eqNat (len (base f)) 4) (all within (base f))

count : Face → List Face → Nat
count f [] = zero
count f (g ∷ gs) with sameFace f g
... | true = suc (count f gs)
... | false = count f gs

rowMaximum : Nat
rowMaximum = maximum (map (λ r → len (events r)) rows)

columnMaximum : Nat
columnMaximum = maximum (map (λ f → count f allEvents) allEvents)

-- Closed computation certificates. These are independent of the
-- periodic volume because every swap anchor has parity coordinates
-- in the original 2^4 block; translating by an even root partitions
-- the face labels. Source-written, pending actual kernel execution.
all64Rows : len rows ≡ 64
all64Rows = refl

allRowsFill : all successful rows ≡ true
allRowsFill = refl

allAnchorsLocal : all anchorInBlock allEvents ≡ true
allAnchorsLocal = refl

rowSix : rowMaximum ≡ 6
rowSix = refl

columnEight : columnMaximum ≡ 8
columnEight = refl

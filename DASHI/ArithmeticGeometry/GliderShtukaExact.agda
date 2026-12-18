{-# OPTIONS --safe #-}
module DASHI.ArithmeticGeometry.GliderShtukaExact where

-- DASHI extension of JMD's SSP15 fixture, Conway Life and FRACTRAN.
-- Source 95ecd8fc5e3353bea8d078a952459b386934a0a5
-- scripts/check_ssp15_life_compiler_20261212.py (G, step, compile_rules).
-- See Docs/proofs/GliderShtuka.md for the field interpretation and
-- Hartl-Xu attribution. Only the orbit coordinates are formalised here.
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- First true guard, or the list length for halt. An ordinal witness
-- records failure of every earlier guard, including on the halt path.
data Effective : List Bool → Nat → Set where
  halt : Effective [] zero
  take : ∀ {bs} → Effective (true ∷ bs) zero
  skip : ∀ {bs i} → Effective bs i → Effective (false ∷ bs) (suc i)

first : List Bool → Nat
first [] = zero
first (true ∷ _) = zero
first (false ∷ bs) = suc (first bs)

covers : (bs : List Bool) → Effective bs (first bs)
covers [] = halt
covers (true ∷ _) = take
covers (false ∷ bs) = skip (covers bs)

disjoint : ∀ {bs i j} → Effective bs i → Effective bs j → i ≡ j
disjoint halt halt = refl
disjoint take take = refl
disjoint (skip p) (skip q) with disjoint p q
... | refl = refl

-- Padded 6 by 6 window. Inclusive 3x3 count gives B3/S23 as 3
-- or 4 with live centre. Each input below lives in [1,4]^2.
data Cell : Set where
  at : Nat → Nat → Cell

andB orB : Bool → Bool → Bool
andB true b = b
andB false _ = false
orB true _ = true
orB false b = b

near : Nat → Nat → Bool
near x y = orB (x == y) (orB (suc x == y) (x == suc y))

count : (Nat → Nat → Bool) → Cell → List Cell → Nat
count f a [] = 0
count f (at x y) (at u v ∷ cs) with andB (f x u) (f y v)
... | true = suc (count f (at x y) cs)
... | false = count f (at x y) cs

axis : List Nat
axis = 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ []

row : Nat → List Nat → List Cell → List Cell
row x [] rest = rest
row x (y ∷ ys) rest = at x y ∷ row x ys rest

grid : List Nat → List Cell
grid [] = []
grid (x ∷ xs) = row x axis (grid xs)

scan : List Cell → List Cell → List Cell
scan live [] = []
scan live (a ∷ cells) with count near a live | count _==_ a live
... | 3 | _ = a ∷ scan live cells
... | 4 | 1 = a ∷ scan live cells
... | _ | _ = scan live cells

life : List Cell → List Cell
life live = scan live (grid axis)

data Phase : Set where
  p0 p1 p2 p3 : Phase

board : Phase → List Cell
board p0 = at 1 3 ∷ at 2 1 ∷ at 2 3 ∷ at 3 2 ∷ at 3 3 ∷ []
board p1 = at 1 2 ∷ at 2 3 ∷ at 2 4 ∷ at 3 2 ∷ at 3 3 ∷ []
board p2 = at 1 3 ∷ at 2 4 ∷ at 3 2 ∷ at 3 3 ∷ at 3 4 ∷ []
board p3 = at 2 2 ∷ at 2 4 ∷ at 3 3 ∷ at 3 4 ∷ at 4 3 ∷ []

shift : List Cell → List Cell
shift [] = []
shift (at x y ∷ cs) = at (suc x) (suc y) ∷ shift cs

tick₀ : life (board p0) ≡ board p1
tick₀ = refl
tick₁ : life (board p1) ≡ board p2
tick₁ = refl
tick₂ : life (board p2) ≡ board p3
tick₂ = refl
tick₃ : life (board p3) ≡ shift (board p0)
tick₃ = refl

-- Natural anchors. The signed extension is in the accompanying proof.
data State : Set where
  gl : Phase → Nat → Nat → State

tick : State → State
tick (gl p0 x y) = gl p1 x y
tick (gl p1 x y) = gl p2 x y
tick (gl p2 x y) = gl p3 x y
tick (gl p3 x y) = gl p0 (suc x) (suc y)

four : Nat → Nat
four zero = 0
four (suc n) = suc (suc (suc (suc (four n))))

data Section : Set where
  term : Nat → Nat → Nat → Section

-- Coefficient codes in polynomial basis mod z^4 + z + 1.
-- Restrict transport to the four codes by using a phase index.
code : Phase → Nat
code p0 = 2
code p1 = 4
code p2 = 3
code p3 = 5

offset : Phase → Nat → Nat
offset p0 n = four n
offset p1 n = suc (four n)
offset p2 n = suc (suc (four n))
offset p3 n = suc (suc (suc (four n)))

encode : State → Section
encode (gl r x y) = term (code r) (offset r x) (offset r y)

-- Total extension by identity on unused coefficient codes.
squareOrbit : Nat → Nat
squareOrbit 2 = 4
squareOrbit 4 = 3
squareOrbit 3 = 5
squareOrbit 5 = 2
squareOrbit n = n

transport : Section → Section
transport (term c u v) = term (squareOrbit c) (suc u) (suc v)

square : (s : State) → transport (encode s) ≡ encode (tick s)
square (gl p0 x y) = refl
square (gl p1 x y) = refl
square (gl p2 x y) = refl
square (gl p3 x y) = refl

iter : {A : Set} → Nat → (A → A) → A → A
iter zero f x = x
iter (suc n) f x = f (iter n f x)

module Intertwine {A B : Set} (T : A → A) (D : B → B)
  (φ : A → B) (step : (x : A) → D (φ x) ≡ φ (T x)) where

  commute : (n : Nat) (x : A) → iter n D (φ x) ≡ φ (iter n T x)
  commute zero x = refl
  commute (suc n) x rewrite commute n x = step (iter n T x)

  preserve : (n : Nat) (x : A) (τ : A → A) (ρ : B → B) →
    iter n T x ≡ τ x → φ (τ x) ≡ ρ (φ x) →
    iter n D (φ x) ≡ ρ (φ x)
  preserve n x τ ρ period equiv rewrite commute n x | period = equiv

module Orbit = Intertwine tick transport encode square

diagonal : State → State
diagonal (gl r x y) = gl r (suc x) (suc y)

move : Section → Section
move (term c u v) =
  term c (suc (suc (suc (suc u)))) (suc (suc (suc (suc v))))

period₄ : (s : State) → iter 4 tick s ≡ diagonal s
period₄ (gl p0 x y) = refl
period₄ (gl p1 x y) = refl
period₄ (gl p2 x y) = refl
period₄ (gl p3 x y) = refl

equivariance : (s : State) → encode (diagonal s) ≡ move (encode s)
equivariance (gl p0 x y) = refl
equivariance (gl p1 x y) = refl
equivariance (gl p2 x y) = refl
equivariance (gl p3 x y) = refl

translated : (s : State) → iter 4 transport (encode s) ≡ move (encode s)
translated s = Orbit.preserve 4 s diagonal move (period₄ s) (equivariance s)

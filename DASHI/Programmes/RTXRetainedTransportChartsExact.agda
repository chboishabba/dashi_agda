{-# OPTIONS --safe #-}
module DASHI.Programmes.RTXRetainedTransportChartsExact where

-- Native dashiRTX finite Q16 transport: actual row reduction, sparse
-- retained layer, and positional support/gated-sign replay.
-- This is not a continuous radiance or hardware arithmetic theorem.
open import DASHI.Core.Prelude
open import Agda.Builtin.Nat using (div-helper)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import DASHI.Algebra.Trit using (Trit; neg; zer; pos)
import DASHI.Codec.TriadicMaskSignFactorization as MS
import DASHI.ComputerScience.TriadicScalarCompactCodecReferenceExact as Scalar

record Link : Set where
  constructor edge
  field
    source weight : Nat
    visible : Bool
open Link public

term : (Nat → Nat) → Link → Nat
term x (edge i w false) = zero
term x (edge i w true) = w * x i

weightedSum : (Nat → Nat) → List Link → Nat
weightedSum x [] = zero
weightedSum x (l ∷ ls) = term x l + weightedSum x ls

-- Agda builtin natural division helper with denominator = 65535 + 1.
-- Integer emission is added after the single row floor, as in Rust.
q16 : Nat → Nat
q16 x = div-helper zero 65535 x 65535

row : Nat → (Nat → Nat) → List Link → Nat
row emission x links = emission + q16 (weightedSum x links)

-- A stable row may contain arbitrary changed values behind blocked links.
-- Visible links must retain their weight/source and actual input value.
data StableTerm (x y : Nat → Nat) : Link → Link → Set where
  hidden : ∀ {i j w v} →
    StableTerm x y (edge i w false) (edge j v false)
  active : ∀ {i w} → x i ≡ y i →
    StableTerm x y (edge i w true) (edge i w true)

stableTerm : ∀ {x y a b} → StableTerm x y a b → term x a ≡ term y b
stableTerm hidden = refl
stableTerm (active {w = w} p) = cong (λ z → w * z) p

data StableRow (x y : Nat → Nat) : List Link → List Link → Set where
  empty : StableRow x y [] []
  step : ∀ {a b as bs} → StableTerm x y a b → StableRow x y as bs →
    StableRow x y (a ∷ as) (b ∷ bs)

sumStable : ∀ {x y as bs} → StableRow x y as bs →
  weightedSum x as ≡ weightedSum y bs
sumStable empty = refl
sumStable (step p ps) = cong₂ _+_ (stableTerm p) (sumStable ps)

rowStable : ∀ {e f x y as bs} → e ≡ f → StableRow x y as bs →
  row e x as ≡ row f y bs
rowStable p ps = cong₂ _+_ p (cong q16 (sumStable ps))

-- Real row cache update: no old-row recomputation on a retained branch.
reopen : Bool → Nat → Nat → Nat
reopen false old new = old
reopen true old new = new

reopenRowExact : ∀ dirty old e f x y as bs →
  old ≡ row e x as →
  (dirty ≡ false → (e ≡ f) × StableRow x y as bs) →
  reopen dirty old (row f y bs) ≡ row f y bs
reopenRowExact true old e f x y as bs cache support = refl
reopenRowExact false old e f x y as bs cache support with support refl
... | (p , ps) = trans cache (rowStable p ps)

-- The recurrence is the finite integer target; changing the depth is not
-- an exact preservation claim about its approximation to infinite transport.
record Graph : Set where
  constructor graph
  field
    emission : Nat → Nat
    incoming : Nat → List Link
open Graph public

layer : Graph → Nat → Nat → Nat
layer g zero i = emission g i
layer g (suc n) i = row (emission g i) (layer g n) (incoming g i)

retainedLayer : Graph → Graph → Nat → (Nat → Bool) → Nat → Nat
retainedLayer old new n dirty i =
  reopen (dirty i) (layer old (suc n) i) (layer new (suc n) i)

retainedLayerExact : ∀ old new n dirty i →
  (dirty i ≡ false →
    (emission old i ≡ emission new i) ×
    StableRow (layer old n) (layer new n) (incoming old i) (incoming new i)) →
  retainedLayer old new n dirty i ≡ layer new (suc n) i
retainedLayerExact old new n dirty i proof =
  reopenRowExact (dirty i) (layer old (suc n) i)
    (emission old i) (emission new i) (layer old n) (layer new n)
    (incoming old i) (incoming new i) refl proof

-- A digit plane uses the same negative/positive owner as the compact
-- three-trit ABI. Extend its positional support/sign replay to a list,
-- rather than treating 64 lanes as a flat alphabet.
support : List Trit → List Bool
support [] = []
support (neg ∷ ts) = true ∷ support ts
support (zer ∷ ts) = false ∷ support ts
support (pos ∷ ts) = true ∷ support ts

signs : List Trit → List MS.Sign
signs [] = []
signs (neg ∷ ts) = MS.negative ∷ signs ts
signs (zer ∷ ts) = signs ts
signs (pos ∷ ts) = MS.positive ∷ signs ts

prepend : Trit → Maybe (List Trit) → Maybe (List Trit)
prepend t nothing = nothing
prepend t (just ts) = just (t ∷ ts)

unpack : List Bool → List MS.Sign → Maybe (List Trit)
unpack [] [] = just []
unpack [] (_ ∷ _) = nothing
unpack (false ∷ ms) ss = prepend zer (unpack ms ss)
unpack (true ∷ ms) [] = nothing
unpack (true ∷ ms) (s ∷ ss) = prepend (Scalar.signToTrit s) (unpack ms ss)

planeRoundTrip : ∀ ts → unpack (support ts) (signs ts) ≡ just ts
planeRoundTrip [] = refl
planeRoundTrip (neg ∷ ts) rewrite planeRoundTrip ts = refl
planeRoundTrip (zer ∷ ts) rewrite planeRoundTrip ts = refl
planeRoundTrip (pos ∷ ts) rewrite planeRoundTrip ts = refl

-- No sign may be manufactured for an empty support, nor can a required
-- active sign be silently dropped.
missingActiveSign : unpack (true ∷ []) [] ≡ nothing
missingActiveSign = refl

extraInactiveSign : unpack (false ∷ []) (MS.positive ∷ []) ≡ nothing
extraInactiveSign = refl

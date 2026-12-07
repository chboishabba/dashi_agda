module DASHI.Geometry.SeaMeInItAtlasConjugacyExact where

open import DASHI.Core.Prelude
import DASHI.Core.CoarseFineRelativeFibreExact as F
import DASHI.Geometry.SeaMeInItDifferentialTransportExact as D

-- JMD / DASHI, atlas specialization of exact reversible transport.
-- Inspiration: Eleftherios Theodosiadis, Explicit Multi-slit Loewner
-- Flows and Their Geometry (2024), DOI 10.1007/s40315-024-00567-y.
-- Only the algebra of conjugation is used: no analytic univalence,
-- Loewner PDE, E8 symmetry, isometry or global body atlas is inferred.
-- For partial charts instantiate on the actual common overlap carrier.

record Chart (Material Coordinate : Set) : Set where
  field
    encode : Material → Coordinate
    decode : Coordinate → Material
    reopen : (m : Material) → decode (encode m) ≡ m
    close : (x : Coordinate) → encode (decode x) ≡ x

open Chart public

transition : ∀ {M A B} → Chart M A → Chart M B → A → B
transition a b x = encode b (decode a x)

identityTransition : ∀ {M A} (a : Chart M A) (x : A) →
  transition a a x ≡ x
identityTransition = close

cocycle : ∀ {M A B C} (a : Chart M A) (b : Chart M B)
  (c : Chart M C) (x : A) →
  transition b c (transition a b x) ≡ transition a c x
cocycle a b c x = cong (encode c) (reopen b (decode a x))

inverseTransition : ∀ {M A B} (a : Chart M A) (b : Chart M B)
  (x : A) → transition b a (transition a b x) ≡ x
inverseTransition a b x = trans (cocycle a b a x) (close a x)

step : ∀ {M A} → Chart M A → (M → M) → A → A
step a u x = encode a (u (decode a x))

stepComposition : ∀ {M A} (a : Chart M A) (u v : M → M) (x : A) →
  step a v (step a u x) ≡ step a (λ m → v (u m)) x
stepComposition a u v x =
  cong (λ m → encode a (v m)) (reopen a (u (decode a x)))

transportStep : ∀ {M A B} (a : Chart M A) (b : Chart M B)
  (u : M → M) (x : A) →
  transition a b (step a u x) ≡ step b u (transition a b x)
transportStep a b u x =
  trans (cong (encode b) (reopen a (u (decode a x))))
    (sym (cong (λ m → encode b (u m)) (reopen b (decode a x))))

-- A consumer on material identity must agree on both chart paths.
consumerReadback : ∀ {M A B Q} (a : Chart M A) (b : Chart M B)
  (q : M → Q) (x : A) →
  q (decode b (transition a b x)) ≡ q (decode a x)
consumerReadback a b q x = cong q (reopen b (decode a x))

-- Coarse/fine transport: the chart coordinate alone need not separate
-- states. Reuse exact reopening rather than assert a coarse inverse.
refinedConsumer : ∀ {M Q} (f : F.CoarseFineReopening M)
  (a : Chart M M) (q : M → Q) (m : M) →
  q (decode a (encode a (F.reopen f (F.coarse f m) (F.relativeFine f m)))) ≡ q m
refinedConsumer f a q m = trans
  (cong q (reopen a (F.reopen f (F.coarse f m) (F.relativeFine f m))))
  (cong q (F.reopenExact f m))

-- Tangent/cotangent maps can be instantiated as separate Charts on the
-- corresponding actual fibre. Their pairing preservation requires the
-- producer's Jacobian/dual law; it does not follow from point bijection.

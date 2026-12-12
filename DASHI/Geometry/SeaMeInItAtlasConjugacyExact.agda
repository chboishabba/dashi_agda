module DASHI.Geometry.SeaMeInItAtlasConjugacyExact where

open import DASHI.Core.Prelude
import DASHI.Core.CoarseFineRelativeFibreExact as F
import DASHI.Geometry.SeaMeInItMaterialFibreExact as M
import DASHI.Core.GovernedIndexedResidualCubeExact as Cube
import DASHI.Core.GovernedDiagramCore as Diagram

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
refinedConsumer : ∀ {M A Q} (f : F.CoarseFineReopening M)
  (a : Chart M A) (q : M → Q) (m : M) →
  q (decode a (encode a (F.reopen f (F.coarse f m) (F.relativeFine f m)))) ≡ q m
refinedConsumer f a q m = trans
  (cong q (reopen a (F.reopen f (F.coarse f m) (F.relativeFine f m))))
  (cong q (F.reopenExact f m))

-- Tangent/cotangent maps can be instantiated as separate Charts on the
-- corresponding actual fibre. Their pairing preservation requires the
-- producer's Jacobian/dual law; it does not follow from point bijection.


materialDirect : Chart M.MaterialPoint M.MaterialPoint
materialDirect = record
  { encode = λ x → x ; decode = λ x → x
  ; reopen = λ x → refl ; close = λ x → refl }

materialReversed : Chart M.MaterialPoint M.MaterialPoint
materialReversed = record
  { encode = M.reverseChart ; decode = M.reverseChart
  ; reopen = M.reverseChartTwice ; close = M.reverseChartTwice }

-- Consume the SAME cube owner as the E8 directional lattice branch.
-- x and z are two independent rechart choices, y is intrinsic evolution.
-- All six faces are derived, including the opposite chart paths.
module AtlasCube {Material A B E F : Set}
  (a : Chart Material A) (b : Chart Material B)
  (e : Chart Material E) (f : Chart Material F)
  (u : Material → Material) where

  cube : Cube.Cube
  cube = record
    { A = A ; B = B ; C = A ; D = B
    ; E = E ; F = F ; H = E ; I = F
    ; x00 = transition a b ; x10 = transition a b
    ; x01 = transition e f ; x11 = transition e f
    ; y00 = step a u ; y10 = step b u
    ; y01 = step e u ; y11 = step f u
    ; z00 = transition a e ; z10 = transition b f
    ; z01 = transition a e ; z11 = transition b f }

  faces : Cube.Faces cube
  faces = record
    { Rxy0 = λ _ → ⊥ ; Rxz0 = λ _ → ⊥ ; Ryz0 = λ _ → ⊥
    ; Rxy1 = λ _ → ⊥ ; Rxz1 = λ _ → ⊥ ; Ryz1 = λ _ → ⊥ }

  chartPaths : (x : A) →
    transition b f (transition a b x) ≡ transition e f (transition a e x)
  chartPaths x = trans (cocycle a b f x) (sym (cocycle a e f x))

  exactFaces : Cube.ExactFaces cube faces
  exactFaces = record
    { pxy0 = Diagram.commutingSquareWitness (λ x → sym (transportStep a b u x))
    ; pxz0 = Diagram.commutingSquareWitness chartPaths
    ; pyz0 = Diagram.commutingSquareWitness (transportStep a e u)
    ; pxy1 = Diagram.commutingSquareWitness (λ x → sym (transportStep e f u x))
    ; pxz1 = Diagram.commutingSquareWitness chartPaths
    ; pyz1 = Diagram.commutingSquareWitness (transportStep b f u) }

  oppositePaths : (x : A) → Cube.xyz cube x ≡ Cube.zyx cube x
  oppositePaths = Cube.xyz-zyx {c = cube} {r = faces} exactFaces

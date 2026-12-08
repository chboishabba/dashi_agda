module DASHI.Programmes.RTXCoherentTransportExact where

-- Consumer of the existing finite discrete wave carrier, not a continuum
-- Maxwell/Schrodinger claim. Classical linear superposition and finite path
-- expansion; geometric state sufficiency and physical calibration separate.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Integer.Properties using (+-assoc; +-comm; +-identityˡ; +-identityʳ; *-distribˡ-+; *-zeroʳ)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import DASHI.Physics.ShiftDiscreteWaveStep using
  (DiscreteWave; mkDiscreteWave; waveAdd; scaleWave; mulI)

zeroWave : DiscreteWave
zeroWave = mkDiscreteWave (+ 0) (+ 0)

waveRightZero : ∀ x → waveAdd x zeroWave ≡ x
waveRightZero (mkDiscreteWave a b) =
  cong₂ mkDiscreteWave (+-identityʳ a) (+-identityʳ b)

waveAssoc : ∀ a b c → waveAdd (waveAdd a b) c ≡ waveAdd a (waveAdd b c)
waveAssoc (mkDiscreteWave a b) (mkDiscreteWave c d) (mkDiscreteWave e f) =
  cong₂ mkDiscreteWave (+-assoc a c e) (+-assoc b d f)

sumWave : List DiscreteWave → DiscreteWave
sumWave [] = zeroWave
sumWave (x ∷ xs) = waveAdd x (sumWave xs)

sumAppend : ∀ xs ys → sumWave (xs ++ ys) ≡ waveAdd (sumWave xs) (sumWave ys)
sumAppend [] ys with sumWave ys
... | mkDiscreteWave a b = sym (cong₂ mkDiscreteWave (+-identityˡ a) (+-identityˡ b))
sumAppend (x ∷ xs) ys =
  trans (cong (waveAdd x) (sumAppend xs ys))
        (sym (waveAssoc x (sumWave xs) (sumWave ys)))

record Linear : Set where
  constructor linear
  field
    run : DiscreteWave → DiscreteWave
    preservesZero : run zeroWave ≡ zeroWave
    preservesAdd : ∀ a b → run (waveAdd a b) ≡ waveAdd (run a) (run b)
open Linear

linearSum : ∀ f xs → run f (sumWave xs) ≡ sumWave (map (run f) xs)
linearSum f [] = preservesZero f
linearSum f (x ∷ xs) =
  trans (preservesAdd f x (sumWave xs))
        (cong (waveAdd (run f x)) (linearSum f xs))

scalarLinear : ℤ → Linear
scalarLinear k = linear (scaleWave k)
  (cong₂ mkDiscreteWave (*-zeroʳ k) (*-zeroʳ k))
  (λ { (mkDiscreteWave a b) (mkDiscreteWave c d) →
      cong₂ mkDiscreteWave (*-distribˡ-+ k a c) (*-distribˡ-+ k b d) })

quarterLinear : Linear
quarterLinear = linear mulI refl
  (λ { (mkDiscreteWave a b) (mkDiscreteWave c d) →
      cong₂ mkDiscreteWave (*-distribˡ-+ (-[1+ 0 ]) b d) refl })

compose : Linear → Linear → Linear
compose f g = linear (λ x → run f (run g x))
  (trans (cong (run f) (preservesZero g)) (preservesZero f))
  (λ a b → trans (cong (run f) (preservesAdd g a b))
                (preservesAdd f (run g a) (run g b)))

swapMiddle : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
swapMiddle a b c d =
  trans (+-assoc a b (c + d))
  (trans (cong (a +_) (sym (+-assoc b c d)))
  (trans (cong (λ x → a + (x + d)) (+-comm b c))
  (trans (cong (a +_) (+-assoc c b d))
         (sym (+-assoc a c (b + d))))))

waveInterchange : ∀ a b c d →
  waveAdd (waveAdd a b) (waveAdd c d) ≡ waveAdd (waveAdd a c) (waveAdd b d)
waveInterchange (mkDiscreteWave a b) (mkDiscreteWave c d)
                (mkDiscreteWave e f) (mkDiscreteWave g h) =
  cong₂ mkDiscreteWave (swapMiddle a c e g) (swapMiddle b d f h)

addLinear : Linear → Linear → Linear
addLinear f g = linear (λ x → waveAdd (run f x) (run g x))
  (trans (cong₂ waveAdd (preservesZero f) (preservesZero g)) refl)
  (λ a b →
    trans (cong₂ waveAdd (preservesAdd f a b) (preservesAdd g a b))
          (waveInterchange (run f a) (run f b) (run g a) (run g b)))

-- Actual Gaussian-integer complex multiplication, written using original
-- scalar and quarter-turn operations. Linear in the propagated amplitude.
complexLinear : ℤ → ℤ → Linear
complexLinear re im =
  addLinear (scalarLinear re) (compose (scalarLinear im) quarterLinear)

-- Incoming edges each carry a linear transfer and a finite family of
-- histories arriving at their source. The compiled form acts on their
-- aggregate once; the expanded form acts on every history.
record Incoming : Set where
  constructor incoming
  field
    transfer : Linear
    histories : List DiscreteWave
open Incoming

expanded : List Incoming → List DiscreteWave
expanded [] = []
expanded (incoming f xs ∷ es) = map (run f) xs ++ expanded es

compiled : List Incoming → DiscreteWave
compiled [] = zeroWave
compiled (incoming f xs ∷ es) = waveAdd (run f (sumWave xs)) (compiled es)

-- The actual local dynamic-programming weld: merging a finite family at a
-- complete future-equivalent state before the next linear edge is exact.
-- Applying this at every node proves the layered recurrence by induction.
compiledEqualsExpanded : ∀ es → compiled es ≡ sumWave (expanded es)
compiledEqualsExpanded [] = refl
compiledEqualsExpanded (incoming f xs ∷ es) =
  trans (cong₂ waveAdd (linearSum f xs) (compiledEqualsExpanded es))
        (sym (sumAppend (map (run f) xs) (expanded es)))

power : DiscreteWave → ℤ
power (mkDiscreteWave a b) = a * a + b * b

positive negative : DiscreteWave
positive = mkDiscreteWave (+ 1) (+ 0)
negative = mkDiscreteWave (-[1+ 0 ]) (+ 0)

samePower : power positive ≡ power negative
samePower = refl

oppositeCancellation : waveAdd positive negative ≡ zeroWave
oppositeCancellation = refl

-- Identical intensity alone fails to predict interference with a fixed
-- reference. Distinct coherence modes must not be merged by amplitude.
referenceSeparates :
  power (waveAdd positive positive) ≡ power (waveAdd positive negative) →
  ⊥
referenceSeparates ()

-- Signed defect in additive form. newInput = oldInput + dx and
-- newOperator = oldOperator + dA. No cancellation assumption on dx or dA.
-- The native fixed-topology update computes the equivalent per-edge
-- difference of products and accumulates only affected destinations.
operatorDefect : ∀ (old dA : Linear) x dx →
  run (addLinear old dA) (waveAdd x dx) ≡
  waveAdd (run old x)
    (waveAdd (run dA x) (run (addLinear old dA) dx))
operatorDefect old dA x dx =
  trans (preservesAdd (addLinear old dA) x dx)
        (waveAssoc (run old x) (run dA x) (run (addLinear old dA) dx))

unchangedEdge : ∀ (f : Linear) x →
  run f (waveAdd x zeroWave) ≡ run f x
unchangedEdge f x = cong (run f) (waveRightZero x)

-- Reopening after cancellation requires retained operators: the zero
-- aggregate by itself has no record of the two contributing histories.
cancelledWorld : waveAdd positive negative ≡ zeroWave
cancelledWorld = oppositeCancellation

reopenedWorld : power (waveAdd positive positive) ≡ (+ 4)
reopenedWorld = refl


-- Polynomial seam of the physical regional diffraction chart, before
-- square roots, division and analytic phase remainder bounds.
-- Same Rayleigh-Sommerfeld/Fresnel convention as the optics producer.
module RegionalPhase where
  open import Data.Rational.Base using (ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  -- With r²=z²+s, clearing positive denominators in
  -- z+s/(2z)-r = s²/(2z(r+z)²) gives exactly this identity.
  phaseRemainderNumerator : ∀ (r z : ℚ) →
    ((r *q r +q z *q z) - (z *q r +q z *q r)) *q
      ((r +q z) *q (r +q z))
    ≡ (r *q r - z *q z) *q (r *q r - z *q z)
  phaseRemainderNumerator r z = solve-∀

  -- The first component of k cross (k cross e). The remaining two are
  -- cyclic permutations. With k dot k = 1 and k dot e = 0 this is -e.
  -- Exact rational polynomial identity; the native complex/evanescent
  -- evaluation and analytic/machine error remain separate obligations.
  doubleCrossX : ∀ (kx ky kz ex ey ez : ℚ) →
    (ky *q (kx *q ey - ky *q ex) -
     kz *q (kz *q ex - kx *q ez))
    ≡ kx *q (kx *q ex +q ky *q ey +q kz *q ez) -
      (kx *q kx +q ky *q ky +q kz *q kz) *q ex
  doubleCrossX kx ky kz ex ey ez = solve-∀

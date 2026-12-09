module DASHI.Combinatorics.Sona369TransitionFibreExact where

open import DASHI.Core.Prelude
import Data.Nat.Properties as N
import DASHI.Foundations.SSPTritCarrier as SSP
import DASHI.ComputerScience.BalancedTernaryC2C3DihedralCodecBridgeExact as D
import DASHI.Codec.BalancedTritBitFibre as B
import DASHI.Core.CoarseFineRelativeFibreExact as CF
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as Cube

-- Four-port pairing, not knot over/under data or a claim about all traditional Sona.
-- Coordinates (a,b) in F2^2; a = vertical, b = horizontal.
-- -1 = vertical identity; 0 = diagonal swap; +1 = cup/cap.
T : Set
T = SSP.SSPTrit

Port : Set
Port = Bool × Bool

xor : Bool → Bool → Bool
xor false b = b
xor true false = true
xor true true = false

add : Port → Port → Port
add (a , b) (c , d) = xor a c , xor b d

direction : T → Port
direction SSP.sspNegOne = true , false
direction SSP.sspZero = true , true
direction SSP.sspPosOne = false , true

mate : T → Port → Port
mate t p = add (direction t) p

mateInvolution : (t : T) (p : Port) → mate t (mate t p) ≡ p
mateInvolution SSP.sspNegOne (false , false) = refl
mateInvolution SSP.sspNegOne (false , true) = refl
mateInvolution SSP.sspNegOne (true , false) = refl
mateInvolution SSP.sspNegOne (true , true) = refl
mateInvolution SSP.sspZero (false , false) = refl
mateInvolution SSP.sspZero (false , true) = refl
mateInvolution SSP.sspZero (true , false) = refl
mateInvolution SSP.sspZero (true , true) = refl
mateInvolution SSP.sspPosOne (false , false) = refl
mateInvolution SSP.sspPosOne (false , true) = refl
mateInvolution SSP.sspPosOne (true , false) = refl
mateInvolution SSP.sspPosOne (true , true) = refl

mateFixedPointFree : (t : T) (p : Port) → mate t p ≡ p → ⊥
mateFixedPointFree SSP.sspNegOne (false , false) ()
mateFixedPointFree SSP.sspNegOne (false , true) ()
mateFixedPointFree SSP.sspNegOne (true , false) ()
mateFixedPointFree SSP.sspNegOne (true , true) ()
mateFixedPointFree SSP.sspZero (false , false) ()
mateFixedPointFree SSP.sspZero (false , true) ()
mateFixedPointFree SSP.sspZero (true , false) ()
mateFixedPointFree SSP.sspZero (true , true) ()
mateFixedPointFree SSP.sspPosOne (false , false) ()
mateFixedPointFree SSP.sspPosOne (false , true) ()
mateFixedPointFree SSP.sspPosOne (true , false) ()
mateFixedPointFree SSP.sspPosOne (true , true) ()

-- Distinct directions give distinct matchings, detected at the origin.
directionInjective : (t u : T) → direction t ≡ direction u → t ≡ u
directionInjective SSP.sspNegOne SSP.sspNegOne refl = refl
directionInjective SSP.sspNegOne SSP.sspZero ()
directionInjective SSP.sspNegOne SSP.sspPosOne ()
directionInjective SSP.sspZero SSP.sspNegOne ()
directionInjective SSP.sspZero SSP.sspZero refl = refl
directionInjective SSP.sspZero SSP.sspPosOne ()
directionInjective SSP.sspPosOne SSP.sspNegOne ()
directionInjective SSP.sspPosOne SSP.sspZero ()
directionInjective SSP.sspPosOne SSP.sspPosOne refl = refl

-- Actual reduction of multiplication by 1-omega = omega^2 modulo 2
-- in the basis (1,omega); conjugation times omega swaps coordinates.
ramifiedModTwo : Port → Port
ramifiedModTwo (a , b) = xor a b , a

reflectModTwo : Port → Port
reflectModTwo (a , b) = b , a

cycleIntertwines : (t : T) → direction (D.cycle t) ≡ ramifiedModTwo (direction t)
cycleIntertwines SSP.sspNegOne = refl
cycleIntertwines SSP.sspZero = refl
cycleIntertwines SSP.sspPosOne = refl

reflectionIntertwines : (t : T) → direction (D.antipode t) ≡ reflectModTwo (direction t)
reflectionIntertwines SSP.sspNegOne = refl
reflectionIntertwines SSP.sspZero = refl
reflectionIntertwines SSP.sspPosOne = refl

-- A chosen two-top/two-bottom chart. Shape product and closed-loop defect.
-- The C3 relabelling action is not asserted to preserve this chart's product.
shape : T → T → T
shape SSP.sspNegOne u = u
shape SSP.sspZero SSP.sspNegOne = SSP.sspZero
shape SSP.sspZero SSP.sspZero = SSP.sspNegOne
shape SSP.sspZero SSP.sspPosOne = SSP.sspPosOne
shape SSP.sspPosOne u = SSP.sspPosOne

defect : T → T → Nat
defect SSP.sspPosOne SSP.sspPosOne = 1
defect _ _ = 0

shapeAssoc : (a b c : T) → shape (shape a b) c ≡ shape a (shape b c)
shapeAssoc SSP.sspNegOne SSP.sspNegOne SSP.sspNegOne = refl
shapeAssoc SSP.sspNegOne SSP.sspNegOne SSP.sspZero = refl
shapeAssoc SSP.sspNegOne SSP.sspNegOne SSP.sspPosOne = refl
shapeAssoc SSP.sspNegOne SSP.sspZero SSP.sspNegOne = refl
shapeAssoc SSP.sspNegOne SSP.sspZero SSP.sspZero = refl
shapeAssoc SSP.sspNegOne SSP.sspZero SSP.sspPosOne = refl
shapeAssoc SSP.sspNegOne SSP.sspPosOne SSP.sspNegOne = refl
shapeAssoc SSP.sspNegOne SSP.sspPosOne SSP.sspZero = refl
shapeAssoc SSP.sspNegOne SSP.sspPosOne SSP.sspPosOne = refl
shapeAssoc SSP.sspZero SSP.sspNegOne SSP.sspNegOne = refl
shapeAssoc SSP.sspZero SSP.sspNegOne SSP.sspZero = refl
shapeAssoc SSP.sspZero SSP.sspNegOne SSP.sspPosOne = refl
shapeAssoc SSP.sspZero SSP.sspZero SSP.sspNegOne = refl
shapeAssoc SSP.sspZero SSP.sspZero SSP.sspZero = refl
shapeAssoc SSP.sspZero SSP.sspZero SSP.sspPosOne = refl
shapeAssoc SSP.sspZero SSP.sspPosOne SSP.sspNegOne = refl
shapeAssoc SSP.sspZero SSP.sspPosOne SSP.sspZero = refl
shapeAssoc SSP.sspZero SSP.sspPosOne SSP.sspPosOne = refl
shapeAssoc SSP.sspPosOne SSP.sspNegOne SSP.sspNegOne = refl
shapeAssoc SSP.sspPosOne SSP.sspNegOne SSP.sspZero = refl
shapeAssoc SSP.sspPosOne SSP.sspNegOne SSP.sspPosOne = refl
shapeAssoc SSP.sspPosOne SSP.sspZero SSP.sspNegOne = refl
shapeAssoc SSP.sspPosOne SSP.sspZero SSP.sspZero = refl
shapeAssoc SSP.sspPosOne SSP.sspZero SSP.sspPosOne = refl
shapeAssoc SSP.sspPosOne SSP.sspPosOne SSP.sspNegOne = refl
shapeAssoc SSP.sspPosOne SSP.sspPosOne SSP.sspZero = refl
shapeAssoc SSP.sspPosOne SSP.sspPosOne SSP.sspPosOne = refl

defectCocycle : (a b c : T) →
  defect a b + defect (shape a b) c ≡ defect b c + defect a (shape b c)
defectCocycle SSP.sspNegOne SSP.sspNegOne SSP.sspNegOne = refl
defectCocycle SSP.sspNegOne SSP.sspNegOne SSP.sspZero = refl
defectCocycle SSP.sspNegOne SSP.sspNegOne SSP.sspPosOne = refl
defectCocycle SSP.sspNegOne SSP.sspZero SSP.sspNegOne = refl
defectCocycle SSP.sspNegOne SSP.sspZero SSP.sspZero = refl
defectCocycle SSP.sspNegOne SSP.sspZero SSP.sspPosOne = refl
defectCocycle SSP.sspNegOne SSP.sspPosOne SSP.sspNegOne = refl
defectCocycle SSP.sspNegOne SSP.sspPosOne SSP.sspZero = refl
defectCocycle SSP.sspNegOne SSP.sspPosOne SSP.sspPosOne = refl
defectCocycle SSP.sspZero SSP.sspNegOne SSP.sspNegOne = refl
defectCocycle SSP.sspZero SSP.sspNegOne SSP.sspZero = refl
defectCocycle SSP.sspZero SSP.sspNegOne SSP.sspPosOne = refl
defectCocycle SSP.sspZero SSP.sspZero SSP.sspNegOne = refl
defectCocycle SSP.sspZero SSP.sspZero SSP.sspZero = refl
defectCocycle SSP.sspZero SSP.sspZero SSP.sspPosOne = refl
defectCocycle SSP.sspZero SSP.sspPosOne SSP.sspNegOne = refl
defectCocycle SSP.sspZero SSP.sspPosOne SSP.sspZero = refl
defectCocycle SSP.sspZero SSP.sspPosOne SSP.sspPosOne = refl
defectCocycle SSP.sspPosOne SSP.sspNegOne SSP.sspNegOne = refl
defectCocycle SSP.sspPosOne SSP.sspNegOne SSP.sspZero = refl
defectCocycle SSP.sspPosOne SSP.sspNegOne SSP.sspPosOne = refl
defectCocycle SSP.sspPosOne SSP.sspZero SSP.sspNegOne = refl
defectCocycle SSP.sspPosOne SSP.sspZero SSP.sspZero = refl
defectCocycle SSP.sspPosOne SSP.sspZero SSP.sspPosOne = refl
defectCocycle SSP.sspPosOne SSP.sspPosOne SSP.sspNegOne = refl
defectCocycle SSP.sspPosOne SSP.sspPosOne SSP.sspZero = refl
defectCocycle SSP.sspPosOne SSP.sspPosOne SSP.sspPosOne = refl

record Summary : Set where
  constructor summary
  field
    boundary : T
    loops : Nat
open Summary public

stack : Summary → Summary → Summary
stack (summary a m) (summary b n) = summary (shape a b) ((m + n) + defect a b)

trace : T → Nat
trace SSP.sspNegOne = 2
trace SSP.sspZero = 1
trace SSP.sspPosOne = 1

closedCircuits : Summary → Nat
closedCircuits (summary t n) = n + trace t

support : T → Bool
support t = B.supportBit (D.binaryPresentation t)

orientation : T → B.OptionalSignBit
orientation t = B.signBit (D.binaryPresentation t)

reopen : Bool → B.OptionalSignBit → T
reopen false _ = SSP.sspZero
reopen true B.noSignBit = SSP.sspZero
reopen true (B.someSignBit false) = SSP.sspPosOne
reopen true (B.someSignBit true) = SSP.sspNegOne

reopenExact : (t : T) → reopen (support t) (orientation t) ≡ t
reopenExact SSP.sspNegOne = refl
reopenExact SSP.sspZero = refl
reopenExact SSP.sspPosOne = refl

transitionReopening : CF.CoarseFineReopening T
transitionReopening = CF.coarseFineReopening Bool B.OptionalSignBit support orientation reopen reopenExact

supportFailure : CF.FineSensitiveConsumer transitionReopening trace
supportFailure = CF.fineSensitiveConsumer SSP.sspNegOne SSP.sspPosOne refl (λ ()) "Sona-inspired four-port closure: identical support, two versus one circuit"

-- Reuse the actual 27-cube, not a new three-coordinate carrier.
threeTransitions : T → T → T → Cube.Ternary27Point
threeTransitions = Cube.ternary27Point

-- Diagonal C3 action: a nonempty word cannot be fixed because its head cannot.
cycleNoFixed : (t : T) → D.cycle t ≡ t → ⊥
cycleNoFixed SSP.sspNegOne ()
cycleNoFixed SSP.sspZero ()
cycleNoFixed SSP.sspPosOne ()

cycleWord : List T → List T
cycleWord [] = []
cycleWord (t ∷ ts) = D.cycle t ∷ cycleWord ts

cycleWordOrderThree : (ts : List T) → cycleWord (cycleWord (cycleWord ts)) ≡ ts
cycleWordOrderThree [] = refl
cycleWordOrderThree (t ∷ ts) rewrite D.cycleOrderThree t | cycleWordOrderThree ts = refl

headOf : T → List T → T
headOf fallback [] = fallback
headOf fallback (t ∷ ts) = t

nonemptyWordNoFixed : (t : T) (ts : List T) → cycleWord (t ∷ ts) ≡ (t ∷ ts) → ⊥
nonemptyWordNoFixed t ts eq = cycleNoFixed t (cong (headOf t) eq)

-- Complete the lifted monoid law for arbitrary retained loop counts.
collectLeft : (m n p d e : Nat) →
  ((((m + n) + d) + p) + e) ≡ (m + (n + p)) + (d + e)
collectLeft m n p d e
  rewrite N.+-assoc (m + n) d p
        | N.+-comm d p
        | sym (N.+-assoc (m + n) p d)
        | N.+-assoc m n p
        | N.+-assoc (m + (n + p)) d e = refl

collectRight : (m n p f g : Nat) →
  (m + ((n + p) + f)) + g ≡ (m + (n + p)) + (f + g)
collectRight m n p f g
  rewrite N.+-assoc m (n + p) f
        | N.+-assoc (m + (n + p)) f g = refl

stackAssoc : (x y z : Summary) → stack (stack x y) z ≡ stack x (stack y z)
stackAssoc (summary a m) (summary b n) (summary c p)
  rewrite shapeAssoc a b c
        | collectLeft m n p (defect a b) (defect (shape a b) c)
        | collectRight m n p (defect b c) (defect a (shape b c))
        | defectCocycle a b c = refl

-- Actual free-orbit chart: head phase and normalized tail. No cardinality-only map.
normalizeTrit : T → T → T
normalizeTrit SSP.sspZero x = x
normalizeTrit SSP.sspPosOne x = D.cycle (D.cycle x)
normalizeTrit SSP.sspNegOne x = D.cycle x

restoreTrit : T → T → T
restoreTrit SSP.sspZero x = x
restoreTrit SSP.sspPosOne x = D.cycle x
restoreTrit SSP.sspNegOne x = D.cycle (D.cycle x)

restoreNormalize : (h x : T) → restoreTrit h (normalizeTrit h x) ≡ x
restoreNormalize SSP.sspNegOne SSP.sspNegOne = refl
restoreNormalize SSP.sspNegOne SSP.sspZero = refl
restoreNormalize SSP.sspNegOne SSP.sspPosOne = refl
restoreNormalize SSP.sspZero SSP.sspNegOne = refl
restoreNormalize SSP.sspZero SSP.sspZero = refl
restoreNormalize SSP.sspZero SSP.sspPosOne = refl
restoreNormalize SSP.sspPosOne SSP.sspNegOne = refl
restoreNormalize SSP.sspPosOne SSP.sspZero = refl
restoreNormalize SSP.sspPosOne SSP.sspPosOne = refl

normalizeRestore : (h x : T) → normalizeTrit h (restoreTrit h x) ≡ x
normalizeRestore SSP.sspNegOne SSP.sspNegOne = refl
normalizeRestore SSP.sspNegOne SSP.sspZero = refl
normalizeRestore SSP.sspNegOne SSP.sspPosOne = refl
normalizeRestore SSP.sspZero SSP.sspNegOne = refl
normalizeRestore SSP.sspZero SSP.sspZero = refl
normalizeRestore SSP.sspZero SSP.sspPosOne = refl
normalizeRestore SSP.sspPosOne SSP.sspNegOne = refl
normalizeRestore SSP.sspPosOne SSP.sspZero = refl
normalizeRestore SSP.sspPosOne SSP.sspPosOne = refl

normalizeInvariant : (h x : T) →
  normalizeTrit (D.cycle h) (D.cycle x) ≡ normalizeTrit h x
normalizeInvariant SSP.sspNegOne SSP.sspNegOne = refl
normalizeInvariant SSP.sspNegOne SSP.sspZero = refl
normalizeInvariant SSP.sspNegOne SSP.sspPosOne = refl
normalizeInvariant SSP.sspZero SSP.sspNegOne = refl
normalizeInvariant SSP.sspZero SSP.sspZero = refl
normalizeInvariant SSP.sspZero SSP.sspPosOne = refl
normalizeInvariant SSP.sspPosOne SSP.sspNegOne = refl
normalizeInvariant SSP.sspPosOne SSP.sspZero = refl
normalizeInvariant SSP.sspPosOne SSP.sspPosOne = refl

normalizeWord : T → List T → List T
normalizeWord h [] = []
normalizeWord h (x ∷ xs) = normalizeTrit h x ∷ normalizeWord h xs

restoreWord : T → List T → List T
restoreWord h [] = []
restoreWord h (x ∷ xs) = restoreTrit h x ∷ restoreWord h xs

restoreNormalizeWord : (h : T) (xs : List T) → restoreWord h (normalizeWord h xs) ≡ xs
restoreNormalizeWord h [] = refl
restoreNormalizeWord h (x ∷ xs) rewrite restoreNormalize h x | restoreNormalizeWord h xs = refl

normalizeRestoreWord : (h : T) (xs : List T) → normalizeWord h (restoreWord h xs) ≡ xs
normalizeRestoreWord h [] = refl
normalizeRestoreWord h (x ∷ xs) rewrite normalizeRestore h x | normalizeRestoreWord h xs = refl

orbitTailInvariant : (h : T) (xs : List T) →
  normalizeWord (D.cycle h) (cycleWord xs) ≡ normalizeWord h xs
orbitTailInvariant h [] = refl
orbitTailInvariant h (x ∷ xs) rewrite normalizeInvariant h x | orbitTailInvariant h xs = refl

orbitChart : T × List T → T × List T
orbitChart (h , xs) = h , normalizeWord h xs

orbitUnchart : T × List T → T × List T
orbitUnchart (h , xs) = h , restoreWord h xs

orbitChartRoundTrip : (x : T × List T) → orbitUnchart (orbitChart x) ≡ x
orbitChartRoundTrip (h , xs) rewrite restoreNormalizeWord h xs = refl

orbitUnchartRoundTrip : (x : T × List T) → orbitChart (orbitUnchart x) ≡ x
orbitUnchartRoundTrip (h , xs) rewrite normalizeRestoreWord h xs = refl

diagonalStep : T × List T → T × List T
diagonalStep (h , xs) = D.cycle h , cycleWord xs

phaseStep : T × List T → T × List T
phaseStep (h , xs) = D.cycle h , xs

orbitChartIntertwines : (x : T × List T) →
  orbitChart (diagonalStep x) ≡ phaseStep (orbitChart x)
orbitChartIntertwines (h , xs) rewrite orbitTailInvariant h xs = refl

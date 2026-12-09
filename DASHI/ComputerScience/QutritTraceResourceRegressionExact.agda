module DASHI.ComputerScience.QutritTraceResourceRegressionExact where

-- Concrete existing basis-level gates, not Shor amplitude gates.
open import DASHI.Core.Prelude
open import Data.List.Base using (length)
import DASHI.Algebra.Quantum.TernaryCircuit as T
import DASHI.Algebra.Quantum.FiniteQuantumRegister as F
import DASHI.ComputerScience.ShorPrefixResourceTraceExact as X
import DASHI.ComputerScience.FibreProgramComplexityExact as C

encode : T.QutritBasis → Nat
encode T.qNeg = 0
encode T.qZero = 1
encode T.qPos = 2

decode : Nat → T.QutritBasis
decode zero = T.qNeg
decode (suc zero) = T.qZero
decode (suc (suc _)) = T.qPos

decodeEncode : ∀ q → decode (encode q) ≡ q
decodeEncode T.qNeg = refl
decodeEncode T.qZero = refl
decodeEncode T.qPos = refl

basis : F.FiniteBasis
basis = record
  { Basis = T.QutritBasis
  ; dimension = 3
  ; encode = encode
  ; decode = decode
  ; decodeEncode = decodeEncode
  }

register : F.FiniteQuantumRegister basis
register = record
  { State = T.QutritBasis
  ; prepare = λ q → q
  ; observe = λ q → q
  ; observePrepared = λ q → refl
  }

gate : T.QutritGate → F.ReversibleCircuit register
gate g = record
  { run = T.applyGate g
  ; reversible = record
      { inv = T.applyGate (T.inverseGate g)
      ; left = T.inverseGateLeft g
      ; right = T.inverseGateRight g
      }
  }

module R = X.Replay gate

labels : T.QutritCircuit → List T.QutritGate
labels T.halt = []
labels (T.applyThen g rest) = g ∷ labels rest

sameExecution : ∀ c q → R.execute (labels c) q ≡ T.runCircuit c q
sameExecution T.halt q = refl
sameExecution (T.applyThen g rest) q = sameExecution rest (T.applyGate g q)

-- Padding with a genuine inverse pair, no dead/identity instruction needed.
pad : Nat → List T.QutritGate → List T.QutritGate
pad zero t = t
pad (suc n) t = T.cycleGate ∷ T.inverseCycleGate ∷ pad n t

padExact : ∀ n t q → R.execute (pad n t) q ≡ R.execute t q
padExact zero t q = refl
padExact (suc n) t q rewrite T.inverseCycleLeft q = padExact n t q

padCount : ∀ n t → length (pad n t) ≡ n * 2 + length t
padCount zero t = refl
padCount (suc n) t = cong suc (cong suc (padCount n t))

padDerivedCount : ∀ n t q →
  C.pathTransitionCount (R.path (pad n t) q) ≡ n * 2 + length t
padDerivedCount n t q = trans (R.steps (pad n t) q) (padCount n t)

-- An actual fixed library translation: replace the inverse cycle
-- by two forward cycles. This is a public three-state control.
forwardTwice : ∀ q → T.cycleQutrit (T.cycleQutrit q) ≡ T.inverseCycleQutrit q
forwardTwice T.qNeg = refl
forwardTwice T.qZero = refl
forwardTwice T.qPos = refl

expand : T.QutritGate → List T.QutritGate
expand T.identityGate = []
expand T.cycleGate = T.cycleGate ∷ []
expand T.inverseCycleGate = T.cycleGate ∷ T.cycleGate ∷ []

expandExact : ∀ g q → R.execute (expand g) q ≡ T.applyGate g q
expandExact T.identityGate q = refl
expandExact T.cycleGate q = refl
expandExact T.inverseCycleGate q = forwardTwice q

module Forward = X.Translation gate gate (λ q → q) expand expandExact

twoBound : ∀ g → length (expand g) ≤ 2
twoBound T.identityGate = z≤n
twoBound T.cycleGate = s≤s z≤n
twoBound T.inverseCycleGate = s≤s (s≤s z≤n)

translatedCountBound : ∀ t → length (Forward.translate t) ≤ Forward.budget 2 t
translatedCountBound = Forward.costBound 2 twoBound

-- Exact minimum length in the two stated single-qutrit libraries.
-- This is a quotient of the existing C3 permutation semantics, not a
-- compiler for general unitary or Shor operations.
gateCommutesCycle : ∀ g q →
  T.applyGate g (T.cycleQutrit q) ≡ T.cycleQutrit (T.applyGate g q)
gateCommutesCycle T.identityGate q = refl
gateCommutesCycle T.cycleGate q = refl
gateCommutesCycle T.inverseCycleGate T.qNeg = refl
gateCommutesCycle T.inverseCycleGate T.qZero = refl
gateCommutesCycle T.inverseCycleGate T.qPos = refl

traceCommutesCycle : ∀ t q →
  R.execute t (T.cycleQutrit q) ≡ T.cycleQutrit (R.execute t q)
traceCommutesCycle [] q = refl
traceCommutesCycle (g ∷ gs) q rewrite gateCommutesCycle g q =
  traceCommutesCycle gs (T.applyGate g q)

sameAtOrigin : ∀ t u →
  R.execute t T.qNeg ≡ R.execute u T.qNeg →
  ∀ q → R.execute t q ≡ R.execute u q
sameAtOrigin t u h T.qNeg = h
sameAtOrigin t u h T.qZero =
  trans (traceCommutesCycle t T.qNeg)
    (trans (cong T.cycleQutrit h) (sym (traceCommutesCycle u T.qNeg)))
sameAtOrigin t u h T.qPos =
  trans (traceCommutesCycle t T.qZero)
    (trans (cong T.cycleQutrit (sameAtOrigin t u h T.qZero))
      (sym (traceCommutesCycle u T.qZero)))

fullWord : T.QutritBasis → List T.QutritGate
fullWord T.qNeg = []
fullWord T.qZero = T.cycleGate ∷ []
fullWord T.qPos = T.inverseCycleGate ∷ []

fullAtOrigin : ∀ q → R.execute (fullWord q) T.qNeg ≡ q
fullAtOrigin T.qNeg = refl
fullAtOrigin T.qZero = refl
fullAtOrigin T.qPos = refl

normalFull : List T.QutritGate → List T.QutritGate
normalFull t = fullWord (R.execute t T.qNeg)

normalFullExact : ∀ t q → R.execute (normalFull t) q ≡ R.execute t q
normalFullExact t = sameAtOrigin (normalFull t) t (fullAtOrigin (R.execute t T.qNeg))

normalFullMinimum : ∀ t → length (normalFull t) ≤ length t
normalFullMinimum [] = z≤n
normalFullMinimum (g ∷ gs) with R.execute (g ∷ gs) T.qNeg
... | T.qNeg = z≤n
... | T.qZero = s≤s z≤n
... | T.qPos = s≤s z≤n

-- Every equivalent implementation has at least this length.
fullLowerBound : ∀ t u → (∀ q → R.execute t q ≡ R.execute u q) →
  length (normalFull t) ≤ length u
fullLowerBound t u h rewrite h T.qNeg = normalFullMinimum u

forwardWord : Nat → List T.QutritGate
forwardWord zero = []
forwardWord (suc n) = T.cycleGate ∷ forwardWord n

forwardLength : ∀ n → length (forwardWord n) ≡ n
forwardLength zero = refl
forwardLength (suc n) = cong suc (forwardLength n)

forwardMinimum : T.QutritBasis → Nat
forwardMinimum T.qNeg = 0
forwardMinimum T.qZero = 1
forwardMinimum T.qPos = 2

forwardAttains : ∀ q →
  R.execute (forwardWord (forwardMinimum q)) T.qNeg ≡ q
forwardAttains T.qNeg = refl
forwardAttains T.qZero = refl
forwardAttains T.qPos = refl

forwardLowerBound : ∀ n →
  forwardMinimum (R.execute (forwardWord n) T.qNeg) ≤ n
forwardLowerBound zero = z≤n
forwardLowerBound (suc zero) = s≤s z≤n
forwardLowerBound (suc (suc n)) with R.execute (forwardWord (suc (suc n))) T.qNeg
... | T.qNeg = z≤n
... | T.qZero = s≤s z≤n
... | T.qPos = s≤s (s≤s z≤n)

normalForward : List T.QutritGate → List T.QutritGate
normalForward t = forwardWord (forwardMinimum (R.execute t T.qNeg))

normalForwardExact : ∀ t q → R.execute (normalForward t) q ≡ R.execute t q
normalForwardExact t =
  sameAtOrigin (normalForward t) t (forwardAttains (R.execute t T.qNeg))

forwardOptimal : ∀ t n →
  (∀ q → R.execute t q ≡ R.execute (forwardWord n) q) →
  length (normalForward t) ≤ length (forwardWord n)
forwardOptimal t n h
  rewrite forwardLength (forwardMinimum (R.execute t T.qNeg))
        | h T.qNeg | forwardLength n = forwardLowerBound n

-- Same permutation, different exact minimal lengths, even without padding.
inverseFullCost : length (normalFull (T.inverseCycleGate ∷ [])) ≡ 1
inverseFullCost = refl

inverseForwardCost : length (normalForward (T.inverseCycleGate ∷ [])) ≡ 2
inverseForwardCost = refl

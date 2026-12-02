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

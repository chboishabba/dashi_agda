module DASHI.Mathematics.CrossPollination.TwelveProblemSOTAWeldExact where

-- 2026-12-03. Source-written, kernel replay pending.
-- Preserve the original owners; this is a typed consumer/transport cut,
-- NOT twelve solved conjectures or full cryptographic standard implementations.
-- See Docs/roadmaps/TwelveProblemSOTAWeld20261203.md for source attribution.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List)
open import Data.Empty using (⊥)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
import Data.Nat.Base as N
open N using (_<_)
import Data.Fin.Base as F
open F using (Fin)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _≤_)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)

import DASHI.Crypto.TopTenCryptoBlueTeamProfilesExact as Profiles
import DASHI.Crypto.ComputationalCandidateFibreExact as Fibre
import DASHI.Crypto.MLKEMNoisyReopeningExact as Noise
import DASHI.Core.FingerprintProjectionCore as Hash
import DASHI.Mathematics.Arithmetic.EllipticCurveFrobeniusExact as EC
import DASHI.Mathematics.Complexity.PolynomialReductionExact as PNP
import DASHI.Mathematics.Complexity.RSAQuantumShorPvsNPCrossPollinationExact as RSA
import DASHI.ComputerScience.FactorProducerReceiptExact as Factor
import DASHI.Analysis.RiemannZetaProgramBoundary as RH
import DASHI.NumberTheory.Collatz.SyracuseExact as Syracuse
import DASHI.Analysis.CollatzSyracuseOddTailReductionExact as Odd
import DASHI.Analysis.CollatzSyracuseUniversalStoppingCompilerExact as Stop
import DASHI.Physics.Closure.NSTriadKNRationalOrderedFiniteL2 as L2
import DASHI.Physics.Closure.NSTriadKNChargeAllocatedFactorizationRound77Exact as Allocation
import DASHI.Physics.Closure.NSTriadKNAllocatedBranchingConvexityNoGoRound77Exact as NS

------------------------------------------------------------------------
-- AES: inverse composition, with the key and state carrier fixed.
-- This pays a composition lemma only. FIPS 197 round realization is separate.

record ReversibleRound (State : Set) : Set where
  field
    forward backward : State → State
    backwardForward : ∀ x → backward (forward x) ≡ x

open ReversibleRound

composeRounds : ∀ {State} → ReversibleRound State → ReversibleRound State →
  ReversibleRound State
composeRounds first second = record
  { forward = λ x → forward second (forward first x)
  ; backward = λ y → backward first (backward second y)
  ; backwardForward = λ x →
      trans (cong (backward first) (backwardForward second (forward first x)))
            (backwardForward first x)
  }

roundPublicMap : ∀ {State} → ReversibleRound State → Fibre.PublicMap
roundPublicMap {State} r = Fibre.publicMap State State (forward r)

roundInverter : ∀ {State} (r : ReversibleRound State) →
  Fibre.PublicInverter (roundPublicMap r)
roundInverter r = Fibre.publicInverter (backward r) (backwardForward r)

roundInjective : ∀ {State} (r : ReversibleRound State) →
  Fibre.InjectivePublicMap (roundPublicMap r)
roundInjective r = Fibre.injectivePublicMap
  (λ {left} {right} same →
    trans (sym (backwardForward r left))
      (trans (cong (backward r) same) (backwardForward r right)))

-- ECC: exact uniqueness only on a supplied injective scalar-domain map.
-- The existing F5 row is an arithmetic donor, not a discrete-log cost theorem.

scalarCandidateUnique : ∀ {system : Fibre.PublicMap}
  (oneToOne : Fibre.InjectivePublicMap system)
  {scalar candidate : Fibre.Hidden system} →
  Fibre.ExactFibre system (Fibre.publish system scalar) candidate →
  candidate ≡ scalar
scalarCandidateUnique = Fibre.injectiveFibreHasUniqueCandidate

eccPointCountControl : EC.p5ProjectivePointCount ≡ 8
eccPointCountControl = EC.p5ProjectivePointCountIsEight

------------------------------------------------------------------------
-- P vs NP: consume the actual existing cost-model closure, not a new oracle.
-- Subexponential complexity cannot fill the InP field.

satPolynomialEndpoint : ∀ {Word} {cost : PNP.PolynomialCostModel Word}
  (included : PNP.PIncludedInNP cost) (sat : PNP.Language Word) →
  PNP.NPComplete cost sat → PNP.InP cost sat → PNP.PEqualsNP cost
satPolynomialEndpoint = PNP.npCompleteInPImpliesPEqualsNP

-- Factoring: independently check a nontrivial product witness; the existing
-- producer receipt shows the same arithmetic evidence across models.

record NontrivialFactors (n : Nat) : Set where
  field
    p q : Nat
    pNontrivial : 1 < p
    qNontrivial : 1 < q
    product : N._*_ p q ≡ n

factor15ModelAgreement :
  Factor.evidence Factor.factor15ClassicalReceipt ≡
  Factor.evidence Factor.factor15QuantumReceipt
factor15ModelAgreement = RSA.factor15EvidenceSameAcrossClassicalAndQuantumReceipts

------------------------------------------------------------------------
-- SHA-256: a candidate digest receipt is not automatically a collision
-- on distinct canonical messages. Pay that distinction explicitly.

record DistinctMessageCollision (core : Hash.FingerprintProjectionCore) : Set where
  field
    receipt : Hash.CollisionReceipt core
    distinctBytes :
      Hash.fiberCanonicalBytes (Hash.leftFiber receipt) ≡
      Hash.fiberCanonicalBytes (Hash.rightFiber receipt) → ⊥

digestAgreement : ∀ {core} (w : DistinctMessageCollision core) →
  Hash.objectToDigest core (Hash.fiberObject (Hash.leftFiber (DistinctMessageCollision.receipt w))) ≡
  Hash.objectToDigest core (Hash.fiberObject (Hash.rightFiber (DistinctMessageCollision.receipt w)))
digestAgreement w =
  let r = DistinctMessageCollision.receipt w in
  trans (Hash.fiberObjectToDigestIsFiberDigest (Hash.leftFiber r))
    (trans (Hash.collisionDigestEquality r)
      (sym (Hash.fiberObjectToDigestIsFiberDigest (Hash.rightFiber r))))

distinctObjects : ∀ {core} (w : DistinctMessageCollision core) →
  Hash.fiberObject (Hash.leftFiber (DistinctMessageCollision.receipt w)) ≡
  Hash.fiberObject (Hash.rightFiber (DistinctMessageCollision.receipt w)) → ⊥
distinctObjects {core} w same =
  let r = DistinctMessageCollision.receipt w
      left = Hash.leftFiber r
      right = Hash.rightFiber r
  in DistinctMessageCollision.distinctBytes w
    (trans (sym (Hash.fiberObjectToCanonicalBytesIsCanonical left))
      (trans (cong (Hash.objectToCanonicalBytes core) same)
        (Hash.fiberObjectToCanonicalBytesIsCanonical right)))

------------------------------------------------------------------------
-- Lattice: preserve literal signal-plus-error and the authorized KEM law.

noisyObservationLaw : (s : Noise.NoisyStructuredObservation) →
  (secret : Noise.Secret s) → (error : Noise.Error s) →
  Noise.observe s secret error ≡ Noise.addError s (Noise.signal s secret) error
noisyObservationLaw = Noise.observeIsSignalPlusResidual

kemCorrect : (s : Noise.CorrectKEM) →
  (secret : Noise.SecretKey s) → (coins : Noise.Coins s) →
  Noise.decapsulate s secret (proj₁ (Noise.encapsulate s (Noise.derivePublic s secret) coins)) ≡
  proj₂ (Noise.encapsulate s (Noise.derivePublic s secret) coins)
kemCorrect = Noise.correctness

-- Code-based: the parity-check homomorphism kills the codeword, leaving
-- the error syndrome. The additive laws and exact code realization are
-- premises, not a decoder or a hardness assumption.

record SyndromeCarrier : Set₁ where
  field
    Word Syndrome : Set
    addWord : Word → Word → Word
    addSyndrome : Syndrome → Syndrome → Syndrome
    zeroSyndrome : Syndrome
    syndrome : Word → Syndrome
    hom : ∀ x y → syndrome (addWord x y) ≡ addSyndrome (syndrome x) (syndrome y)
    leftZero : ∀ y → addSyndrome zeroSyndrome y ≡ y

open SyndromeCarrier

errorSyndrome : (s : SyndromeCarrier) (codeword error : Word s) →
  syndrome s codeword ≡ zeroSyndrome s →
  syndrome s (addWord s codeword error) ≡ syndrome s error
errorSyndrome s codeword error valid =
  trans (hom s codeword error)
    (trans (cong (λ x → addSyndrome s x (syndrome s error)) valid)
      (leftZero s (syndrome s error)))

------------------------------------------------------------------------
-- Matrix product and LP share a finite contraction, not a complexity model.
-- Exact rational finite contraction; the asymptotic tensor rank and signed
-- LP algorithm require separately sourced proofs.

sum : (n : Nat) → (Fin n → ℚ) → ℚ
sum zero f = 0ℚ
sum (suc n) f = f F.zero + sum n (λ i → f (F.suc i))

sumCong : ∀ n (f g : Fin n → ℚ) →
  (∀ i → f i ≡ g i) → sum n f ≡ sum n g
sumCong zero f g eq = refl
sumCong (suc n) f g eq =
  cong₂ _+_ (eq F.zero)
    (sumCong n (λ i → f (F.suc i)) (λ i → g (F.suc i))
      (λ i → eq (F.suc i)))

sumMono : ∀ n (f g : Fin n → ℚ) →
  (∀ i → f i ≤ g i) → sum n f ≤ sum n g
sumMono zero f g le = QP.≤-refl
sumMono (suc n) f g le =
  QP.+-mono-≤ (le F.zero)
    (sumMono n (λ i → f (F.suc i)) (λ i → g (F.suc i))
      (λ i → le (F.suc i)))

dot : ∀ n → (Fin n → ℚ) → (Fin n → ℚ) → ℚ
dot n x y = sum n (λ i → x i * y i)

Matrix : Nat → Nat → Set
Matrix m n = Fin m → Fin n → ℚ

matMul : ∀ {m n k} → Matrix m n → Matrix n k → Matrix m k
matMul {n = n} a b i j = dot n (a i) (λ t → b t j)

matrixEntryTransport : ∀ {m n k} (a a′ : Matrix m n) (b b′ : Matrix n k) →
  (∀ i t → a i t ≡ a′ i t) → (∀ t j → b t j ≡ b′ t j) →
  ∀ i j → matMul a b i j ≡ matMul a′ b′ i j
matrixEntryTransport {n = n} a a′ b b′ ea eb i j =
  sumCong n _ _ (λ t → cong₂ _*_ (ea i t) (eb t j))

-- Weak duality for the nonnegative-row-value fragment, using actual finite
-- sums. Signed general LP needs the signed multiplication monotonicity
-- extension; this theorem does not imply a strongly polynomial solver.

nonnegativeWeightedBound : ∀ n (w a b : Fin n → ℚ) →
  (∀ i → 0ℚ ≤ w i) → (∀ i → 0ℚ ≤ a i) →
  (∀ i → a i ≤ b i) → dot n w a ≤ dot n w b
nonnegativeWeightedBound n w a b nw na le =
  sumMono n _ _ (λ i →
    L2.nonnegativeProductMonotone (nw i) (na i) (nw i)
      (QP.≤-trans (na i) (le i)) QP.≤-refl (le i))

lpWeakDuality : ∀ n (w ax b : Fin n → ℚ) (objective : ℚ) →
  (∀ i → 0ℚ ≤ w i) → (∀ i → 0ℚ ≤ ax i) →
  (∀ i → ax i ≤ b i) → objective ≡ dot n w ax →
  objective ≤ dot n w b
lpWeakDuality n w ax b objective nw na le objectiveId =
  subst (λ v → v ≤ dot n w b) (sym objectiveId)
    (nonnegativeWeightedBound n w ax b nw na le)

------------------------------------------------------------------------
-- RH: consume an actual original-carrier witness; no proof from a flag.

rhCriticalRealPart : (w : RH.RiemannHypothesisWitness) →
  (s : RH.CriticalStripWitness.Complex (RH.RiemannHypothesisWitness.strip w)) →
  RH.CriticalStripWitness.nontrivialZero (RH.RiemannHypothesisWitness.strip w) s →
  RH.CriticalStripWitness.realPart (RH.RiemannHypothesisWitness.strip w) s ≡
  RH.CriticalStripWitness.oneHalf (RH.RiemannHypothesisWitness.strip w)
rhCriticalRealPart w s nontrivial =
  RH.CriticalStripWitness.criticalLineMeansHalf
    (RH.RiemannHypothesisWitness.strip w) s
    (RH.RiemannHypothesisWitness.everyNontrivialZeroOnCriticalLine w s nontrivial)

-- NS: preserve the actual shared-charge no-go inequality, not its Bool label.

nsSharedChargeBound : ∀ {parentThreshold}
  (parentNN : 0ℚ ≤ parentThreshold)
  (entries : List (NS.AllocatedGain parentThreshold)) →
  Allocation.PrimitiveChargeSubpartition (NS.gainAllocations entries) →
  NS.sumAllocatedGain entries ≤ parentThreshold
nsSharedChargeBound = NS.sharedChargeSubpartitionPreventsSupercriticality

-- Collatz: consume the original literal odd-tail source. This is exactly
-- the remaining unbounded source; no finite scan can inhabit it.

collatzEndpoint : Odd.OddTailStrictDescentAboveEightSource →
  (x : Syracuse.PositiveNat) → Stop.ReachesOne x
collatzEndpoint = Odd.universalStoppingFromOddTail

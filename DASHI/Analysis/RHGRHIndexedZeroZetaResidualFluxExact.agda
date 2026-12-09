module DASHI.Analysis.RHGRHIndexedZeroZetaResidualFluxExact where

-- A conservative extension of the existing indexed mode carrier:
-- k can advance and a nonzero residual can be ADDED by a source-accounted
-- transition. Never collapse sign, zero observation or phase at a zero.
--
-- Exact finite mathematical donor: SmithFilsingerTimeIndexedTransferExact
-- uses separately accounted sources, losses and stored remainders. This
-- module merely reuses that accounting discipline, not its physical claims.
--
-- The original Alpoge TLiftK IsLift witness has NOT been constructed here.
-- Cyclotomic zeta_3 is not the analytic Riemann zeta(s).
-- Agda source written; kernel check and genuine Hecke source weld OPEN.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc; _+_)
open import Agda.Builtin.Bool using (Bool)
open import Relation.Binary.PropositionalEquality using (trans; cong; cong₂; sym)
import Relation.Binary.PropositionalEquality as Eq
import DASHI.Analysis.RHGRHIndexedZeroZetaPhaseResidualWeldExact as P
import DASHI.Analysis.ZetaIrrationalFibreCommutingSquareBidiExact as Stage

private
  module Frame = P.IndexedZeroPhaseFrame

-- Generalise the existing flux step to a source-selected residual map.
-- This is the original reflection square: observedZero is retained history,
-- not a newly evaluated observation of the updated residual.
transportResidual :
  ∀ {Index Sign Residual} →
  (Index → Index) → (Residual → Residual) →
  P.IndexedZeroPhaseFrame Index Sign Residual →
  P.IndexedZeroPhaseFrame Index Sign Residual
transportResidual next update (P.indexedZeroPhaseFrame k m s r z) =
  P.indexedZeroPhaseFrame (next k) m s (update r) z

transportResidualReflects :
  ∀ {Index Sign Residual}
  (next : Index → Index) (update : Residual → Residual)
  (f : P.IndexedZeroPhaseFrame Index Sign Residual) →
  transportResidual next update (P.reflectFrame f)
  ≡ P.reflectFrame (transportResidual next update f)
transportResidualReflects next update (P.indexedZeroPhaseFrame k m s r z) = refl

composeResidualTransport :
  ∀ {Index Sign Residual}
  (next1 next2 : Index → Index) (update1 update2 : Residual → Residual)
  (f : P.IndexedZeroPhaseFrame Index Sign Residual) →
  transportResidual next2 update2 (transportResidual next1 update1 f)
  ≡ transportResidual (λ k → next2 (next1 k))
       (λ r → update2 (update1 r)) f
composeResidualTransport next1 next2 update1 update2
  (P.indexedZeroPhaseFrame k m s r z) = refl

-- A fresh consumer may read the updated residual; it need not preserve
-- the historical observedZero flag as its new answer. The same readout
-- descends through the phase-reflection square, with no phase promotion.
residualConsumerReflects :
  ∀ {Index Sign Residual Answer : Set}
  (read : Residual → Answer) →
  P.IndexedCommutingConsumer
    (λ (f : P.IndexedZeroPhaseFrame Index Sign Residual) →
       read (Frame.residual f))
residualConsumerReflects read = record
  { reflectedConsumer = λ { (P.indexedZeroPhaseFrame k m s r z) → refl } }

transportResidualReadout :
  ∀ {Index Sign Residual Answer : Set}
  (next : Index → Index) (update : Residual → Residual)
  (read : Residual → Answer)
  (f : P.IndexedZeroPhaseFrame Index Sign Residual) →
  read (Frame.residual (transportResidual next update f))
  ≡ read (update (Frame.residual f))
transportResidualReadout next update read (P.indexedZeroPhaseFrame k m s r z) = refl

-- The index and residual are Nat for this exact, subtraction-free
-- accumulation model. Sign remains a separate, explicit field rather
-- than being reconstructed from a net cancellation.
FrameAt : Set
FrameAt = P.IndexedZeroPhaseFrame Nat Bool Nat

-- Source flux is NOT assumed zero. Mode and sign remain intact.
appendResidualFlux : Nat → FrameAt → FrameAt
appendResidualFlux delta = transportResidual suc (λ r → r + delta)

appendResidualFluxIndex :
  (delta : Nat) (f : FrameAt) →
  Frame.index (appendResidualFlux delta f) ≡ suc (Frame.index f)
appendResidualFluxIndex delta (P.indexedZeroPhaseFrame k m s r z) = refl

appendResidualFluxSign :
  (delta : Nat) (f : FrameAt) →
  Frame.sign (appendResidualFlux delta f) ≡ Frame.sign f
appendResidualFluxSign delta (P.indexedZeroPhaseFrame k m s r z) = refl

appendResidualFluxMode :
  (delta : Nat) (f : FrameAt) →
  Frame.mode (appendResidualFlux delta f) ≡ Frame.mode f
appendResidualFluxMode delta (P.indexedZeroPhaseFrame k m s r z) = refl

appendResidualFluxObservation :
  (delta : Nat) (f : FrameAt) →
  Frame.observedZero (appendResidualFlux delta f)
    ≡ Frame.observedZero f
appendResidualFluxObservation delta (P.indexedZeroPhaseFrame k m s r z) = refl

appendResidualFluxLedger :
  (delta : Nat) (f : FrameAt) →
  Frame.residual (appendResidualFlux delta f)
    ≡ Frame.residual f + delta
appendResidualFluxLedger delta (P.indexedZeroPhaseFrame k m s r z) = refl

-- TRUE 1-step commuting square with nonzero residual change:
-- the same delta is carried through phase conjugation.
appendResidualFluxReflects :
  (delta : Nat) (f : FrameAt) →
  appendResidualFlux delta (P.reflectFrame f)
    ≡ P.reflectFrame (appendResidualFlux delta f)
appendResidualFluxReflects delta = transportResidualReflects suc (λ r → r + delta)

-- The source residual, not just its final numerical value, is preserved
-- in the exact order of two additions. This theorem uses two explicit
-- source increments and no inferred inverse/dissipation.
twoFluxStepsLedger :
  (first second : Nat) (f : FrameAt) →
  Frame.residual
    (appendResidualFlux second (appendResidualFlux first f))
    ≡ (Frame.residual f + first) + second
twoFluxStepsLedger first second
  (P.indexedZeroPhaseFrame k m s r z) = refl

twoFluxStepsReflect :
  (first second : Nat) (f : FrameAt) →
  appendResidualFlux second
    (appendResidualFlux first (P.reflectFrame f))
    ≡
  P.reflectFrame
    (appendResidualFlux second (appendResidualFlux first f))
twoFluxStepsReflect first second f =
  trans
    (cong (appendResidualFlux second)
      (appendResidualFluxReflects first f))
    (appendResidualFluxReflects second (appendResidualFlux first f))

-- Concrete selected frame: ζ3-mode, observed zero, signed source and
-- residual 9 is not replaced by zero after the transfer.
sampleResidualGrows :
  Frame.residual
    (appendResidualFlux 4 P.balancedObservedZeroWithZeta)
    ≡ 13
sampleResidualGrows = refl

sampleStillZeta :
  Frame.mode (appendResidualFlux 4 P.balancedObservedZeroWithZeta)
    ≡ P.zetaMode
sampleStillZeta = refl

sampleStillObservedZero :
  Frame.observedZero
    (appendResidualFlux 4 P.balancedObservedZeroWithZeta)
    ≡ Frame.observedZero P.balancedObservedZeroWithZeta
sampleStillObservedZero = refl

-- EP3: instantiate the original StageCommutingSquare on a shared indexed
-- seam. Algebraic laws are explicit inputs, not phase identities or
-- arithmetic acceptance. The concrete real EP3 laws are source-written
-- in GRHEPLocalPowerBudgetExact (endpointLedger_square, intervalLedger_square).
-- The index includes q,a and actual endpoint addresses; the common seam
-- is present once, not recovered from projected counts.
module WeightedSectionSquare
  (R : Set) (_⊕_ _⊖_ : R → R → R)
  (weightedSeam : ∀ M N El Em Eh →
    ((M ⊕ N) ⊖ El) ⊖ Eh ≡
    ((((M ⊖ El) ⊖ Em) ⊕ ((N ⊖ Em) ⊖ Eh)) ⊕ (Em ⊕ Em)))
  (powerSeam : ∀ Pl Pm Ph →
    Ph ⊖ Pl ≡ (Pm ⊖ Pl) ⊕ (Ph ⊖ Pm)) where

  record Boundary : Set where
    constructor boundary
    field
      address : Nat
      cap potential lowerLog upperLog : R
  open Boundary

  record Split : Set where
    constructor split
    field
      modulus residue : Nat
      left middle right : Boundary
      mainLeft mainRight : R

  record Joined : Set where
    constructor joined
    field
      modulus residue : Nat
      left right : Boundary
      main : R

  record Fine : Set where
    constructor fine
    field
      modulus residue : Nat
      left middle right : Boundary
      weightedLeft weightedRight powerLeft powerRight : R

  record Ledger : Set where
    constructor ledger
    field
      modulus residue : Nat
      left right : Boundary
      weighted powers : R

  glue : Split → Joined
  glue (split q a l m h M N) = joined q a l h (M ⊕ N)

  childLedgers : Split → Fine
  childLedgers (split q a l m h M N) =
    fine q a l m h ((M ⊖ cap l) ⊖ cap m)
      ((N ⊖ cap m) ⊖ cap h)
      (potential m ⊖ potential l) (potential h ⊖ potential m)

  observeJoined : Joined → Ledger
  observeJoined (joined q a l h M) =
    ledger q a l h ((M ⊖ cap l) ⊖ cap h) (potential h ⊖ potential l)

  observeFine : Fine → Ledger
  observeFine (fine q a l m h w v p s) =
    ledger q a l h ((w ⊕ v) ⊕ (cap m ⊕ cap m)) (p ⊕ s)

  square : Stage.StageCommutingSquare Split Joined Fine Ledger
  square = record
    { toCoarse = glue
    ; toFine = childLedgers
    ; observeCoarse = observeJoined
    ; observeFine = observeFine
    ; commute = λ { (split q a l m h M N) →
        cong₂ (ledger q a l h)
          (weightedSeam M N (cap l) (cap m) (cap h))
          (powerSeam (potential l) (potential m) (potential h)) }
    }

  consumerAgreement : ∀ {Y : Set} (read : Ledger → Y) (s : Split) →
    read (observeJoined (glue s)) ≡ read (observeFine (childLedgers s))
  consumerAgreement = Stage.squareConsumerAgreement square

  -- The original zeta reflection is an independent commuting face:
  -- it preserves the full split residual and historical observation.
  phaseConsumerAgreement : ∀ {Index Sign Y : Set} (read : Ledger → Y)
    (f : P.IndexedZeroPhaseFrame Index Sign Split) →
    read (observeJoined (glue (Frame.residual (P.reflectFrame f)))) ≡
    read (observeFine (childLedgers (Frame.residual f)))
  phaseConsumerAgreement read f =
    trans (P.consumerReflectsAt
      (λ x → read (observeJoined (glue (Frame.residual x))))
      (residualConsumerReflects (λ s → read (observeJoined (glue s)))) f)
      (consumerAgreement read (Frame.residual f))

-- Discharge the two seam laws using ordinary abelian-group laws. No
-- assumed square, cancellation axiom specific to EP3, or zeta identity.
-- This is generic algebra; the actual real/root-budget specialization is
-- in Lean, not claimed as cross-kernel transport.
module WeightedSectionAdditiveGroup
  (R : Set) (_⊕_ : R → R → R) (neg : R → R) (e : R)
  (assoc : ∀ x y z → (x ⊕ y) ⊕ z ≡ x ⊕ (y ⊕ z))
  (comm : ∀ x y → x ⊕ y ≡ y ⊕ x)
  (unit : ∀ x → x ⊕ e ≡ x)
  (inverse : ∀ x → neg x ⊕ x ≡ e) where

  open Eq.≡-Reasoning
  infixl 6 _⊖_
  _⊖_ : R → R → R
  x ⊖ y = x ⊕ neg y

  swapTail : ∀ x y z → (x ⊕ y) ⊕ z ≡ (x ⊕ z) ⊕ y
  swapTail x y z = begin
    (x ⊕ y) ⊕ z ≡⟨ assoc x y z ⟩
    x ⊕ (y ⊕ z) ≡⟨ cong (λ u → x ⊕ u) (comm y z) ⟩
    x ⊕ (z ⊕ y) ≡⟨ sym (assoc x z y) ⟩
    (x ⊕ z) ⊕ y ∎

  shuffle : ∀ a b c d → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
  shuffle a b c d = begin
    (a ⊕ b) ⊕ (c ⊕ d) ≡⟨ assoc a b (c ⊕ d) ⟩
    a ⊕ (b ⊕ (c ⊕ d)) ≡⟨ cong (λ u → a ⊕ u) (sym (assoc b c d)) ⟩
    a ⊕ ((b ⊕ c) ⊕ d) ≡⟨ cong (λ u → a ⊕ (u ⊕ d)) (comm b c) ⟩
    a ⊕ ((c ⊕ b) ⊕ d) ≡⟨ cong (λ u → a ⊕ u) (assoc c b d) ⟩
    a ⊕ (c ⊕ (b ⊕ d)) ≡⟨ sym (assoc a c (b ⊕ d)) ⟩
    (a ⊕ c) ⊕ (b ⊕ d) ∎

  doubleInverse : ∀ x → (neg x ⊕ neg x) ⊕ (x ⊕ x) ≡ e
  doubleInverse x = begin
    (neg x ⊕ neg x) ⊕ (x ⊕ x) ≡⟨ shuffle (neg x) (neg x) x x ⟩
    (neg x ⊕ x) ⊕ (neg x ⊕ x) ≡⟨ cong₂ _⊕_ (inverse x) (inverse x) ⟩
    e ⊕ e ≡⟨ unit e ⟩
    e ∎

  weightedSeam : ∀ M N El Em Eh →
    ((M ⊕ N) ⊖ El) ⊖ Eh ≡
    (((M ⊖ El) ⊖ Em) ⊕ ((N ⊖ Em) ⊖ Eh)) ⊕ (Em ⊕ Em)
  weightedSeam M N El Em Eh = sym (begin
    (((M ⊖ El) ⊖ Em) ⊕ ((N ⊖ Em) ⊖ Eh)) ⊕ (Em ⊕ Em)
      ≡⟨ cong (λ u → (((M ⊖ El) ⊖ Em) ⊕ u) ⊕ (Em ⊕ Em))
            (swapTail N (neg Em) (neg Eh)) ⟩
    (((M ⊖ El) ⊖ Em) ⊕ ((N ⊖ Eh) ⊖ Em)) ⊕ (Em ⊕ Em)
      ≡⟨ cong (λ u → u ⊕ (Em ⊕ Em))
            (shuffle (M ⊖ El) (neg Em) (N ⊖ Eh) (neg Em)) ⟩
    (((M ⊖ El) ⊕ (N ⊖ Eh)) ⊕ (neg Em ⊕ neg Em)) ⊕ (Em ⊕ Em)
      ≡⟨ assoc ((M ⊖ El) ⊕ (N ⊖ Eh)) (neg Em ⊕ neg Em) (Em ⊕ Em) ⟩
    ((M ⊖ El) ⊕ (N ⊖ Eh)) ⊕ ((neg Em ⊕ neg Em) ⊕ (Em ⊕ Em))
      ≡⟨ cong (λ u → ((M ⊖ El) ⊕ (N ⊖ Eh)) ⊕ u) (doubleInverse Em) ⟩
    ((M ⊖ El) ⊕ (N ⊖ Eh)) ⊕ e ≡⟨ unit ((M ⊖ El) ⊕ (N ⊖ Eh)) ⟩
    (M ⊖ El) ⊕ (N ⊖ Eh) ≡⟨ shuffle M (neg El) N (neg Eh) ⟩
    (M ⊕ N) ⊕ (neg El ⊕ neg Eh) ≡⟨ sym (assoc (M ⊕ N) (neg El) (neg Eh)) ⟩
    ((M ⊕ N) ⊖ El) ⊖ Eh ∎)

  powerSeam : ∀ Pl Pm Ph →
    Ph ⊖ Pl ≡ (Pm ⊖ Pl) ⊕ (Ph ⊖ Pm)
  powerSeam Pl Pm Ph = sym (begin
    (Pm ⊖ Pl) ⊕ (Ph ⊖ Pm)
      ≡⟨ cong (λ u → (Pm ⊖ Pl) ⊕ u) (comm Ph (neg Pm)) ⟩
    (Pm ⊕ neg Pl) ⊕ (neg Pm ⊕ Ph)
      ≡⟨ shuffle Pm (neg Pl) (neg Pm) Ph ⟩
    (Pm ⊕ neg Pm) ⊕ (neg Pl ⊕ Ph)
      ≡⟨ cong (λ u → u ⊕ (neg Pl ⊕ Ph))
            (trans (comm Pm (neg Pm)) (inverse Pm)) ⟩
    e ⊕ (neg Pl ⊕ Ph) ≡⟨ comm e (neg Pl ⊕ Ph) ⟩
    (neg Pl ⊕ Ph) ⊕ e ≡⟨ unit (neg Pl ⊕ Ph) ⟩
    neg Pl ⊕ Ph ≡⟨ comm (neg Pl) Ph ⟩
    Ph ⊖ Pl ∎)

  module Square = WeightedSectionSquare R _⊕_ _⊖_ weightedSeam powerSeam

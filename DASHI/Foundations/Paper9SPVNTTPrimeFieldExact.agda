module DASHI.Foundations.Paper9SPVNTTPrimeFieldExact where

-- Canonical natural residues, classical prime field. No Fin unary carrier
-- materialisation and no cross-prover import of a complex DFT.
-- Reuse SyracuseNatModCongruenceExact, stdlib Euclid's lemma and the
-- existing CRT bounded-divisor owner. All definitions are finite.
open import DASHI.Core.Prelude
open import Data.Nat.DivMod using (_%_; m%n<n; m<n⇒m%n≡m;
  %-distribˡ-+; %-distribˡ-*; [m+n]%n≡m%n; m*n%n≡0)
open import Data.Nat.Divisibility using (_∣_; divides)
open import Data.Nat.Primality using (Prime; euclidsLemma)
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as E
import DASHI.Foundations.Paper9SPVNTTCRTExact as CRT
import DASHI.Foundations.Paper9SPVNTTSpectralExact as Spectral
import DASHI.NumberTheory.Collatz.SyracuseNatModCongruenceExact as Mod

module Field (pPred : Nat) (prime : Prime (suc (suc pPred))) where

  p : Nat
  p = suc (suc pPred)

  record Residue : Set where
    constructor residue
    field
      raw : Nat
      bounded : raw < p
  open Residue public

  ext : ∀ {a b : Residue} → raw a ≡ raw b → a ≡ b
  ext {residue a pa} {residue .a pb} refl
    rewrite ≤-irrelevant pa pb = refl

  decode : Nat → Residue
  decode n = residue (n % p) (m%n<n n p)

  canonical : ∀ a → decode (raw a) ≡ a
  canonical a = ext (m<n⇒m%n≡m (bounded a))

  rawCanonical : ∀ a → raw a % p ≡ raw a
  rawCanonical a = m<n⇒m%n≡m (bounded a)

  zeroR oneR : Residue
  zeroR = decode zero
  oneR = decode 1

  addR mulR : Residue → Residue → Residue
  addR a b = decode (raw a + raw b)
  mulR a b = decode (raw a * raw b)

  addHom : ∀ a b → addR (decode a) (decode b) ≡ decode (a + b)
  addHom a b = ext (sym (%-distribˡ-+ a b p))

  mulHom : ∀ a b → mulR (decode a) (decode b) ≡ decode (a * b)
  mulHom a b = ext (sym (%-distribˡ-* a b p))

  addLeft : ∀ a b → addR (decode a) b ≡ decode (a + raw b)
  addLeft a b = trans (cong (addR (decode a)) (sym (canonical b))) (addHom a (raw b))

  addRight : ∀ a b → addR a (decode b) ≡ decode (raw a + b)
  addRight a b = trans (cong (λ x → addR x (decode b)) (sym (canonical a))) (addHom (raw a) b)

  mulLeft : ∀ a b → mulR (decode a) b ≡ decode (a * raw b)
  mulLeft a b = trans (cong (mulR (decode a)) (sym (canonical b))) (mulHom a (raw b))

  mulRight : ∀ a b → mulR a (decode b) ≡ decode (raw a * b)
  mulRight a b = trans (cong (λ x → mulR x (decode b)) (sym (canonical a))) (mulHom (raw a) b)

  addAssoc : ∀ a b c → addR (addR a b) c ≡ addR a (addR b c)
  addAssoc a b c =
    trans (addLeft (raw a + raw b) c)
      (trans (cong decode (+-assoc (raw a) (raw b) (raw c)))
        (sym (addRight a (raw b + raw c))))

  addComm : ∀ a b → addR a b ≡ addR b a
  addComm a b = cong decode (+-comm (raw a) (raw b))

  addZero : ∀ a → addR zeroR a ≡ a
  addZero a = trans (addLeft zero a) (canonical a)

  mulAssoc : ∀ a b c → mulR (mulR a b) c ≡ mulR a (mulR b c)
  mulAssoc a b c =
    trans (mulLeft (raw a * raw b) c)
      (trans (cong decode (*-assoc (raw a) (raw b) (raw c)))
        (sym (mulRight a (raw b * raw c))))

  mulComm : ∀ a b → mulR a b ≡ mulR b a
  mulComm a b = cong decode (*-comm (raw a) (raw b))

  mulZero : ∀ a → mulR zeroR a ≡ zeroR
  mulZero a = mulLeft zero a

  mulOne : ∀ a → mulR oneR a ≡ a
  mulOne a = trans (mulLeft 1 a)
    (trans (cong decode (*-identityˡ (raw a))) (canonical a))

  distribute : ∀ a b c → mulR a (addR b c) ≡ addR (mulR a b) (mulR a c)
  distribute a b c =
    trans (mulRight a (raw b + raw c))
      (trans (cong decode (*-distribˡ-+ (raw a) (raw b) (raw c)))
        (sym (addHom (raw a * raw b) (raw a * raw c))))

  distributeRight : ∀ a b c → mulR (addR a b) c ≡ addR (mulR a c) (mulR b c)
  distributeRight a b c =
    trans (mulComm (addR a b) c)
      (trans (distribute c a b) (cong₂ addR (mulComm c a) (mulComm c b)))

  neg : Residue → Residue
  neg a = decode (p ∸ raw a)

  addInverse : ∀ a → addR a (neg a) ≡ zeroR
  addInverse a = trans (addRight a (p ∸ raw a))
    (trans (cong decode (m+[n∸m]≡n (<⇒≤ (bounded a))))
      (ext ([m+n]%n≡m%n zero p)))

  cancelAdd : ∀ {a b c} → addR a c ≡ addR b c → a ≡ b
  cancelAdd {a} {b} {c} eq =
    trans (sym (remove a)) (trans (cong (λ x → addR x (neg c)) eq) (remove b))
    where
    remove : ∀ x → addR (addR x c) (neg c) ≡ x
    remove x =
      trans (addAssoc x c (neg c))
        (trans (cong (addR x) (addInverse c))
          (trans (addComm x zeroR) (addZero x)))

  rawZero : raw zeroR ≡ zero
  rawZero = refl

  dividesFromZero : ∀ n → n % p ≡ zero → p ∣ n
  dividesFromZero n eq =
    divides (E.quot n (suc pPred))
      (trans (E.decompose n (suc pPred))
        (cong (λ x → x + E.quot n (suc pPred) * p) eq))

  boundedDivisor : ∀ a → p ∣ raw a → a ≡ zeroR
  boundedDivisor a divisor =
    ext (trans (CRT.boundedMultipleZero p (raw a) (bounded a) divisor) (sym rawZero))

  noZeroDivisors : ∀ a b → mulR a b ≡ zeroR → (a ≡ zeroR) ⊎ (b ≡ zeroR)
  noZeroDivisors a b eq with euclidsLemma (raw a) (raw b) prime
    (dividesFromZero (raw a * raw b) (trans (cong raw eq) rawZero))
  ... | inj₁ d = inj₁ (boundedDivisor a d)
  ... | inj₂ d = inj₂ (boundedDivisor b d)

  differenceProduct : ∀ a b → mulR a b ≡ b → mulR (addR a (neg oneR)) b ≡ zeroR
  differenceProduct a b eq =
    trans (distributeRight a (neg oneR) b)
      (trans (cong (λ v → addR v (mulR (neg oneR) b)) eq)
        (trans (cong (λ v → addR v (mulR (neg oneR) b)) (sym (mulOne b)))
          (trans (sym (distributeRight oneR (neg oneR) b))
            (trans (cong (λ v → mulR v b) (addInverse oneR)) (mulZero b)))))

  fixed : ∀ a b → (a ≡ oneR → ⊥) → mulR a b ≡ b → b ≡ zeroR
  fixed a b nontrivial eq with noZeroDivisors (addR a (neg oneR)) b (differenceProduct a b eq)
  ... | inj₁ d = ⊥-elim (nontrivial (cancelAdd (trans d (sym (addInverse oneR)))))
  ... | inj₂ bz = bz

  minusOneActs : ∀ a → mulR (neg oneR) a ≡ neg a
  minusOneActs a = cancelAdd
    (trans left (sym (trans (addComm (neg a) a) (addInverse a))))
    where
    left : addR (mulR (neg oneR) a) a ≡ zeroR
    left =
      trans (cong (addR (mulR (neg oneR) a)) (sym (mulOne a)))
        (trans (sym (distributeRight (neg oneR) oneR a))
          (trans (cong (λ x → mulR x a)
            (trans (addComm (neg oneR) oneR) (addInverse oneR)))
            (mulZero a)))

  module NTT = Spectral.Algebra Residue zeroR oneR addR mulR
    addAssoc addComm addZero mulAssoc mulComm mulZero mulOne distribute cancelAdd fixed

  -- Word reduction and Montgomery-scaled readout are the actual
  -- canonical residues, not an unrelated field isomorphism.
  scaledResidue : ∀ R xy result → xy % p ≡ (R * result) % p →
    decode xy ≡ mulR (decode R) (decode result)
  scaledResidue R xy result eq =
    trans (ext eq) (sym (mulHom R result))

  exponent : List Bool → Nat
  exponent [] = zero
  exponent (false ∷ bs) = 2 * exponent bs
  exponent (true ∷ bs) = suc (2 * exponent bs)

  binaryPow : Residue → List Bool → Residue
  binaryPow a [] = oneR
  binaryPow a (false ∷ bs) = binaryPow (mulR a a) bs
  binaryPow a (true ∷ bs) = mulR a (binaryPow (mulR a a) bs)

  binaryPowExact : ∀ a bs → binaryPow a bs ≡ NTT.pow a (exponent bs)
  binaryPowExact a [] = refl
  binaryPowExact a (false ∷ bs) =
    trans (binaryPowExact (mulR a a) bs) (NTT.powSquare a (exponent bs))
  binaryPowExact a (true ∷ bs) =
    cong (mulR a) (trans (binaryPowExact (mulR a a) bs) (NTT.powSquare a (exponent bs)))

  certPow : ∀ a result n bs → exponent bs ≡ n → raw (binaryPow a bs) ≡ raw result →
    NTT.pow a n ≡ result
  certPow a result n bs refl checked =
    trans (sym (binaryPowExact a bs)) (ext checked)

  ones : ∀ n → NTT.sum n (λ _ → oneR) ≡ decode n
  ones zero = refl
  ones (suc n) =
    trans (cong (λ x → addR x oneR) (ones n))
      (trans (addHom n 1) (cong decode (trans (+-suc n zero) (cong suc (+-identityʳ n)))))

  record Stage (b : Nat) : Set where
    field
      root inverse normalizer : Residue
      rootOrder : NTT.Order b root
      rootInverse : mulR root inverse ≡ oneR
      normalized : mulR normalizer (NTT.sum (NTT.D b) (λ _ → oneR)) ≡ oneR
  open Stage public

  normalizeCertificate : ∀ b norm → raw (mulR norm (decode (NTT.D b))) ≡ raw oneR →
    mulR norm (NTT.sum (NTT.D b) (λ _ → oneR)) ≡ oneR
  normalizeCertificate b norm checked =
    trans (cong (mulR norm) (ones (NTT.D b))) (ext checked)

  -- Complete spectral coefficient theorem over this literal prime
  -- residue carrier; no Lean/Agda coercion or complex field premise.
  coefficient : ∀ b (stage : Stage b) m l f g t →
    t < NTT.D b → m + l ≤ suc (NTT.D b) →
    NTT.inverseProduct (NTT.D b) m l (normalizer stage) (root stage) (inverse stage) f g t ≡
    NTT.sum m (λ i → NTT.sum l (λ j → mulR (NTT.indicator (i + j) t) (mulR (f i) (g j))))
  coefficient b stage m l f g t tb shape =
    NTT.shapeConvolution b m l (normalizer stage) (root stage) (inverse stage) f g t
      (rootOrder stage) (rootInverse stage) (normalized stage) tb shape

  -- Cancel an explicitly checked nonzero radix unit. No generic inverse
  -- operation is required; the concrete lanes supply the inverse word.
  unitCancel : ∀ r ri a b → mulR ri r ≡ oneR →
    mulR r a ≡ mulR r b → a ≡ b
  unitCancel r ri a b unit eq =
    trans (sym (unscale a)) (trans (cong (mulR ri) eq) (unscale b))
    where
    unscale : ∀ x → mulR ri (mulR r x) ≡ x
    unscale x = trans (sym (mulAssoc ri r x))
      (trans (cong (λ v → mulR v x) unit) (mulOne x))

  -- Actual Montgomery product congruence xy=R*out (mod p) is paid
  -- by the Euclidean word weld. This converts the scaled coordinates
  -- into the same prime-field product, not a second residue semantics.
  montProduct : ∀ R inv a b out x y →
    mulR (decode inv) (decode R) ≡ oneR →
    decode a ≡ mulR (decode R) x →
    decode b ≡ mulR (decode R) y →
    (a * b) % p ≡ (R * out) % p →
    decode out ≡ mulR (decode R) (mulR x y)
  montProduct R inv a b out x y unit ae be equation =
    unitCancel (decode R) (decode inv) _ _ unit
      (trans (sym (scaledResidue R (a * b) out equation))
        (trans (sym (mulHom a b))
          (trans (cong₂ mulR ae be)
            (trans (NTT.shuffle mulR mulAssoc mulComm (decode R) x (decode R) y)
              (mulAssoc (decode R) (decode R) (mulR x y))))))

  montOrdinary : ∀ R inv a b out x y →
    mulR (decode inv) (decode R) ≡ oneR →
    decode a ≡ mulR (decode R) x → decode b ≡ y →
    (a * b) % p ≡ (R * out) % p →
    decode out ≡ mulR x y
  montOrdinary R inv a b out x y unit ae be equation =
    unitCancel (decode R) (decode inv) _ _ unit
      (trans (sym (scaledResidue R (a * b) out equation))
        (trans (sym (mulHom a b))
          (trans (cong₂ mulR ae be) (mulAssoc (decode R) x y))))

  montAdd : ∀ r a b x y →
    decode a ≡ mulR r x → decode b ≡ mulR r y →
    addR (decode a) (decode b) ≡ mulR r (addR x y)
  montAdd r a b x y ae be =
    trans (cong₂ addR ae be) (sym (distribute r x y))

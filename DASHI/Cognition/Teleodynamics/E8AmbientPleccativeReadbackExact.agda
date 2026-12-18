module DASHI.Cognition.Teleodynamics.E8AmbientPleccativeReadbackExact where

-- JMD/DASHI: original ambient E8 affine chart, frequencyRow and
-- arbitrary-depth Fourier owner, with original opposed observation.
-- No independent digit FFT for the higher ramified quotient.
-- Source-written; kernel acceptance pending.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Vec using ([]; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import DASHI.Algebra.Trit using (zer; pos; neg)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Cognition.Teleodynamics.E8RamifiedWaveRefinementExact as W
import DASHI.Cognition.Teleodynamics.E8AmbientOriginalChartExact as A
import DASHI.Cognition.Teleodynamics.E8AmbientSpectralReopeningExact as F
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as C
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as D
import DASHI.Mathematics.CrossPollination.BasrakPolySignThreeExact as P

Probes : Set
Probes = E.Eisenstein × E.Eisenstein

toE : C.Cyclotomic3 → E.Eisenstein
toE (C.cyc a b) = E.eisenstein a b

fromE : E.Eisenstein → C.Cyclotomic3
fromE (E.eisenstein a b) = C.cyc a b

encode : C.Cyclotomic3 → Probes
encode z = D.coarse (toE z) , D.coarse (P.anti (toE z))

decode : Probes → C.Cyclotomic3
decode (a , b) = fromE (D.sub a b)

decodeExact : ∀ z → decode (encode z) ≡ z
decodeExact (C.cyc a b) = cong fromE (P.antipodalExact (E.eisenstein a b))

-- Actual index convention of A.index: 0,+1,-1, not shifted ternary rank.
tabulate : (n : Nat) → (W.Word n → C.Cyclotomic3) → F.Tensor n
tabulate zero f = f []
tabulate (suc n) f = C.triple
  (tabulate n (λ z → f (zer ∷ z)))
  (tabulate n (λ z → f (pos ∷ z)))
  (tabulate n (λ z → f (neg ∷ z)))

indexTabulate : ∀ n f (z : W.Word n) → A.index {n} (tabulate n f) z ≡ f z
indexTabulate zero f [] = refl
indexTabulate (suc n) f (zer ∷ z) = indexTabulate n (λ t → f (zer ∷ t)) z
indexTabulate (suc n) f (pos ∷ z) = indexTabulate n (λ t → f (pos ∷ t)) z
indexTabulate (suc n) f (neg ∷ z) = indexTabulate n (λ t → f (neg ∷ t)) z

tabulateIndex : ∀ n (x : F.Tensor n) → tabulate n (A.index {n} x) ≡ x
tabulateIndex zero x = refl
tabulateIndex (suc n) (C.triple a b c) =
  C.triple-ext (tabulateIndex n a) (tabulateIndex n b) (tabulateIndex n c)

tabulateCong : ∀ n (f g : W.Word n → C.Cyclotomic3) →
  (∀ z → f z ≡ g z) → tabulate n f ≡ tabulate n g
tabulateCong zero f g e = e []
tabulateCong (suc n) f g e = C.triple-ext
  (tabulateCong n _ _ (λ z → e (zer ∷ z)))
  (tabulateCong n _ _ (λ z → e (pos ∷ z)))
  (tabulateCong n _ _ (λ z → e (neg ∷ z)))

-- Rows are acquired by actual original symplectic label p.
acquire : F.Ambient → W.Word 4 → Probes
acquire f p = encode (A.originalMarked f p)

-- Undo label permutation before applying original inverse, not after.
unmark : (W.Word 4 → Probes) → F.Ambient
unmark p = tabulate 4 (λ k → decode (p (A.frequencyInverse k)))

unmarkExact : ∀ f → unmark (acquire f) ≡ F.transform 4 f
unmarkExact f =
  trans (tabulateCong 4 _ _ (λ k →
    trans (decodeExact (A.originalMarked f (A.frequencyInverse k)))
      (cong (A.index {4} (F.transform 4 f)) (A.rowRight k))))
    (tabulateIndex 4 (F.transform 4 f))

receive : (W.Word 4 → Probes) → F.Ambient
receive p = F.inverse 4 (unmark p)

receiveExact : ∀ f → receive (acquire f) ≡ f
receiveExact f = trans (cong (F.inverse 4) (unmarkExact f)) (F.leftInverse 4 f)

-- Actual ambient word, not merely an independently indexed tensor.
restrict : (W.Word 8 → C.Cyclotomic3) → W.Word 4 → F.Ambient
restrict f y = tabulate 4 (λ z → f (A.fibrePoint y z))

ambientAcquire : (W.Word 8 → C.Cyclotomic3) → W.Word 4 → W.Word 4 → Probes
ambientAcquire f y p = acquire (restrict f y) p

ambientReceive : (W.Word 4 → W.Word 4 → Probes) → W.Word 8 → C.Cyclotomic3
ambientReceive p x =
  A.index {4} (receive (p (proj₁ (A.fibreAddress x)))) (proj₂ (A.fibreAddress x))

ambientExact : ∀ f x → ambientReceive (ambientAcquire f) x ≡ f x
ambientExact f x =
  let y = proj₁ (A.fibreAddress x)
      z = proj₂ (A.fibreAddress x)
  in trans (cong (λ t → A.index {4} t z) (receiveExact (restrict f y)))
    (trans (indexTabulate 4 (λ w → f (A.fibrePoint y w)) z)
      (cong f (A.fibreReopen x)))

-- Bidi: original row labels are recovered exactly from the reconstructed field.
rowReadback : ∀ f p → A.originalMarked (receive (acquire f)) p ≡ A.originalMarked f p
rowReadback f p = cong (λ t → A.originalMarked t p) (receiveExact f)

-- A local 81-point fibre of the first adjacent ideal quotient is
-- not a global C3^(4n) quotient at greater depth. The actual higher
-- Fourier twiddles and integer section owners remain authoritative.

module DASHI.Mathematics.CrossPollination.PleccativeE8MarkedFourierExact where

-- JMD/DASHI: consume the actual #1580 marked receiver at its original
-- module path, original C3 Fourier and opposed pleccative scalar code.
-- The fourth axis is the same forward1, not a new Fourier transform.
-- Source-written; kernel/native acceptance pending.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; trans)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as C
import DASHI.Cognition.Teleodynamics.E8PhaseMarkedFibreReopeningExact as M
import DASHI.Mathematics.CrossPollination.PleccativeCyclotomicFourierExact as P
import DASHI.Mathematics.CrossPollination.PleccativeHopfDiagonalExact as H
import DASHI.Core.CoarseFineRelativeFibreExact as F

MarkedCode : Set
MarkedCode = C.Cyclotomic3 × (H.Probes × H.Probes)

pack : M.Signal → MarkedCode
pack (C.triple s p q) = s , (P.encode p , P.encode q)

unpack : MarkedCode → M.Signal
unpack (s , (p , q)) = C.triple s (P.decode p) (P.decode q)

packExact : ∀ x → unpack (pack x) ≡ x
packExact (C.triple s p q) = C.triple-ext refl (P.decodeExact p) (P.decodeExact q)

markedAcquire : C.Phase → M.Direction → M.Signal → MarkedCode
markedAcquire a d f = pack (M.marked a d f)

markedReceive : C.Phase → M.Direction → MarkedCode → M.Signal
markedReceive a d p = M.reopen a d (unpack p)

markedExact : ∀ a d f → markedReceive a d (markedAcquire a d f) ≡ f
markedExact a d f =
  trans (cong (M.reopen a d) (packExact (M.marked a d f))) (M.markedReopen a d f)

gaugeExact : ∀ i j x →
  P.decode (P.transport (M.unit i) (M.unit j) (P.encode x)) ≡ M.gauge i j x
gaugeExact i j x = P.transportExact (M.unit i) (M.unit j) x

coarseFine : C.Phase → M.Direction → F.CoarseFineReopening M.Signal
coarseFine a d = F.coarseFineReopening
  C.Cyclotomic3 (H.Probes × H.Probes)
  (λ f → proj₁ (markedAcquire a d f))
  (λ f → proj₂ (markedAcquire a d f))
  (λ s r → markedReceive a d (s , r))
  (λ f → markedExact a d f)

-- Existing mapTripleRoundTrip is endomorphic; the two code types differ.
mapTripleHetero : ∀ {A B : Set} (f : A → B) (g : B → A) →
  (∀ x → g (f x) ≡ x) → ∀ x → C.mapTriple g (C.mapTriple f x) ≡ x
mapTripleHetero f g e (C.triple a b c) = C.triple-ext (e a) (e b) (e c)

-- Nested triples retain the exact original cube layout.
Tree : Nat → Set → Set
Tree zero A = A
Tree (suc n) A = C.Triple (Tree n A)

mapN : ∀ {A B : Set} n → (A → B) → Tree n A → Tree n B
mapN zero f = f
mapN (suc n) f = C.mapTriple (mapN n f)

mapRound : ∀ {A B : Set} n (f : A → B) (g : B → A) →
  (∀ x → g (f x) ≡ x) → ∀ x → mapN n g (mapN n f x) ≡ x
mapRound zero f g e x = e x
mapRound (suc n) f g e x = mapTripleHetero (mapN n f) (mapN n g) (mapRound n f g e) x

-- Move the outer coordinate through the existing three axes.
push : ∀ {A : Set} n → C.Triple (Tree n A) → Tree n (C.Triple A)
push zero x = x
push (suc n) x = C.mapTriple (push n) (C.transpose2 x)

pull : ∀ {A : Set} n → Tree n (C.Triple A) → C.Triple (Tree n A)
pull zero x = x
pull (suc n) x = C.transpose2 (C.mapTriple (pull n) x)

pullPush : ∀ {A : Set} n (x : C.Triple (Tree n A)) → pull n (push n x) ≡ x
pullPush zero x = refl
pullPush (suc n) x
  rewrite mapTripleHetero (push n) (pull n) (pullPush n) (C.transpose2 x)
        | C.transpose2Involutive x = refl

pushPull : ∀ {A : Set} n (x : Tree n (C.Triple A)) → push n (pull n x) ≡ x
pushPull zero x = refl
pushPull (suc n) x
  rewrite C.transpose2Involutive (C.mapTriple (pull n) x)
        | mapTripleHetero (pull n) (push n) (pushPull n) x = refl

Field81 : Set
Field81 = Tree 4 C.Cyclotomic3

outerForward outerInverse : Field81 → Field81
outerForward f = pull 3 (mapN 3 C.forward1 (push 3 f))
outerInverse f = pull 3 (mapN 3 C.inverse1 (push 3 f))

outerExact : ∀ f → outerInverse (outerForward f) ≡ f
outerExact f
  rewrite pushPull 3 (mapN 3 C.forward1 (push 3 f))
        | mapRound 3 C.forward1 C.inverse1 C.oneDimensionalFourierInversion (push 3 f)
        | pullPush 3 f = refl

outerReverse : ∀ f → outerForward (outerInverse f) ≡ f
outerReverse f
  rewrite pushPull 3 (mapN 3 C.inverse1 (push 3 f))
        | mapRound 3 C.inverse1 C.forward1 C.oneDimensionalFourierForwardInverse (push 3 f)
        | pullPush 3 f = refl

fourier81 inverse81 : Field81 → Field81
fourier81 f = outerForward (C.mapTriple C.fourier27 f)
inverse81 f = C.mapTriple C.inverseFourier27 (outerInverse f)

fourierExact : ∀ f → inverse81 (fourier81 f) ≡ f
fourierExact f
  rewrite outerExact (C.mapTriple C.fourier27 f)
        | C.mapTripleRoundTrip C.fourier27 C.inverseFourier27 C.cubeFourierInversion f = refl

fourierReverse : ∀ f → fourier81 (inverse81 f) ≡ f
fourierReverse f
  rewrite C.mapTripleRoundTrip C.inverseFourier27 C.fourier27 C.cubeFourierForwardInverse (outerInverse f)
        | outerReverse f = refl

Code81 : Set
Code81 = Tree 4 H.Probes

acquire81 : Field81 → Code81
acquire81 f = mapN 4 P.encode (fourier81 f)

receive81 : Code81 → Field81
receive81 p = inverse81 (mapN 4 P.decode p)

read81Exact : ∀ f → receive81 (acquire81 f) ≡ f
read81Exact f = trans (cong inverse81 (mapRound 4 P.encode P.decode P.decodeExact (fourier81 f)))
  (fourierExact f)

-- No claim that the local fourth-axis coordinates are already the
-- absolute higher-root character labels. The existing E8 section/J
-- relative row relabeling remains the ambient receiver boundary.

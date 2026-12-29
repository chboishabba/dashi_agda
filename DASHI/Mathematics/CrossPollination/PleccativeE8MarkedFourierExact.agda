module DASHI.Mathematics.CrossPollination.PleccativeE8MarkedFourierExact where

-- JMD/DASHI: consume the actual #1580 marked receiver at its original
-- module path, original C3 Fourier and opposed pleccative scalar code.
-- Reuse the actual E8 arbitrary-depth tensor producer, not a duplicate.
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
import DASHI.Cognition.Teleodynamics.E8AmbientSpectralReopeningExact as Ambient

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

-- The original E8 owner already implements arbitrary-depth tensor
-- Fourier. Retire the duplicate fourth-axis construction; these
-- are aliases to the actual producer and both original inverse laws.
Field81 : Set
Field81 = Ambient.Ambient

fourier81 inverse81 : Field81 → Field81
fourier81 = Ambient.transform 4
inverse81 = Ambient.inverse 4

fourierExact : ∀ f → inverse81 (fourier81 f) ≡ f
fourierExact = Ambient.leftInverse 4

fourierReverse : ∀ f → fourier81 (inverse81 f) ≡ f
fourierReverse = Ambient.rightInverse 4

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

module DASHI.Music.ChordCorrelationConsumerExact where

-- JMD/DASHI; Forte set theory, cyclic k-deck reconstruction and
-- Fourier bispectrum retain attribution. Actual 12-note binary witnesses.
-- The source computation uses the existing ConsumerNonDescentWitness.
-- General finite enumeration remains separately executed Python evidence.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Analysis.RHFourWindowAngularC3C4SufficientConsumerExact as Joint

-- Literal shared pitch phase carrier, not an identification of RH physics.
PitchPhase : Set
PitchPhase = Joint.JointPhase

fifth : PitchPhase → PitchPhase
fifth = Joint.iterateJoint 7

Chord : Set
Chord = List Nat

append : List Nat → List Nat → List Nat
append [] ys = ys
append (x ∷ xs) ys = x ∷ append xs ys

rotate : Chord → Chord
rotate [] = []
rotate (x ∷ xs) = append xs (x ∷ [])

at : Nat → Chord → Nat
at zero [] = 0
at zero (x ∷ xs) = x
at (suc n) [] = 0
at (suc n) (x ∷ xs) = at n xs

prod : Chord → List Nat → Nat
prod x [] = 1
prod x (k ∷ ks) = at k x * prod x ks

moment : Nat → Chord → List Nat → Nat
moment zero x ks = 0
moment (suc n) x ks =
  prod x (0 ∷ ks) + moment n (rotate x) ks

correlation : Chord → List Nat → Nat
correlation = moment 12

profile : Chord → List (List Nat) → List Nat
profile x [] = []
profile x (k ∷ ks) = correlation x k ∷ profile x ks

pairOffsets : List (List Nat)
pairOffsets = (0 ∷ []) ∷ (1 ∷ []) ∷ (2 ∷ []) ∷ (3 ∷ []) ∷ (4 ∷ []) ∷ (5 ∷ []) ∷ (6 ∷ []) ∷ []

tripleOffsets : List (List Nat)
tripleOffsets = (1 ∷ 2 ∷ []) ∷ (1 ∷ 3 ∷ []) ∷ (1 ∷ 4 ∷ []) ∷ (1 ∷ 5 ∷ []) ∷ (1 ∷ 6 ∷ []) ∷ (1 ∷ 7 ∷ []) ∷ (1 ∷ 8 ∷ []) ∷ (1 ∷ 9 ∷ []) ∷ (1 ∷ 10 ∷ []) ∷ (1 ∷ 11 ∷ []) ∷ (2 ∷ 3 ∷ []) ∷ (2 ∷ 4 ∷ []) ∷ (2 ∷ 5 ∷ []) ∷ (2 ∷ 6 ∷ []) ∷ (2 ∷ 7 ∷ []) ∷ (2 ∷ 8 ∷ []) ∷ (2 ∷ 9 ∷ []) ∷ (2 ∷ 10 ∷ []) ∷ (2 ∷ 11 ∷ []) ∷ (3 ∷ 4 ∷ []) ∷ (3 ∷ 5 ∷ []) ∷ (3 ∷ 6 ∷ []) ∷ (3 ∷ 7 ∷ []) ∷ (3 ∷ 8 ∷ []) ∷ (3 ∷ 9 ∷ []) ∷ (3 ∷ 10 ∷ []) ∷ (3 ∷ 11 ∷ []) ∷ (4 ∷ 5 ∷ []) ∷ (4 ∷ 6 ∷ []) ∷ (4 ∷ 7 ∷ []) ∷ (4 ∷ 8 ∷ []) ∷ (4 ∷ 9 ∷ []) ∷ (4 ∷ 10 ∷ []) ∷ (4 ∷ 11 ∷ []) ∷ (5 ∷ 6 ∷ []) ∷ (5 ∷ 7 ∷ []) ∷ (5 ∷ 8 ∷ []) ∷ (5 ∷ 9 ∷ []) ∷ (5 ∷ 10 ∷ []) ∷ (5 ∷ 11 ∷ []) ∷ (6 ∷ 7 ∷ []) ∷ (6 ∷ 8 ∷ []) ∷ (6 ∷ 9 ∷ []) ∷ (6 ∷ 10 ∷ []) ∷ (6 ∷ 11 ∷ []) ∷ (7 ∷ 8 ∷ []) ∷ (7 ∷ 9 ∷ []) ∷ (7 ∷ 10 ∷ []) ∷ (7 ∷ 11 ∷ []) ∷ (8 ∷ 9 ∷ []) ∷ (8 ∷ 10 ∷ []) ∷ (8 ∷ 11 ∷ []) ∷ (9 ∷ 10 ∷ []) ∷ (9 ∷ 11 ∷ []) ∷ (10 ∷ 11 ∷ []) ∷ []

pair : Chord → List Nat
pair x = profile x pairOffsets

third : Chord → List Nat × List Nat
third x = pair x , profile x tripleOffsets

fourth : Chord → Nat
fourth x = correlation x (1 ∷ 2 ∷ 4 ∷ [])

left right : Chord
left = 1 ∷ 0 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []
right = 1 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []

sameThird : third left ≡ third right
sameThird = refl

leftFourth : fourth left ≡ 1
leftFourth = refl

rightFourth : fourth right ≡ 0
rightFourth = refl

differentFourth : fourth left ≡ fourth right → ⊥
differentFourth ()

thirdCollision : D.ConsumerNonDescentWitness third fourth
thirdCollision = D.consumerNonDescentWitness left right sameThird differentFourth

thirdNotSufficient : D.ConsumerSufficient third fourth → ⊥
thirdNotSufficient = D.nonDescentWitnessBlocksSufficiency thirdCollision

thirdNotFactors : D.FactorsThrough third fourth → ⊥
thirdNotFactors = D.nonDescentWitnessBlocksFactorization thirdCollision

-- The 12-length binary domain, rotation invariance and complete finite
-- catalogue/selected-coordinate optimality still need kernel proof.

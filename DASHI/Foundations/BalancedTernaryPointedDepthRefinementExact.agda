module DASHI.Foundations.BalancedTernaryPointedDepthRefinementExact where

-- Attribution: Johl Brown / DASHI, original 369 signed carrier, antipodal
-- five, recursive residual and decision-boundary programme. Classical
-- orbit/stabilizer counting: Serre, Linear Representations of Finite Groups
-- (1977), DOI 10.1007/978-1-4684-9458-7, as in the original orbit owner.
-- This extension retains the original SSP trit and orientation types.
-- Newest (highest-place) digit is prepended; removing it retains the
-- lower-place prefix. Canonical orientation is chosen from the oldest
-- nonzero digit, not from the newest. Rank-2/3 chart comparison is separate.

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.List using (List) renaming ([] to nil; _∷_ to _::_)
open import Data.Vec using (Vec; []; _∷_)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; trans)
import DASHI.Foundations.SSPTritCarrier as SSP
import DASHI.Foundations.BalancedTernaryAntipodalOrbitExact as Orbit
import DASHI.Foundations.BalancedTernaryAntipodal369OrbitHierarchyExact as Hierarchy
import DASHI.Foundations.BalancedTernaryAntipodalResidualCodecExact as Codec
import DASHI.Core.DependentRecoverableProjectionExact as Dep
import DASHI.Foundations.InverseLimitClopenRefinement as Tower
import DASHI.Analysis.ZetaIrrationalFibreCommutingSquareBidiExact as Square
import DASHI.Mathematics.NumberTheory.FiniteWeightedReindexExact as Reindex

Word : Nat → Set
Word n = Vec SSP.SSPTrit n

zeroWord : (n : Nat) → Word n
zeroWord zero = []
zeroWord (suc n) = SSP.sspZero ∷ zeroWord n

negateWord : ∀ {n} → Word n → Word n
negateWord [] = []
negateWord (t ∷ ts) = Orbit.strictAntipode t ∷ negateWord ts

-- The new direction appears only when the old class is the origin.
-- Every old noncentral class has exactly three children.
data PairClass : Nat → Set where
  newPair : ∀ {n} → PairClass (suc n)
  extendPair : ∀ {n} → PairClass n → SSP.SSPTrit → PairClass (suc n)

data Class (n : Nat) : Set where
  centre : Class n
  pair : PairClass n → Class n

Residual : ∀ {n} → Class n → Set
Residual centre = ⊤
Residual (pair _) = Codec.Orientation2

Code : Nat → Set
Code n = Σ (Class n) Residual

extendCode : ∀ {n} → SSP.SSPTrit → Code n → Code (suc n)
extendCode SSP.sspZero (centre , tt) = centre , tt
extendCode SSP.sspPosOne (centre , tt) = pair newPair , Codec.direct
extendCode SSP.sspNegOne (centre , tt) = pair newPair , Codec.counter
extendCode t (pair p , Codec.direct) = pair (extendPair p t) , Codec.direct
extendCode t (pair p , Codec.counter) =
  pair (extendPair p (Orbit.strictAntipode t)) , Codec.counter

encode : ∀ {n} → Word n → Code n
encode [] = centre , tt
encode (t ∷ ts) = extendCode t (encode ts)

decodePair : ∀ {n} → PairClass n → Codec.Orientation2 → Word n
decodePair (newPair {n}) Codec.direct = SSP.sspPosOne ∷ zeroWord n
decodePair (newPair {n}) Codec.counter = SSP.sspNegOne ∷ zeroWord n
decodePair (extendPair p t) Codec.direct = t ∷ decodePair p Codec.direct
decodePair (extendPair p t) Codec.counter =
  Orbit.strictAntipode t ∷ decodePair p Codec.counter

decode : ∀ {n} → Code n → Word n
decode {n} (centre , tt) = zeroWord n
decode (pair p , o) = decodePair p o

decodeExtend : ∀ {n} (t : SSP.SSPTrit) (c : Code n) →
  decode (extendCode t c) ≡ t ∷ decode c
decodeExtend SSP.sspZero (centre , tt) = refl
decodeExtend SSP.sspPosOne (centre , tt) = refl
decodeExtend SSP.sspNegOne (centre , tt) = refl
decodeExtend t (pair p , Codec.direct) = refl
decodeExtend t (pair p , Codec.counter)
  rewrite Orbit.strictAntipodeInvolutive t = refl

decodeEncode : ∀ {n} (xs : Word n) → decode (encode xs) ≡ xs
decodeEncode [] = refl
decodeEncode (t ∷ ts) =
  trans (decodeExtend t (encode ts)) (cong (t ∷_) (decodeEncode ts))

encodeZero : (n : Nat) → encode (zeroWord n) ≡ (centre , tt)
encodeZero zero = refl
encodeZero (suc n) rewrite encodeZero n = refl

encodePair : ∀ {n} (p : PairClass n) (o : Codec.Orientation2) →
  encode (decodePair p o) ≡ (pair p , o)
encodePair (newPair {n}) Codec.direct rewrite encodeZero n = refl
encodePair (newPair {n}) Codec.counter rewrite encodeZero n = refl
encodePair (extendPair p t) Codec.direct rewrite encodePair p Codec.direct = refl
encodePair (extendPair p t) Codec.counter
  rewrite encodePair p Codec.counter | Orbit.strictAntipodeInvolutive t = refl

encodeDecode : ∀ {n} (c : Code n) → encode (decode c) ≡ c
encodeDecode {n} (centre , tt) = encodeZero n
encodeDecode (pair p , o) = encodePair p o

flipCode : ∀ {n} → Code n → Code n
flipCode (centre , tt) = centre , tt
flipCode (pair p , Codec.direct) = pair p , Codec.counter
flipCode (pair p , Codec.counter) = pair p , Codec.direct

extendFlip : ∀ {n} (t : SSP.SSPTrit) (c : Code n) →
  extendCode (Orbit.strictAntipode t) (flipCode c) ≡ flipCode (extendCode t c)
extendFlip SSP.sspZero (centre , tt) = refl
extendFlip SSP.sspPosOne (centre , tt) = refl
extendFlip SSP.sspNegOne (centre , tt) = refl
extendFlip t (pair p , Codec.direct)
  rewrite Orbit.strictAntipodeInvolutive t = refl
extendFlip t (pair p , Codec.counter) = refl

encodeAntipode : ∀ {n} (xs : Word n) →
  encode (negateWord xs) ≡ flipCode (encode xs)
encodeAntipode [] = refl
encodeAntipode (t ∷ ts) =
  trans (cong (extendCode (Orbit.strictAntipode t)) (encodeAntipode ts))
        (extendFlip t (encode ts))

classify : ∀ {n} → Word n → Class n
classify xs = proj₁ (encode xs)

flipKeepsClass : ∀ {n} (c : Code n) → proj₁ (flipCode c) ≡ proj₁ c
flipKeepsClass (centre , tt) = refl
flipKeepsClass (pair p , Codec.direct) = refl
flipKeepsClass (pair p , Codec.counter) = refl

classifyAntipode : ∀ {n} (xs : Word n) → classify (negateWord xs) ≡ classify xs
classifyAntipode xs =
  trans (cong proj₁ (encodeAntipode xs)) (flipKeepsClass (encode xs))

rebuild : ∀ {n} (c : Code n) → (proj₁ c , proj₂ c) ≡ c
rebuild (_ , _) = refl

dependentProjection : (n : Nat) → Dep.DependentExactRecoverableProjection (Word n) (Class n)
dependentProjection n = Dep.dependentExactRecoverableProjection
  Residual classify (λ xs → proj₂ (encode xs)) (λ q r → decode (q , r))
  (λ xs → trans (cong decode (rebuild (encode xs))) (decodeEncode xs))

parent : ∀ {n} → Class (suc n) → Class n
parent centre = centre
parent (pair newPair) = centre
parent (pair (extendPair p t)) = pair p

dropNewest : ∀ {n} → Word (suc n) → Word n
dropNewest (_ ∷ ts) = ts

parentExtend : ∀ {n} (t : SSP.SSPTrit) (c : Code n) →
  parent (proj₁ (extendCode t c)) ≡ proj₁ c
parentExtend SSP.sspZero (centre , tt) = refl
parentExtend SSP.sspNegOne (centre , tt) = refl
parentExtend SSP.sspPosOne (centre , tt) = refl
parentExtend t (pair p , Codec.direct) = refl
parentExtend t (pair p , Codec.counter) = refl

depthSquare : ∀ {n} (xs : Word (suc n)) →
  parent (classify xs) ≡ classify (dropNewest xs)
depthSquare (t ∷ ts) = parentExtend t (encode ts)

depthObservationSquare : (n : Nat) →
  Square.StageCommutingSquare (Word (suc n)) (Class (suc n)) (Word n) (Class n)
depthObservationSquare n = record
  { toCoarse = classify
  ; toFine = dropNewest
  ; observeCoarse = parent
  ; observeFine = classify
  ; commute = depthSquare
  }

quotientTower : Tower.RefinementTower
quotientTower = record { State = Class ; project = λ _ → parent }

centreThread : Tower.CompatibleThread quotientTower
centreThread = record { atDepth = λ _ → centre ; compatible = λ _ → refl }

-- Exact dependent child chart; Bool labels the two centre children,
-- not truth, and not the direct/counter orientation residual.
Child : ∀ {n} → Class n → Set
Child centre = Bool
Child (pair _) = SSP.SSPTrit

joinChild : ∀ {n} (q : Class n) → Child q → Class (suc n)
joinChild centre false = centre
joinChild centre true = pair newPair
joinChild (pair p) t = pair (extendPair p t)

splitChild : ∀ {n} → Class (suc n) → Σ (Class n) Child
splitChild centre = centre , false
splitChild (pair newPair) = centre , true
splitChild (pair (extendPair p t)) = pair p , t

joinSplit : ∀ {n} (q : Class (suc n)) →
  joinChild (proj₁ (splitChild q)) (proj₂ (splitChild q)) ≡ q
joinSplit centre = refl
joinSplit (pair newPair) = refl
joinSplit (pair (extendPair p t)) = refl

splitJoin : ∀ {n} (q : Class n) (c : Child q) → splitChild (joinChild q c) ≡ (q , c)
splitJoin centre false = refl
splitJoin centre true = refl
splitJoin (pair p) t = refl

parentJoin : ∀ {n} (q : Class n) (c : Child q) → parent (joinChild q c) ≡ q
parentJoin centre false = refl
parentJoin centre true = refl
parentJoin (pair p) t = refl

parentIsSplit : ∀ {n} (q : Class (suc n)) → parent q ≡ proj₁ (splitChild q)
parentIsSplit centre = refl
parentIsSplit (pair newPair) = refl
parentIsSplit (pair (extendPair p t)) = refl

weight : ∀ {n} → Class n → Nat
weight centre = 1
weight (pair _) = 2

childEnumeration : ∀ {n} (q : Class n) → List (Child q)
childEnumeration centre = false :: true :: nil
childEnumeration (pair _) = SSP.sspNegOne :: SSP.sspZero :: SSP.sspPosOne :: nil

-- Occurrence multiplicity, not unweighted quotient counting.
localMass : ∀ {n} (q : Class n) →
  Reindex.foldNat (λ c → weight (joinChild q c)) (childEnumeration q)
  ≡ 3 * weight q
localMass centre = refl
localMass (pair p) = refl

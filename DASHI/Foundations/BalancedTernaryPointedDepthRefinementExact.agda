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
import DASHI.Foundations.Base369AddressSymmetryAndBranchGeometryExact as Branch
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


------------------------------------------------------------------------
-- Exact enumeration recurrence on the actual pair constructors.
------------------------------------------------------------------------
open import Agda.Builtin.Nat using (_+_)
open import Data.List.Base using (cartesianProductWith; map; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-cartesianProductWith⁺)
import Data.List.Relation.Unary.Any as Any
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.AllPairs.Core as AllPairs
import Data.List.Relation.Unary.Unique.Propositional as Unique
import Data.List.Relation.Unary.Unique.Propositional.Properties as UniqueP
open import Data.Empty using (⊥)
open import Data.Product using (_×_)
open import Relation.Binary.PropositionalEquality using (_≢_; sym)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Mathematics.NumberTheory.FiniteProductEnumerationExact as Product
import DASHI.Mathematics.NumberTheory.FiniteProductCardinalityExact as Card
import DASHI.Mathematics.NumberTheory.FiniteDependentPairCardinalityExact as DepCard
import DASHI.Moonshine.ClassicalHeckeWeightKSmallWordExact as Hecke
import Data.Nat.Properties as NatP

trits : List SSP.SSPTrit
trits = SSP.sspNegOne :: SSP.sspZero :: SSP.sspPosOne :: nil

tritsComplete : (t : SSP.SSPTrit) → t ∈ trits
tritsComplete SSP.sspNegOne = Any.here refl
tritsComplete SSP.sspZero = Any.there (Any.here refl)
tritsComplete SSP.sspPosOne = Any.there (Any.there (Any.here refl))

tritsUnique : Unique.Unique trits
tritsUnique =
  AllPairs._∷_ (All._∷_ (λ ()) (All._∷_ (λ ()) All.[]))
    (AllPairs._∷_ (All._∷_ (λ ()) All.[])
      (AllPairs._∷_ All.[] AllPairs.[]))

extendFlipped : ∀ {n} → SSP.SSPTrit → PairClass n → PairClass (suc n)
extendFlipped t p = extendPair p t

extendInjective : ∀ {n} {t u : SSP.SSPTrit} {p q : PairClass n} →
  extendFlipped t p ≡ extendFlipped u q → (t ≡ u) × (p ≡ q)
extendInjective refl = refl , refl

pairs : (n : Nat) → List (PairClass n)
pairs zero = nil
pairs (suc n) = newPair :: cartesianProductWith extendFlipped trits (pairs n)

pairsComplete : ∀ {n} (p : PairClass n) → p ∈ pairs n
pairsComplete newPair = Any.here refl
pairsComplete (extendPair p t) =
  Any.there (∈-cartesianProductWith⁺ extendFlipped (tritsComplete t) (pairsComplete p))

allAppend : ∀ {A : Set} {P : A → Set} {xs ys : List A} →
  All.All P xs → All.All P ys → All.All P (xs ++ ys)
allAppend All.[] b = b
allAppend (All._∷_ px a) b = All._∷_ px (allAppend a b)

newNotMapped : ∀ {n} (t : SSP.SSPTrit) (ps : List (PairClass n)) →
  All.All (λ p → newPair ≢ p) (map (extendFlipped t) ps)
newNotMapped t nil = All.[]
newNotMapped t (p :: ps) = All._∷_ (λ ()) (newNotMapped t ps)

newNotProduct : ∀ {n} (ts : List SSP.SSPTrit) (ps : List (PairClass n)) →
  All.All (λ p → newPair ≢ p) (cartesianProductWith extendFlipped ts ps)
newNotProduct nil ps = All.[]
newNotProduct (t :: ts) ps =
  allAppend (newNotMapped t ps) (newNotProduct ts ps)

pairsUnique : (n : Nat) → Unique.Unique (pairs n)
pairsUnique zero = AllPairs.[]
pairsUnique (suc n) = AllPairs._∷_ (newNotProduct trits (pairs n))
  (UniqueP.cartesianProductWith⁺ extendFlipped extendInjective tritsUnique (pairsUnique n))

pairCount : Nat → Nat
pairCount n = Reindex.listLength (pairs n)

pairCountStep : (n : Nat) → pairCount (suc n) ≡ 1 + 3 * pairCount n
pairCountStep n = cong suc
  (trans (Card.cartesianProductWithLength extendFlipped trits (pairs n))
         (NatP.*-comm (pairCount n) 3))

classes : (n : Nat) → List (Class n)
classes n = centre :: map pair (pairs n)

classesComplete : ∀ {n} (q : Class n) → q ∈ classes n
classesComplete centre = Any.here refl
classesComplete (pair p) = Any.there (Product.mapMember pair (pairsComplete p))

classCount : Nat → Nat
classCount n = Reindex.listLength (classes n)

classCountPointed : (n : Nat) → classCount n ≡ 1 + pairCount n
classCountPointed n = cong suc (DepCard.mapLength pair (pairs n))

countStepAlgebra : (a : Nat) →
  1 + 2 * (1 + 3 * a) ≡ 3 * (1 + 2 * a)
countStepAlgebra = solve 1
  (λ a → (con 1 :+ (con 2 :* (con 1 :+ (con 3 :* a)))) :=
         (con 3 :* (con 1 :+ (con 2 :* a)))) refl

rawCountExact : (n : Nat) → 1 + 2 * pairCount n ≡ Hecke.powNat 3 n
rawCountExact zero = refl
rawCountExact (suc n) =
  trans (cong (λ a → 1 + 2 * a) (pairCountStep n))
    (trans (countStepAlgebra (pairCount n))
           (cong (3 *_) (rawCountExact n)))

positiveHalfNumerator : (a : Nat) → 2 * (1 + a) ≡ (1 + 2 * a) + 1
positiveHalfNumerator = solve 1
  (λ a → (con 2 :* (con 1 :+ a)) :=
         ((con 1 :+ (con 2 :* a)) :+ con 1)) refl

centreCountExact : (n : Nat) → 2 * classCount n ≡ Hecke.powNat 3 n + 1
centreCountExact n =
  trans (cong (2 *_) (classCountPointed n))
    (trans (positiveHalfNumerator (pairCount n))
           (cong (_+ 1) (rawCountExact n)))

-- Literal alignment to the prior rank-specific count owners.
rank1Count : classCount 1 ≡ Hierarchy.antipodalClass3Count
rank1Count = refl
rank2Count : classCount 2 ≡ Orbit.antipodalClass9Count
rank2Count = refl
rank3Count : classCount 3 ≡ Orbit.antipodalClass27Count
rank3Count = refl

-- Actual rank-3 code rechart: old convention chooses first nonzero in
-- (a,b,c); new vector order is highest-place first, hence (c,b,a).
fromTriple : Orbit.TritTriple → Word 3
fromTriple (Branch.triple a b c) = c ∷ b ∷ a ∷ []

toTriple : Word 3 → Orbit.TritTriple
toTriple (c ∷ b ∷ a ∷ []) = Branch.triple a b c

tripleRoundTrip : (t : Orbit.TritTriple) → toTriple (fromTriple t) ≡ t
tripleRoundTrip (Branch.triple a b c) = refl

word3RoundTrip : (w : Word 3) → fromTriple (toTriple w) ≡ w
word3RoundTrip (c ∷ b ∷ a ∷ []) = refl


-- Transport the ORIGINAL rank-3 orientation codec, not only its counts.
oldToNew27 : Codec.AntipodalCode27 → Code 3
oldToNew27 (Codec.antipodalCode27 Orbit.centre27 tt) = centre , tt
oldToNew27 (Codec.antipodalCode27 (Orbit.firstPositive27 b c) o) =
  pair (extendPair (extendPair newPair b) c) , o
oldToNew27 (Codec.antipodalCode27 (Orbit.secondPositive27 c) o) =
  pair (extendPair newPair c) , o
oldToNew27 (Codec.antipodalCode27 Orbit.thirdPositive27 o) = pair newPair , o

newToOld27 : Code 3 → Codec.AntipodalCode27
newToOld27 (centre , tt) = Codec.antipodalCode27 Orbit.centre27 tt
newToOld27 (pair newPair , o) = Codec.antipodalCode27 Orbit.thirdPositive27 o
newToOld27 (pair (extendPair newPair c) , o) =
  Codec.antipodalCode27 (Orbit.secondPositive27 c) o
newToOld27 (pair (extendPair (extendPair newPair b) c) , o) =
  Codec.antipodalCode27 (Orbit.firstPositive27 b c) o

oldNewRoundTrip : (c : Codec.AntipodalCode27) → newToOld27 (oldToNew27 c) ≡ c
oldNewRoundTrip (Codec.antipodalCode27 Orbit.centre27 tt) = refl
oldNewRoundTrip (Codec.antipodalCode27 (Orbit.firstPositive27 b c) o) = refl
oldNewRoundTrip (Codec.antipodalCode27 (Orbit.secondPositive27 c) o) = refl
oldNewRoundTrip (Codec.antipodalCode27 Orbit.thirdPositive27 o) = refl

newOldRoundTrip : (c : Code 3) → oldToNew27 (newToOld27 c) ≡ c
newOldRoundTrip (centre , tt) = refl
newOldRoundTrip (pair newPair , o) = refl
newOldRoundTrip (pair (extendPair newPair c) , o) = refl
newOldRoundTrip (pair (extendPair (extendPair newPair b) c) , o) = refl

decode27Chart : (c : Codec.AntipodalCode27) →
  decode (oldToNew27 c) ≡ fromTriple (Codec.decode27 c)
decode27Chart (Codec.antipodalCode27 Orbit.centre27 tt) = refl
decode27Chart (Codec.antipodalCode27 (Orbit.firstPositive27 b c) Codec.direct) = refl
decode27Chart (Codec.antipodalCode27 (Orbit.firstPositive27 b c) Codec.counter) = refl
decode27Chart (Codec.antipodalCode27 (Orbit.secondPositive27 c) Codec.direct) = refl
decode27Chart (Codec.antipodalCode27 (Orbit.secondPositive27 c) Codec.counter) = refl
decode27Chart (Codec.antipodalCode27 Orbit.thirdPositive27 Codec.direct) = refl
decode27Chart (Codec.antipodalCode27 Orbit.thirdPositive27 Codec.counter) = refl

encode27Chart : (t : Orbit.TritTriple) →
  encode (fromTriple t) ≡ oldToNew27 (Codec.encode27 t)
encode27Chart t =
  trans (cong encode (sym (trans (decode27Chart (Codec.encode27 t))
    (cong fromTriple (Codec.decodeAfterEncode27 t)))))
    (encodeDecode (oldToNew27 (Codec.encode27 t)))

-- Class enumeration uniqueness follows by mapped injectivity on the
-- original unique pair list and freshness of the centre.
centreNotMapped : ∀ {n} (ps : List (PairClass n)) →
  All.All (λ q → centre ≢ q) (map pair ps)
centreNotMapped nil = All.[]
centreNotMapped (p :: ps) = All._∷_ (λ ()) (centreNotMapped ps)

pairInjective : ∀ {n} {p q : PairClass n} → pair p ≡ pair q → p ≡ q
pairInjective refl = refl

-- Prove mapped separation directly with the original AllPairs witness,
-- avoiding a dependency on a new cross-PR reindexing helper.
mapPairAll : ∀ {n} {p : PairClass n} {ps : List (PairClass n)} →
  All.All (λ q → p ≢ q) ps →
  All.All (λ q → pair p ≢ q) (map pair ps)
mapPairAll All.[] = All.[]
mapPairAll (All._∷_ neq rest) =
  All._∷_ (λ eq → neq (pairInjective eq)) (mapPairAll rest)

mapPairUnique : ∀ {n} {ps : List (PairClass n)} →
  Unique.Unique ps → Unique.Unique (map pair ps)
mapPairUnique AllPairs.[] = AllPairs.[]
mapPairUnique (AllPairs._∷_ fresh rest) =
  AllPairs._∷_ (mapPairAll fresh) (mapPairUnique rest)

classesUnique : (n : Nat) → Unique.Unique (classes n)
classesUnique n = AllPairs._∷_ (centreNotMapped (pairs n)) (mapPairUnique (pairsUnique n))


-- Count increments are the literal finite geometric-series terms.
-- This is the finite numerator payment, not a claim of a constructed Q_3
-- completion. The exact rational error is 3^n/2 at either half limit.
incrementAlgebra : (a : Nat) → 1 + 3 * a ≡ a + (1 + 2 * a)
incrementAlgebra = solve 1
  (λ a → (con 1 :+ (con 3 :* a)) :=
         (a :+ (con 1 :+ (con 2 :* a)))) refl

pairIncrement : (n : Nat) →
  pairCount (suc n) ≡ pairCount n + Hecke.powNat 3 n
pairIncrement n = trans (pairCountStep n)
  (trans (incrementAlgebra (pairCount n)) (cong (pairCount n +_) (rawCountExact n)))

classIncrement : (n : Nat) →
  classCount (suc n) ≡ classCount n + Hecke.powNat 3 n
classIncrement n = trans (classCountPointed (suc n))
  (trans (cong (1 +_) (pairIncrement n))
    (trans (sym (NatP.+-assoc 1 (pairCount n) (Hecke.powNat 3 n)))
           (cong (_+ Hecke.powNat 3 n) (sym (classCountPointed n)))))

-- Non-descent is essential: C3 translation does NOT descend through a
-- fixed-centre C2 quotient. Use the original consumer-sufficiency owner.
import DASHI.ComputerScience.BalancedTernaryC2C3DihedralCodecBridgeExact as Dihedral
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent

cycleOne : Word 1 → Word 1
cycleOne (t ∷ []) = Dihedral.cycle t ∷ []

cycleClass : Word 1 → Class 1
cycleClass xs = classify (cycleOne xs)

cycleNonDescent : Descent.ConsumerNonDescentWitness (classify {n = 1}) cycleClass
cycleNonDescent = Descent.consumerNonDescentWitness
  (SSP.sspNegOne ∷ []) (SSP.sspPosOne ∷ []) refl (λ ())

cycleDoesNotFactor : Descent.FactorsThrough (classify {n = 1}) cycleClass → ⊥
cycleDoesNotFactor = Descent.nonDescentWitnessBlocksFactorization cycleNonDescent

module DASHI.ComputerScience.HyperfabricDeferredProjectiveScaleExact where

-- Reuse the ordered product proof and actual graph. Cumulative weights
-- are denotations, not fields of the retained plan. Prime multiplicity
-- donor #1560 HyperfabricPrimeMultiplicityExact: uniqueness/divisibility.
-- No factor discovery or cryptanalytic inference.
open import DASHI.Core.Prelude
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
import Data.Vec.Base as V
import DASHI.Crypto.FiniteMLWEVectorLabExact as Lab
import DASHI.Crypto.ModularHyperfabricBranchingDAGExact as G
import DASHI.ComputerScience.HyperfabricOrderedProjectiveProductExact as P
import DASHI.Foundations.PrimorialFactorAddressConcrete as Pow
import DASHI.Core.ConsumerIndexedResidualRefinementExact as R

-- An exact finite exponent chart; the supplied base atlas is fixed for
-- the entire plan. Primality/distinctness matter for canonical discovery,
-- not for the multiplicative decoding identity below.
module Atlas {d : Nat} (bases : V.Vec Nat d) where
  Exponents : Set
  Exponents = V.Vec Nat d

  zeros : ∀ n → V.Vec Nat n
  zeros zero = V.[]
  zeros (suc n) = zero V.∷ zeros n

  add : ∀ {n} → V.Vec Nat n → V.Vec Nat n → V.Vec Nat n
  add V.[] V.[] = V.[]
  add (a V.∷ as) (b V.∷ bs) = (a + b) V.∷ add as bs

  value : ∀ {n} → V.Vec Nat n → V.Vec Nat n → Nat
  value V.[] V.[] = 1
  value (p V.∷ ps) (e V.∷ es) = Pow.pow p e * value ps es

  powAdd : ∀ p a b → Pow.pow p (a + b) ≡ Pow.pow p a * Pow.pow p b
  powAdd p zero b = sym (*-identityˡ (Pow.pow p b))
  powAdd p (suc a) b rewrite powAdd p a b =
    sym (*-assoc p (Pow.pow p a) (Pow.pow p b))

  zeroValue : ∀ {n} (ps : V.Vec Nat n) → value ps (zeros n) ≡ 1
  zeroValue V.[] = refl
  zeroValue (p V.∷ ps) rewrite zeroValue ps = refl

  valueAdd : ∀ {n} (ps a b : V.Vec Nat n) →
    value ps (add a b) ≡ value ps a * value ps b
  valueAdd V.[] V.[] V.[] = refl
  valueAdd (p V.∷ ps) (a V.∷ as) (b V.∷ bs)
    rewrite powAdd p a b | valueAdd ps as bs =
    sym (P.bothScale (Pow.pow p a) (Pow.pow p b)
      (value ps as) (value ps bs))

  decode : Exponents → Nat
  decode = value bases

  decodeAdd : ∀ a b → decode (add a b) ≡ decode a * decode b
  decodeAdd = valueAdd bases

  record EncodedFactor (g : Nat) : Set where
    constructor encoded
    field exponents : Exponents
          exactFactor : decode exponents ≡ g
  open EncodedFactor public

  module Product (source : Lab.Z5 → P.Triple) where
    module Fine = P.GraphProduct source

    -- The index is the actual compact table. Only one local factor
    -- encoding and the original references are needed per fork.
    data Plan : ∀ {n} (g : G.Graph n) → V.Vec P.Triple n → Set where
      start : Plan G.empty V.[]
      atom : ∀ {n} {g : G.Graph n} {ts : V.Vec P.Triple n}
        → Plan g ts → (a : Lab.Z5) →
        Plan (G.extend g (G.atom a)) (source a V.∷ ts)
      fork : ∀ {n} {g : G.Graph n} {ts : V.Vec P.Triple n}
        → Plan g ts → (a b : Fin n) →
        (c : P.Cross (V.lookup ts a) (V.lookup ts b)) →
        EncodedFactor (P.factor c) →
        Plan (G.extend g (G.fork a b)) (P.reduced c V.∷ ts)

    -- Materialize exponent coordinates only, not prime powers.
    exponentTable : ∀ {n} {g : G.Graph n} {ts} →
      Plan g ts → V.Vec Exponents n
    exponentTable start = V.[]
    exponentTable (atom p a) = zeros d V.∷ exponentTable p
    exponentTable (fork p a b c f) =
      let old = exponentTable p in
      add (add (V.lookup old a) (V.lookup old b)) (exponents f) V.∷ old

    exponentAt : ∀ {n} {g : G.Graph n} {ts} → Plan g ts → Fin n → Exponents
    exponentAt p i = V.lookup (exponentTable p) i

    scaleAt : ∀ {n} {g : G.Graph n} {ts} → Plan g ts → Fin n → Nat
    scaleAt p i = decode (exponentAt p i)

    -- The two child incidences contribute independently, including a=b.
    forkScale : ∀ {n} {g : G.Graph n} {ts} (p : Plan g ts)
      (a b : Fin n) (c : P.Cross (V.lookup ts a) (V.lookup ts b))
      (f : EncodedFactor (P.factor c)) →
      scaleAt (fork p a b c f) fzero ≡
        (scaleAt p a * scaleAt p b) * P.factor c
    forkScale p a b c f =
      trans (decodeAdd (add (exponentAt p a) (exponentAt p b)) (exponents f))
        (cong₂ _*_ (decodeAdd (exponentAt p a) (exponentAt p b)) (exactFactor f))

    checkedAt : ∀ {n} {g : G.Graph n} {ts} (p : Plan g ts) (i : Fin n) →
      (1 ≤ scaleAt p i) ×
      (Fine.Fine.read g i ≡ P.scale (scaleAt p i) (V.lookup ts i))
    checkedAt start ()
    checkedAt (atom p a) fzero rewrite zeroValue bases =
      ≤-refl , sym (P.scaleOne (source a))
    checkedAt (atom p a) (fsuc i) = checkedAt p i
    checkedAt (fork {ts = old} p a b c f) fzero
      with checkedAt p a | checkedAt p b
    ... | pa , ea | pb , eb =
      let joined = P.combine
            (P.entry (V.lookup old a) (scaleAt p a) pa ea)
            (P.entry (V.lookup old b) (scaleAt p b) pb eb) c
          law = forkScale p a b c f
      in subst (1 ≤_) (sym law) (P.positiveWeight joined) ,
         trans (P.exact joined) (cong (λ k → P.scale k (P.reduced c)) (sym law))
    checkedAt (fork p a b c f) (fsuc i) = checkedAt p i

    -- Full numerical reconstruction is optional, not an evaluator field.
    compactAt : ∀ {n} {g : G.Graph n} {ts} → Plan g ts → Fin n → P.Triple
    compactAt {ts = ts} p i = V.lookup ts i

    reopen : ∀ {n} {g : G.Graph n} {ts} (p : Plan g ts) i →
      Fine.Fine.read g i ≡ P.scale (scaleAt p i) (compactAt p i)
    reopen p i = proj₂ (checkedAt p i)

-- Ratio equality is a relation on charts, not equality of unnormalised
-- triples. Positive denominator is explicitly required for interpretation.
record Projective (x y : P.Triple) : Set where
  field
    xPositive : 1 ≤ P.q x
    yPositive : 1 ≤ P.q y
    ppRatio : P.pp x * P.q y ≡ P.pp y * P.q x
    pnRatio : P.pn x * P.q y ≡ P.pn y * P.q x
    tpRatio : P.tp x * P.q y ≡ P.tp y * P.q x
    tnRatio : P.tn x * P.q y ≡ P.tn y * P.q x

ratioScale : ∀ k x q → (k * x) * q ≡ x * (k * q)
ratioScale k x q = trans (P.leftScale k x q) (sym (P.rightScale k x q))

projectiveScale : ∀ k t → 1 ≤ k → 1 ≤ P.q t →
  Projective (P.scale k t) t
projectiveScale k (P.triple a b q d e) pk pq = record
  { xPositive = *-mono-≤ pk pq ; yPositive = pq
  ; ppRatio = ratioScale k a q ; pnRatio = ratioScale k b q
  ; tpRatio = ratioScale k d q ; tnRatio = ratioScale k e q }

-- For any declared projectively invariant consumer, no scale evaluation
-- is necessary on its computation path. The invariance is a premise,
-- not inferred from an arbitrary consumer's name or output type.
module Consumer {A : Set} (C : P.Triple → A)
  (invariant : ∀ x y → Projective x y → C x ≡ C y) where
  omitScale : ∀ fine compact k → 1 ≤ k → 1 ≤ P.q compact →
    fine ≡ P.scale k compact → C fine ≡ C compact
  omitScale fine compact k pk pq eq = trans (cong C eq)
    (invariant (P.scale k compact) compact (projectiveScale k compact pk pq))

-- Negative control: a full denominator consumer cannot ignore scale.
example : P.Triple
example = P.triple 2 0 3 1 0

differentDenominator : P.q (P.scale 2 example) ≡ P.q example → ⊥
differentDenominator ()

denominatorCollision : R.ConsumerRelevantCollision
  (λ (b : Bool) → example)
  (λ { false → P.q example ; true → P.q (P.scale 2 example) })
denominatorCollision = R.consumer-relevant-collision true false refl differentDenominator

compactAloneNotFull : R.ConsumerSufficient (λ (b : Bool) → example)
  (λ { false → P.q example ; true → P.q (P.scale 2 example) }) → ⊥
compactAloneNotFull = R.coarseCollisionBlocksSufficiency denominatorCollision

module DASHI.Governance.RelationalFederationLESTemporalExact where

-- DASHI downstream weld of the original Living Environment System formal
-- owners. Fixed declared node census and resource unit, arbitrary windows.
-- Transit stores are explicit node positions; never cancel a departure
-- against a later arrival without a stock receipt. No empirical claim.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
open import Data.Nat.Properties using (+-assoc; +-comm)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Vec using (Vec; []; _∷_; lookup)
open import Data.Fin using (Fin)
import Data.List as L
import DASHI.Environment.QuantitiesConservation as Q
import DASHI.Environment.SpatialTransport as S
import DASHI.Governance.RelationalFederationLESNetworkExact as N

opening : ∀ {u w n} {ns : Vec S.SpatialNode n} {ins outs} →
  N.Rows u w ns ins outs → Vec ℕ n
opening N.none = []
opening (N.more r rs) =
  Q.magnitude (Q.openingStorage (N.receipt r)) ∷ opening rs

closing : ∀ {u w n} {ns : Vec S.SpatialNode n} {ins outs} →
  N.Rows u w ns ins outs → Vec ℕ n
closing N.none = []
closing (N.more r rs) =
  Q.magnitude (Q.closingStorage (N.receipt r)) ∷ closing rs

inputs : ∀ {u w n} {ns : Vec S.SpatialNode n} {ins outs} →
  N.Rows u w ns ins outs → ℕ
inputs N.none = zero
inputs (N.more r rs) = Q.magnitude (N.outsideIn r) + inputs rs

-- Keep transformation and unaccounted residual in each original row.
otherOut : ∀ {u node w i o} → N.Row u node w i o → ℕ
otherOut r = Q.magnitude (N.outsideOut r) +
  (Q.magnitude (Q.accountedTransformation (N.receipt r)) +
   Q.magnitude (Q.unaccountedResidual (N.receipt r)))

outputs : ∀ {u w n} {ns : Vec S.SpatialNode n} {ins outs} →
  N.Rows u w ns ins outs → ℕ
outputs N.none = zero
outputs (N.more r rs) = otherOut r + outputs rs

leftSplit : ∀ {u w n} {ns : Vec S.SpatialNode n} {ins outs}
  (rs : N.Rows u w ns ins outs) →
  N.outsideLeft rs ≡ N.total (opening rs) + inputs rs
leftSplit N.none = refl
leftSplit (N.more r rs) =
  trans (cong (N.leftOf r +_) (leftSplit rs))
    (N.shuffle (Q.magnitude (Q.openingStorage (N.receipt r)))
      (Q.magnitude (N.outsideIn r)) (N.total (opening rs)) (inputs rs))

rightRow : ∀ {u node w i o} (r : N.Row u node w i o) →
  N.rightOf r ≡ Q.magnitude (Q.closingStorage (N.receipt r)) + otherOut r
rightRow r =
  trans (cong (out +_) (+-assoc end tr res))
    (trans (sym (+-assoc out end (tr + res)))
      (trans (cong (_+ (tr + res)) (+-comm out end))
        (+-assoc end out (tr + res))))
  where
    out = Q.magnitude (N.outsideOut r)
    end = Q.magnitude (Q.closingStorage (N.receipt r))
    tr = Q.magnitude (Q.accountedTransformation (N.receipt r))
    res = Q.magnitude (Q.unaccountedResidual (N.receipt r))

rightSplit : ∀ {u w n} {ns : Vec S.SpatialNode n} {ins outs}
  (rs : N.Rows u w ns ins outs) →
  N.outsideRight rs ≡ N.total (closing rs) + outputs rs
rightSplit N.none = refl
rightSplit (N.more r rs) =
  trans (cong₂ _+_ (rightRow r) (rightSplit rs))
    (N.shuffle (Q.magnitude (Q.closingStorage (N.receipt r)))
      (otherOut r) (N.total (closing rs)) (outputs rs))

record Frame (u : Q.Unit) {n : ℕ} (nodes : Vec S.SpatialNode n) : Set where
  constructor frame
  field
    time : ℕ
    stock : Vec ℕ n

open Frame public

record Period {u n} {nodes : Vec S.SpatialNode n}
  (a b : Frame u nodes) : Set where
  field
    window : S.TimeWindow
    begins : S.startsAt window ≡ time a
    ends : S.endsAt window ≡ time b
    advances : suc (time a) ≤ time b
    edges : L.List (N.Transfer u window nodes)
    rows : N.Rows u window nodes (N.incidence N.receiver edges)
                                   (N.incidence N.sender edges)
    opensExactly : opening rows ≡ stock a
    closesExactly : closing rows ≡ stock b

open Period public

-- Equality of whole vectors (not just equal total) excludes teleporting
-- stocks between sites at the window boundary.
periodBalance : ∀ {u n} {nodes : Vec S.SpatialNode n}
  {a b : Frame u nodes} (p : Period a b) →
  N.total (stock a) + inputs (rows p) ≡ N.total (stock b) + outputs (rows p)
periodBalance p =
  trans (cong (_+ inputs (rows p)) (sym (cong N.total (opensExactly p))))
    (trans (sym (leftSplit (rows p)))
      (trans (N.networkConservation (edges p) (rows p))
        (trans (rightSplit (rows p))
          (cong (_+ outputs (rows p)) (cong N.total (closesExactly p))))))

-- One declared local floor for each site, no aggregate substitution.
Above : ∀ {n} → Vec ℕ n → Vec ℕ n → Set
Above floor stocks = ∀ i → lookup floor i ≤ lookup stocks i

-- General arithmetic splice, reused by financial and temporal ledgers.
splice : (a b c i j o p : ℕ) →
  a + i ≡ b + o → b + j ≡ c + p →
  a + (i + j) ≡ c + (o + p)
splice a b c i j o p first second =
  trans (sym (+-assoc a i j))
    (trans (cong (_+ j) first)
      (trans (N.swapTail b o j)
        (trans (cong (_+ o) second)
          (trans (N.swapTail c p o) (+-assoc c o p)))))

-- Adjacent periods share the actual complete Frame, including time and
-- site stocks. Each interval carries its own independently scoped floor.
data Trace {u n} {nodes : Vec S.SpatialNode n} :
  Frame u nodes → Frame u nodes → Set where
  done : ∀ {a} → Trace a a
  next : ∀ {a b c} (p : Period a b) (floor : Vec ℕ n) →
    Above floor (stock a) → Above floor (stock b) →
    Trace b c → Trace a c

traceIn : ∀ {u n} {nodes : Vec S.SpatialNode n} {a b : Frame u nodes} →
  Trace a b → ℕ
traceIn done = zero
traceIn (next p _ _ _ ps) = inputs (rows p) + traceIn ps

traceOut : ∀ {u n} {nodes : Vec S.SpatialNode n} {a b : Frame u nodes} →
  Trace a b → ℕ
traceOut done = zero
traceOut (next p _ _ _ ps) = outputs (rows p) + traceOut ps

traceBalance : ∀ {u n} {nodes : Vec S.SpatialNode n} {a b : Frame u nodes}
  (ps : Trace a b) →
  N.total (stock a) + traceIn ps ≡ N.total (stock b) + traceOut ps
traceBalance done = refl
traceBalance {a = a} {b = c} (next {b = b} p _ _ _ ps) =
  splice (N.total (stock a)) (N.total (stock b)) (N.total (stock c))
    (inputs (rows p)) (traceIn ps) (outputs (rows p)) (traceOut ps)
    (periodBalance p) (traceBalance ps)

appendTrace : ∀ {u n} {nodes : Vec S.SpatialNode n}
  {a b c : Frame u nodes} → Trace a b → Trace b c → Trace a c
appendTrace done q = q
appendTrace (next p floor before after ps) q =
  next p floor before after (appendTrace ps q)

-- In-transit stores are explicit selected positions in this SAME census.
-- The trace already conserves these stocks; a zero terminal stock must
-- be separately demonstrated if the consumer requires all deliveries.
record TransitPositions {n : ℕ} (nodes : Vec S.SpatialNode n) : Set where
  field
    isTransit : Fin n → Set

transitClear : ∀ {u n} {nodes : Vec S.SpatialNode n} →
  TransitPositions nodes → Frame u nodes → Set
transitClear t f = ∀ i → TransitPositions.isTransit t i → lookup (stock f) i ≡ zero

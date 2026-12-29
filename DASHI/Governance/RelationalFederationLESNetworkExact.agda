module DASHI.Governance.RelationalFederationLESNetworkExact where

-- General finite directed incidence accounting over the ORIGINAL LES
-- quantities and paths. No field calibration or completeness by fiat.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-assoc; +-comm)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Vec using (Vec; []; _∷_; lookup)
import Data.List as L
import DASHI.Environment.QuantitiesConservation as Q
import DASHI.Environment.SpatialTransport as S
import DASHI.Governance.RelationalFederationLESProofSearchExact as Two

total : ∀ {n} → Vec ℕ n → ℕ
total [] = zero
total (x ∷ xs) = x + total xs

bump : ∀ {n} → Fin n → ℕ → Vec ℕ n → Vec ℕ n
bump fzero x (a ∷ as) = (x + a) ∷ as
bump (fsuc i) x (a ∷ as) = a ∷ bump i x as

zeros : (n : ℕ) → Vec ℕ n
zeros zero = []
zeros (suc n) = zero ∷ zeros n

totalZeros : (n : ℕ) → total (zeros n) ≡ zero
totalZeros zero = refl
totalZeros (suc n) = totalZeros n

totalBump : ∀ {n} (i : Fin n) (x : ℕ) (v : Vec ℕ n) →
  total (bump i x v) ≡ x + total v
totalBump fzero x (a ∷ as) = +-assoc x a (total as)
totalBump (fsuc i) x (a ∷ as) =
  trans (cong (a +_) (totalBump i x as))
    (trans (sym (+-assoc a x (total as)))
      (trans (cong (_+ total as) (+-comm a x))
        (+-assoc x a (total as))))

-- One edge object provides both endpoint incidences, not independent
-- lists whose equal totals could conceal mismatched transactions.
record Transfer {n : ℕ} (u : Q.Unit) (window : S.TimeWindow)
  (nodes : Vec S.SpatialNode n) : Set where
  field
    sender receiver : Fin n
    quantity : Q.Quantity u
    medium : S.TransportKind
    path : S.Path (lookup nodes sender) (lookup nodes receiver)
    atWindow : Two.PathAt window medium path

open Transfer

edgeTotal : ∀ {n u w} {nodes : Vec S.SpatialNode n} →
  L.List (Transfer u w nodes) → ℕ
edgeTotal L.[] = zero
edgeTotal (e L.∷ es) = Q.magnitude (quantity e) + edgeTotal es

incidence : ∀ {n u w} {nodes : Vec S.SpatialNode n} →
  (Transfer u w nodes → Fin n) →
  L.List (Transfer u w nodes) → Vec ℕ n
incidence {n} endpoint L.[] = zeros n
incidence endpoint (e L.∷ es) =
  bump (endpoint e) (Q.magnitude (quantity e)) (incidence endpoint es)

incidenceTotal : ∀ {n u w} {nodes : Vec S.SpatialNode n}
  (endpoint : Transfer u w nodes → Fin n)
  (es : L.List (Transfer u w nodes)) →
  total (incidence endpoint es) ≡ edgeTotal es
incidenceTotal {n} endpoint L.[] = totalZeros n
incidenceTotal endpoint (e L.∷ es) =
  trans (totalBump (endpoint e) (Q.magnitude (quantity e)) (incidence endpoint es))
    (cong (Q.magnitude (quantity e) +_) (incidenceTotal endpoint es))

swapTail : (a b c : ℕ) → (a + b) + c ≡ (a + c) + b
swapTail a b c =
  trans (+-assoc a b c)
    (trans (cong (a +_) (+-comm b c)) (sym (+-assoc a c b)))

shuffle : (a b c d : ℕ) → (a + b) + (c + d) ≡ (a + c) + (b + d)
shuffle a b c d =
  trans (+-assoc a b (c + d))
    (trans (cong (a +_) (sym (+-assoc b c d)))
      (trans (cong (λ x → a + (x + d)) (+-comm b c))
        (trans (cong (a +_) (+-assoc c b d))
          (sym (+-assoc a c (b + d))))))

-- Q calls these fields externalInput/externalExport at the SITE boundary.
-- Split each into outside-network amounts and incidence sums. Preserve
-- the entire original receipt including transformation and residual.
record Row (u : Q.Unit) (node : S.SpatialNode) (window : S.TimeWindow)
  (internalIn internalOut : ℕ) : Set where
  field
    receipt : Q.BalanceReceipt u
    outsideIn outsideOut : Q.Quantity u
    splitIn : Q.magnitude (Q.externalInput receipt) ≡
      Q.magnitude outsideIn + internalIn
    splitOut : Q.magnitude (Q.externalExport receipt) ≡
      Q.magnitude outsideOut + internalOut

open Row

leftOf : ∀ {u node w i o} → Row u node w i o → ℕ
leftOf r = Q.magnitude (Q.openingStorage (receipt r)) + Q.magnitude (outsideIn r)

rightOf : ∀ {u node w i o} → Row u node w i o → ℕ
rightOf r = Q.magnitude (outsideOut r) + Two.retained (receipt r)

rowBalance : ∀ {u node w i o} (r : Row u node w i o) →
  leftOf r + i ≡ rightOf r + o
rowBalance {i = i} {o = o} r =
  trans (+-assoc opening inExt i)
    (trans (cong (opening +_) (sym (splitIn r)))
      (trans (Two.localBalance (receipt r))
        (trans (cong (_+ kept) (splitOut r)) (swapTail outExt o kept))))
  where
    opening = Q.magnitude (Q.openingStorage (receipt r))
    inExt = Q.magnitude (outsideIn r)
    outExt = Q.magnitude (outsideOut r)
    kept = Two.retained (receipt r)

-- Exactly one row for every declared node position. Real-world census
-- completeness, unique physical nodes/edge IDs and provenance remain
-- separate obligations; repeated labels cannot establish identity.
data Rows (u : Q.Unit) (w : S.TimeWindow) :
  ∀ {n} → Vec S.SpatialNode n → Vec ℕ n → Vec ℕ n → Set where
  none : Rows u w [] [] []
  more : ∀ {n node i o} {ns : Vec S.SpatialNode n} {ins outs : Vec ℕ n} →
    Row u node w i o → Rows u w ns ins outs →
    Rows u w (node ∷ ns) (i ∷ ins) (o ∷ outs)

outsideLeft : ∀ {u w n} {ns : Vec S.SpatialNode n} {ins outs} →
  Rows u w ns ins outs → ℕ
outsideLeft none = zero
outsideLeft (more r rs) = leftOf r + outsideLeft rs

outsideRight : ∀ {u w n} {ns : Vec S.SpatialNode n} {ins outs} →
  Rows u w ns ins outs → ℕ
outsideRight none = zero
outsideRight (more r rs) = rightOf r + outsideRight rs

rowsBalance : ∀ {u w n} {ns : Vec S.SpatialNode n} {ins outs}
  (rs : Rows u w ns ins outs) →
  outsideLeft rs + total ins ≡ outsideRight rs + total outs
rowsBalance none = refl
rowsBalance (more {i = i} {o = o} {ins = ins} {outs = outs} r rs) =
  trans (shuffle (leftOf r) (outsideLeft rs) i (total ins))
    (trans (cong₂ _+_ (rowBalance r) (rowsBalance rs))
      (sym (shuffle (rightOf r) (outsideRight rs) o (total outs))))

sucInjective : ∀ {a b : ℕ} → suc a ≡ suc b → a ≡ b
sucInjective refl = refl

cancelLeft : (k a b : ℕ) → k + a ≡ k + b → a ≡ b
cancelLeft zero a b p = p
cancelLeft (suc k) a b p = cancelLeft k a b (sucInjective p)

cancelRight : (a b k : ℕ) → a + k ≡ b + k → a ≡ b
cancelRight a b k p =
  cancelLeft k a b (trans (+-comm k a) (trans p (+-comm b k)))

-- Any finite directed multigraph, including cycles, parallel edges and
-- self loops. Every internal amount appears exactly once in each fold.
-- This is a conservation theorem over DECLARED balanced rows and edges.
networkConservation : ∀ {n u w} {nodes : Vec S.SpatialNode n}
  (es : L.List (Transfer u w nodes))
  (rs : Rows u w nodes (incidence receiver es) (incidence sender es)) →
  outsideLeft rs ≡ outsideRight rs
networkConservation es rs =
  cancelRight (outsideLeft rs) (outsideRight rs) (edgeTotal es)
    (trans (cong (outsideLeft rs +_) (sym (incidenceTotal receiver es)))
      (trans (rowsBalance rs)
        (cong (outsideRight rs +_) (incidenceTotal sender es))))

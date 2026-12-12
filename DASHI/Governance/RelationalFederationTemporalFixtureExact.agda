module DASHI.Governance.RelationalFederationTemporalFixtureExact where

-- Synthetic phosphorus transfer through an explicit transit stock.
-- No actual location, measurement, capacity or ecological outcome.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (true)
open import Data.Nat using (ℕ; _+_; z≤n; s≤s)
open import Data.Vec using (Vec; []; _∷_)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
import Data.List as L
import DASHI.Environment.QuantitiesConservation as Q
import DASHI.Environment.SpatialTransport as S
import DASHI.Governance.RelationalFederationLESProofSearchExact as Two
import DASHI.Governance.RelationalFederationLESNetworkExact as N
import DASHI.Governance.RelationalFederationLESTemporalExact as T

src transit dst : S.SpatialNode
src = S.mkSpatialNode "synthetic-source" S.parcel "synthetic" "source" "fixture"
transit = S.mkSpatialNode "synthetic-transit" S.streamReach "synthetic" "transit" "fixture"
dst = S.mkSpatialNode "synthetic-destination" S.parcel "synthetic" "destination" "fixture"

nodes : Vec S.SpatialNode 3
nodes = src ∷ transit ∷ dst ∷ []

w0 w1 : S.TimeWindow
w0 = S.mkTimeWindow 0 1 z≤n
w1 = S.mkTimeWindow 1 2 (s≤s z≤n)

a b c : T.Frame Q.phosphorusGrams nodes
a = T.frame 0 (4 ∷ 0 ∷ 0 ∷ [])
b = T.frame 1 (1 ∷ 3 ∷ 0 ∷ [])
c = T.frame 2 (1 ∷ 0 ∷ 3 ∷ [])

edge0 : S.TransportEdge src transit
edge0 = S.mkTransportEdge S.dissolvedPhosphorus w0
  true true "synthetic path" "synthetic uncertainty"
edge1 : S.TransportEdge transit dst
edge1 = S.mkTransportEdge S.dissolvedPhosphorus w1
  true true "synthetic path" "synthetic uncertainty"

e0 : N.Transfer Q.phosphorusGrams w0 nodes
e0 = record
  { sender = fzero ; receiver = fsuc fzero ; quantity = Q.qty 3
  ; medium = S.dissolvedPhosphorus ; path = S.step edge0 S.here
  ; atWindow = Two.atStep refl refl Two.atHere }

e1 : N.Transfer Q.phosphorusGrams w1 nodes
e1 = record
  { sender = fsuc fzero ; receiver = fsuc (fsuc fzero) ; quantity = Q.qty 3
  ; medium = S.dissolvedPhosphorus ; path = S.step edge1 S.here
  ; atWindow = Two.atStep refl refl Two.atHere }

-- No outside input/output or transformation in this fixture.
mk : ∀ {node w} (op incoming outgoing cl : ℕ) →
  op + incoming ≡ outgoing + cl →
  N.Row Q.phosphorusGrams node w incoming outgoing
mk op incoming outgoing cl eq = record
  { receipt = Q.mkBalanceReceipt
      (Q.qty op) (Q.qty incoming) (Q.qty outgoing) (Q.qty cl)
      (Q.qty 0) (Q.qty 0)
      (congQuantity eq) (Q.qty 0) z≤n "synthetic" L.[]
  ; outsideIn = Q.qty 0 ; outsideOut = Q.qty 0
  ; splitIn = refl ; splitOut = refl }
  where
    open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
    open import Data.Nat.Properties using (+-identityʳ)
    congQuantity : op + incoming ≡ outgoing + cl →
      Q.qty {Q.phosphorusGrams} (op + incoming) ≡
      Q.qty (((outgoing + cl) + 0) + 0)
    congQuantity p = cong Q.qty
      (trans p (sym (trans (+-identityʳ ((outgoing + cl) + 0))
                            (+-identityʳ (outgoing + cl)))))

p0 : T.Period a b
p0 = record
  { window = w0 ; begins = refl ; ends = refl ; advances = s≤s z≤n
  ; edges = e0 L.∷ L.[]
  ; rows = N.more (mk 4 0 3 1 refl)
      (N.more (mk 0 3 0 3 refl) (N.more (mk 0 0 0 0 refl) N.none))
  ; opensExactly = refl ; closesExactly = refl }

p1 : T.Period b c
p1 = record
  { window = w1 ; begins = refl ; ends = refl ; advances = s≤s (s≤s z≤n)
  ; edges = e1 L.∷ L.[]
  ; rows = N.more (mk 1 0 0 1 refl)
      (N.more (mk 3 0 3 0 refl) (N.more (mk 0 3 0 3 refl) N.none))
  ; opensExactly = refl ; closesExactly = refl }

floor : Vec ℕ 3
floor = 1 ∷ 0 ∷ 0 ∷ []

aboveA : T.Above floor (T.stock a)
aboveA fzero = s≤s z≤n
aboveA (fsuc fzero) = z≤n
aboveA (fsuc (fsuc fzero)) = z≤n
aboveA (fsuc (fsuc (fsuc ())))

aboveB : T.Above floor (T.stock b)
aboveB fzero = s≤s z≤n
aboveB (fsuc fzero) = z≤n
aboveB (fsuc (fsuc fzero)) = z≤n
aboveB (fsuc (fsuc (fsuc ())))

aboveC : T.Above floor (T.stock c)
aboveC fzero = s≤s z≤n
aboveC (fsuc fzero) = z≤n
aboveC (fsuc (fsuc fzero)) = z≤n
aboveC (fsuc (fsuc (fsuc ())))

delayedDelivery : T.Trace a c
delayedDelivery = T.next p0 floor aboveA aboveB
  (T.next p1 floor aboveB aboveC T.done)

delayedDeliveryConserves : 4 ≡ 4
delayedDeliveryConserves = T.traceBalance delayedDelivery

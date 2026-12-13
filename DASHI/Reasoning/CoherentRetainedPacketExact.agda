module DASHI.Reasoning.CoherentRetainedPacketExact where

open import DASHI.Core.Prelude using
  ( Bool; false; true; ⊤; tt; ⊥; Σ; _×_; _,_; proj₁; proj₂
  ; _≡_; refl; sym; trans; cong )
import DASHI.Reasoning.CoherentUniversalInhabitationExact as U
import DASHI.Philosophy.CoherentExistentialCompletionExact as E
import DASHI.Philosophy.ProcessOntology as Process

------------------------------------------------------------------------
-- DASHI extension, 2026-12-13. Source-grounded packet completion.
-- Reuse the original ContextDiagram, path core, and the actual philosophy
-- FaithfulExtension / CertifiedCompletion / rootNovelty owners. See
-- Docs/roadmaps/CoherentUniversalInhabitation20261213.md for provenance.
-- Direct image of subsets, fixed-point iteration and group orbits are
-- standard mathematics. This uses membership witnesses, not powerset
-- equality or extensionality axioms. Finite algorithm / complexity proof
-- is in the analytical note; this file supplies its logical step laws.
------------------------------------------------------------------------

module PacketTheory {Context : Set} {Arrow : Context → Context → Set}
    {Fibre : Context → Set} (D : U.ContextDiagram Context Arrow Fibre) where

  SubsetFamily : Set₁
  SubsetFamily = (c : Context) → Fibre c → Set

  record CoherentPacket : Set₁ where
    field
      Member : SubsetFamily
      inhabited : (c : Context) → Σ (Fibre c) (Member c)
      forward : ∀ {c d} (a : Arrow c d) (x : Fibre c) →
        Member c x → Member d (U.transport D a x)
      backward : ∀ {c d} (a : Arrow c d) (y : Fibre d) →
        Member d y → Σ (Fibre c) (λ x →
          Member c x × (U.transport D a x ≡ y))

  open CoherentPacket public

  singletonPacket : U.UniversalExists D → CoherentPacket
  singletonPacket s = record
    { Member = λ c x → x ≡ U.choose s c
    ; inhabited = λ c → U.choose s c , refl
    ; forward = λ a x p → trans (cong (U.transport D a) p) (U.coherent s a)
    ; backward = λ {c} a y p →
        U.choose s c , (refl , trans (U.coherent s a) (sym p))
    }

  -- A selector must commute before it can recover atomic existence.
  -- Arbitrarily choosing a member at every context is not enough.
  record CoherentSelector (P : CoherentPacket) : Set where
    field
      select : (c : Context) → Fibre c
      selectedMember : (c : Context) → Member P c (select c)
      commutes : ∀ {c d} (a : Arrow c d) →
        U.transport D a (select c) ≡ select d

  selectorSection : (P : CoherentPacket) → CoherentSelector P →
    U.UniversalExists D
  selectorSection P s = record
    { choose = CoherentSelector.select s
    ; coherent = CoherentSelector.commutes s
    }

  -- One pruning step: support at every incoming arrow and retention at
  -- every outgoing arrow, on the same previous candidate family.
  Prune : SubsetFamily → SubsetFamily
  Prune S c x =
    S c x ×
    ((∀ {b} (a : Arrow b c) →
        Σ (Fibre b) (λ y → S b y × (U.transport D a y ≡ x))) ×
     (∀ {d} (a : Arrow c d) → S d (U.transport D a x)))

  prunePreservesPacket : (P : CoherentPacket) (S : SubsetFamily) →
    ((c : Context) (x : Fibre c) → Member P c x → S c x) →
    (c : Context) (x : Fibre c) → Member P c x → Prune S c x
  prunePreservesPacket P S included c x px =
    included c x px ,
    ((λ {b} a → incoming {b} a) ,
     (λ {d} a → included d (U.transport D a x) (forward P a x px)))
    where
      incoming : ∀ {b} (a : Arrow b c) →
        Σ (Fibre b) (λ y → S b y × (U.transport D a y ≡ x))
      incoming {b} a with backward P a x px
      ... | y , (py , eq) = y , (included b y py , eq)

  stableIsPacket : (S : SubsetFamily) →
    ((c : Context) → Σ (Fibre c) (S c)) →
    ((c : Context) (x : Fibre c) → S c x → Prune S c x) →
    CoherentPacket
  stableIsPacket S nonempty stable = record
    { Member = S
    ; inhabited = nonempty
    ; forward = λ {c} a x px → proj₂ (proj₂ (stable c x px)) a
    ; backward = λ {c} {d} a y py → proj₁ (proj₂ (stable d y py)) a
    }

------------------------------------------------------------------------
-- Root-core strengthening: no individual return need be injective.
-- Only the parallel path values of the proposed root inhabitant have
-- to be distinguished by the FAMILY of all admitted return transports.
------------------------------------------------------------------------

module JointReturns {Context : Set} {Arrow : Context → Context → Set}
    {Fibre : Context → Set}
    (D : U.ContextDiagram Context Arrow Fibre) (root : Context)
    (out : (c : Context) → U.TransportPath Arrow root c)
    (x : Fibre root)
    (separates : ∀ {c} (p q : U.TransportPath Arrow root c) →
      ((back : U.TransportPath Arrow c root) →
        U.pathMap D back (U.pathMap D p x) ≡
        U.pathMap D back (U.pathMap D q x)) →
      U.pathMap D p x ≡ U.pathMap D q x) where

  parallelAgree : U.RetainedCore.LoopFixed D root x →
    ∀ {c} (p q : U.TransportPath Arrow root c) →
    U.pathMap D p x ≡ U.pathMap D q x
  parallelAgree fixed p q =
    separates p q (λ back →
      trans
        (trans (sym (U.appendPathLaw D p back x))
          (fixed (U.appendPath p back)))
        (sym (trans (sym (U.appendPathLaw D q back x))
          (fixed (U.appendPath q back)))))

  restore : U.RetainedCore.LoopFixed D root x → U.UniversalExists D
  restore fixed =
    U.rootFromPathAgreement {D = D} root out x (parallelAgree fixed)

  restoreRoot : (fixed : U.RetainedCore.LoopFixed D root x) →
    U.choose (restore fixed) root ≡ x
  restoreRoot fixed =
    U.rootFromPathAgreementAtRoot {D = D} root out x (parallelAgree fixed)

------------------------------------------------------------------------
-- Literal binary/ternary bridge: each sign decodes to its actual
-- nonempty constituent subset, and every transport is its direct image.
-- Neutral is the two-constituent packet, not a selected old sign.
------------------------------------------------------------------------

module B = PacketTheory U.binaryCycle

binaryCompound : B.CoherentPacket
binaryCompound = record
  { Member = λ c x → ⊤
  ; inhabited = λ c → false , tt
  ; forward = λ a x p → tt
  ; backward = λ a y p →
      U.cycleMap a y , (tt , U.binaryEdgeInvolutive a y)
  }

binaryCompoundNoSelector : B.CoherentSelector binaryCompound → ⊥
binaryCompoundNoSelector s =
  U.noBinaryUniversalExistence (B.selectorSection binaryCompound s)

signMember : U.Sign → Bool → Set
signMember U.negative x = x ≡ false
signMember U.positive x = x ≡ true
signMember U.neutral x = ⊤

signNonempty : (z : U.Sign) → Σ Bool (signMember z)
signNonempty U.negative = false , refl
signNonempty U.positive = true , refl
signNonempty U.neutral = false , tt

signForward : ∀ {c d} (a : U.CycleArrow c d)
  (z : U.Sign) (x : Bool) →
  signMember z x →
  signMember (U.ternaryMap a z) (U.cycleMap a x)
signForward U.ab z x p = p
signForward U.bc z x p = p
signForward U.ca U.negative x p = cong U.flip p
signForward U.ca U.positive x p = cong U.flip p
signForward U.ca U.neutral x p = tt

signBackward : ∀ {c d} (a : U.CycleArrow c d)
  (z : U.Sign) (y : Bool) →
  signMember (U.ternaryMap a z) y →
  Σ Bool (λ x → signMember z x × (U.cycleMap a x ≡ y))
signBackward U.ab z y p = y , (p , refl)
signBackward U.bc z y p = y , (p , refl)
signBackward U.ca U.negative y p =
  U.flip y , (cong U.flip p , U.binaryEdgeInvolutive U.ca y)
signBackward U.ca U.positive y p =
  U.flip y , (cong U.flip p , U.binaryEdgeInvolutive U.ca y)
signBackward U.ca U.neutral y p =
  U.flip y , (tt , U.binaryEdgeInvolutive U.ca y)

-- An actual typed evidence value replacing the unit admissibility
-- placeholder in the existing formal completion. This certifies the
-- source packet semantics ONLY, not physical or philosophical authority.
record BinaryPacketAdmissibility : Set where
  field
    nonempty : (z : U.Sign) → Σ Bool (signMember z)
    directImageForward : ∀ {c d} (a : U.CycleArrow c d)
      (z : U.Sign) (x : Bool) →
      signMember z x →
      signMember (U.ternaryMap a z) (U.cycleMap a x)
    directImageBackward : ∀ {c d} (a : U.CycleArrow c d)
      (z : U.Sign) (y : Bool) →
      signMember (U.ternaryMap a z) y →
      Σ Bool (λ x → signMember z x × (U.cycleMap a x ≡ y))
    neutralRetainsFalse : signMember U.neutral false
    neutralRetainsTrue : signMember U.neutral true

binaryPacketEvidence : BinaryPacketAdmissibility
binaryPacketEvidence = record
  { nonempty = signNonempty
  ; directImageForward = signForward
  ; directImageBackward = signBackward
  ; neutralRetainsFalse = tt
  ; neutralRetainsTrue = tt
  }

binaryTernaryPacketCompletion :
  E.BT.CertifiedCompletion BinaryPacketAdmissibility Process.AbsenceKind
binaryTernaryPacketCompletion = record
  { extension = E.binaryTernaryEmbedding
  ; oldObstruction = U.noBinaryUniversalExistence
  ; newInhabitant = U.neutralUniversal
  ; admissibilityEvidence = binaryPacketEvidence
  ; retainedResidual = Process.formalObstruction
  }

-- The original lossy return control does not even have a coherent packet.
module L = PacketTheory U.lossDiagram

lossNoPacket : L.CoherentPacket → ⊥
lossNoPacket p with L.inhabited p U.origin
... | tt , member with L.backward p U.sendFalse true
      (L.forward p U.sendTrue tt member)
... | tt , (pre , eq) = U.falseNotTrue eq

------------------------------------------------------------------------
-- Least source-generated coherent packet (reversible-path case).
-- Reuse the existing path and packet owners. No finiteness assumption.
-- Unlike stable pruning, this grows only from an explicitly selected
-- source seed. Return paths must actually undo the edge on its target
-- fibre; reachability alone is insufficient (lossNoPacket above).
------------------------------------------------------------------------
module RootOrbit {Context : Set} {Arrow : Context → Context → Set}
    {Fibre : Context → Set}
    (D : U.ContextDiagram Context Arrow Fibre)
    (root : Context) (seed : Fibre root)
    (out : (c : Context) → U.TransportPath Arrow root c)
    (back : ∀ {c d} → Arrow c d → U.TransportPath Arrow d c)
    (undo : ∀ {c d} (a : Arrow c d) (y : Fibre d) →
      U.transport D a (U.pathMap D (back a) y) ≡ y) where

  module P = PacketTheory D

  Reach : P.SubsetFamily
  Reach c x = Σ (U.TransportPath Arrow root c)
    (λ p → U.pathMap D p seed ≡ x)

  rootMember : Reach root seed
  rootMember = U.stay , refl

  transportReach : ∀ {c d} (a : Arrow c d) (x : Fibre c) →
    Reach c x → Reach d (U.transport D a x)
  transportReach a x (p , eq) =
    U.extendPath p a ,
      trans (U.extendPathLaw D p a seed) (cong (U.transport D a) eq)

  reachAlong : ∀ {c d} (p : U.TransportPath Arrow c d) (x : Fibre c) →
    Reach c x → Reach d (U.pathMap D p x)
  reachAlong U.stay x h = h
  reachAlong (U.step a p) x h =
    reachAlong p (U.transport D a x) (transportReach a x h)

  generatedPacket : P.CoherentPacket
  generatedPacket = record
    { Member = Reach
    ; inhabited = λ c → U.pathMap D (out c) seed , (out c , refl)
    ; forward = transportReach
    ; backward = λ a y h →
        U.pathMap D (back a) y ,
        (reachAlong (back a) y h , undo a y)
    }

  memberAlong : (Q : P.CoherentPacket) → ∀ {c d}
    (p : U.TransportPath Arrow c d) (x : Fibre c) →
    P.Member Q c x → P.Member Q d (U.pathMap D p x)
  memberAlong Q U.stay x h = h
  memberAlong Q (U.step a p) x h =
    memberAlong Q p (U.transport D a x) (P.forward Q a x h)

  -- Least by membership inclusion, not by cardinality or proof equality.
  least : (Q : P.CoherentPacket) → P.Member Q root seed →
    (c : Context) (x : Fibre c) → Reach c x → P.Member Q c x
  least Q h c x (p , refl) = memberAlong Q p seed h

  -- Exact path witnesses provide a genealogy for every member.
  -- This is not an efficient search theorem for arbitrary infinite graphs.

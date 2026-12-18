module DASHI.Reasoning.CoherentRetainedPacketExact where

open import DASHI.Core.Prelude using
  ( Nat; zero; suc; Bool; false; true; ⊤; tt; ⊥; Σ; _⊎_; inj₁; inj₂; _×_; _,_; proj₁; proj₂
  ; _≡_; refl; sym; trans; cong; subst )
import DASHI.Reasoning.CoherentUniversalInhabitationExact as U
import DASHI.Philosophy.CoherentExistentialCompletionExact as E
import DASHI.Philosophy.ProcessOntology as Process
import DASHI.Core.ConsumerDescentMinimalObserverExact as C
import DASHI.Core.ObserverFactorizedRefinementExact as F
import DASHI.Core.SectionedProjectionProvenanceBridgeExact as S
import DASHI.Core.QueryFactorisationSufficiency as Q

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

------------------------------------------------------------------------
-- Consumer descent of the ACTUAL packet. Existing FactorsThrough,
-- ConsumerSufficient and natural-path laws are the owners.
-- Source: ConsumerDescentMinimalObserverExact (Blackwell 1953,
-- DOI 10.1214/aoms/1177729032; Cousot & Cousot 1977,
-- DOI 10.1145/512950.512973) and FactorsThroughCompletenessExact
-- (Giacobazzi, Ranzato, Scozzari, DOI 10.1145/333979.333989).
-- These are native direct-image laws, not imported statistical claims.
------------------------------------------------------------------------
module ConsumerImage {Context : Set} {Arrow : Context → Context → Set}
    {Fine Code : Context → Set}
    (D : U.ContextDiagram Context Arrow Fine)
    (H : U.ContextDiagram Context Arrow Code)
    (project : (c : Context) → Fine c → Code c)
    (commute : ∀ {c d} (a : Arrow c d) (x : Fine c) →
      U.transport H a (project c x) ≡ project d (U.transport D a x)) where

  module A = PacketTheory D
  module B = PacketTheory H
  module M = E.Comparison D H

  natural : M.NaturalMap
  natural = record { forward = project ; commutes = commute }

  Image : A.SubsetFamily → B.SubsetFamily
  Image P c z = Σ (Fine c) (λ x → P c x × (project c x ≡ z))

  -- Direct image preserves BOTH directions of coherent packet transport.
  imagePacket : A.CoherentPacket → B.CoherentPacket
  imagePacket P = record
    { Member = Image (A.Member P)
    ; inhabited = inhabit
    ; forward = push
    ; backward = pull }
    where
      inhabit : (c : Context) → Σ (Code c) (Image (A.Member P) c)
      inhabit c with A.inhabited P c
      ... | x , h = project c x , (x , (h , refl))

      push : ∀ {c d} (a : Arrow c d) (z : Code c) →
        Image (A.Member P) c z → Image (A.Member P) d (U.transport H a z)
      push a z (x , (h , eq)) =
        U.transport D a x , (A.forward P a x h ,
          trans (sym (commute a x)) (cong (U.transport H a) eq))

      pull : ∀ {c d} (a : Arrow c d) (z : Code d) →
        Image (A.Member P) d z →
        Σ (Code c) (λ w → Image (A.Member P) c w × (U.transport H a w ≡ z))
      pull {c} {d} a z (y , (h , eq)) with A.backward P a y h
      ... | x , (hx , xy) = project c x ,
        ((x , (hx , refl)) , trans (commute a x)
          (trans (cong (project d) xy) eq))

  -- Forward root generation commutes with projection before any
  -- reversibility assumption. Each coarse path has an actual fine
  -- antecedent, rather than a manufactured coarse witness.
  module Root (root : Context) (seed : Fine root) where
    FineReach : A.SubsetFamily
    FineReach c x = Σ (U.TransportPath Arrow root c)
      (λ p → U.pathMap D p seed ≡ x)

    CodeReach : B.SubsetFamily
    CodeReach c z = Σ (U.TransportPath Arrow root c)
      (λ p → U.pathMap H p (project root seed) ≡ z)

    imageToReach : (c : Context) (z : Code c) →
      Image FineReach c z → CodeReach c z
    imageToReach c z (x , ((p , eq) , seen)) =
      p , trans (M.naturalPath natural p seed)
        (trans (cong (project c) eq) seen)

    reachToImage : (c : Context) (z : Code c) →
      CodeReach c z → Image FineReach c z
    reachToImage c z (p , eq) =
      U.pathMap D p seed , ((p , refl) ,
        trans (sym (M.naturalPath natural p seed)) eq)

    -- Thus a generated packet, when coherent, remains least among
    -- coarse coherent packets containing its observed root.
    coarseLeast : (P : B.CoherentPacket) → B.Member P root (project root seed) →
      (c : Context) (z : Code c) → CodeReach c z → B.Member P c z
    coarseLeast P h c z (p , refl) = along p (project root seed) h
      where
        along : ∀ {a b} (q : U.TransportPath Arrow a b) (x : Code a) →
          B.Member P a x → B.Member P b (U.pathMap H q x)
        along U.stay x hx = hx
        along (U.step a q) x hx =
          along q (U.transport H a x) (B.forward P a x hx)

  -- A selector of an image is not automatically an atomic fine section.
  -- Only packet-relative separation is required, not global injectivity.
  liftSelector : (P : A.CoherentPacket) →
    ((c : Context) (x y : Fine c) → A.Member P c x → A.Member P c y →
      project c x ≡ project c y → x ≡ y) →
    B.CoherentSelector (imagePacket P) → A.CoherentSelector P
  liftSelector P separates s = record
    { select = chosen
    ; selectedMember = member
    ; commutes = λ {c} {d} a →
        separates d (U.transport D a (chosen c)) (chosen d)
          (A.forward P a (chosen c) (member c)) (member d)
          (trans (sym (commute a (chosen c)))
            (trans (cong (U.transport H a) (seen c))
              (trans (B.CoherentSelector.commutes s a) (sym (seen d))))) }
    where
      witness : (c : Context) → Image (A.Member P) c (B.CoherentSelector.select s c)
      witness = B.CoherentSelector.selectedMember s
      chosen : (c : Context) → Fine c
      chosen c = proj₁ (witness c)
      member : (c : Context) → A.Member P c (chosen c)
      member c = proj₁ (proj₂ (witness c))
      seen : (c : Context) → project c (chosen c) ≡ B.CoherentSelector.select s c
      seen c = proj₂ (proj₂ (witness c))

  -- All future transported terminal consumers factor through this
  -- SAME diagram, not through a separately assumed observer.
  module FutureQueries {Outcome : Context → Set}
      (consumer : (c : Context) → Fine c → Outcome c)
      (factor : (c : Context) → C.FactorsThrough (project c) (consumer c))
      (start : Context) where

    Query : Set
    Query = Σ Context (U.TransportPath Arrow start)

    questions : Q.InquiryQuestionFamily (Fine start) Query
    questions = Q.inquiryQuestionFamily (λ q → Outcome (proj₁ q))
      (λ { (d , p) x → consumer d (U.pathMap D p x) })

    sufficient : Q.StaticSufficient questions (project start)
    sufficient = Q.staticSufficient λ { (d , p) →
      Q.factorsThrough (λ z → F.factor (factor d) (U.pathMap H p z))
        (λ x → trans (F.factorizes (factor d) (U.pathMap D p x))
          (cong (F.factor (factor d)) (sym (M.naturalPath natural p x)))) }

-- Construct the coarse diagram from the ORIGINAL FactorsThrough
-- witnesses for each edge. Sectioned fibre-constancy supplies these
-- constructively; no choice of representatives is hidden.
module FactorDiagram {Context : Set} {Arrow : Context → Context → Set}
    {Fine Code : Context → Set}
    (D : U.ContextDiagram Context Arrow Fine)
    (project : (c : Context) → Fine c → Code c)
    (factor : ∀ {c d} (a : Arrow c d) →
      C.FactorsThrough (project c) (λ x → project d (U.transport D a x))) where

  coarse : U.ContextDiagram Context Arrow Code
  coarse = record { transport = λ a → F.factor (factor a) }

  module Descended = ConsumerImage D coarse project
    (λ a x → sym (F.factorizes (factor a) x))

module SufficientDiagram {Context : Set} {Arrow : Context → Context → Set}
    {Fine Code : Context → Set}
    (D : U.ContextDiagram Context Arrow Fine)
    (projection : (c : Context) → S.SectionedProjection (Fine c) (Code c))
    (safe : ∀ {c d} (a : Arrow c d) →
      C.ConsumerSufficient (S.project (projection c))
        (λ x → S.project (projection d) (U.transport D a x))) where

  module Descended = FactorDiagram D (λ c → S.project (projection c))
    (λ {c} {d} a → C.sectionedFibreConstantFactors (projection c)
      (λ x → S.project (projection d) (U.transport D a x)) (safe a))

-- Actual binary obstruction: the constant consumer is dynamically
-- sufficient, but its quotient selector cannot reopen the fine packet.
module BinaryConsumer where
  module D = FactorDiagram U.binaryCycle (λ _ _ → tt)
    (λ _ → F.factorizedRefinement (λ _ → tt) (λ _ → refl))

  visiblePacket : D.Descended.B.CoherentPacket
  visiblePacket = D.Descended.imagePacket binaryCompound

  visibleSelector : D.Descended.B.CoherentSelector visiblePacket
  visibleSelector = record
    { select = λ _ → tt
    ; selectedMember = λ _ → false , (tt , refl)
    ; commutes = λ _ → refl }

  noFineSelector : D.Descended.A.CoherentSelector binaryCompound → ⊥
  noFineSelector = binaryCompoundNoSelector

  noPacketSeparation :
    ((c : U.Corner) (x y : Bool) → B.Member binaryCompound c x →
      B.Member binaryCompound c y → tt ≡ tt → x ≡ y) → ⊥
  noPacketSeparation separates =
    binaryCompoundNoSelector
      (D.Descended.liftSelector binaryCompound separates visibleSelector)

------------------------------------------------------------------------
-- Irreversible acquisition: reuse Prune; a seed may have alternative
-- incoming witnesses. Coherent packets are closed under union, not
-- arbitrary intersection. Least completion is not always inhabited.
------------------------------------------------------------------------
module SeededAcquisition {Context : Set} {Arrow : Context → Context → Set}
    {Fibre : Context → Set} (D : U.ContextDiagram Context Arrow Fibre)
    (root : Context) (seed : Fibre root) where

  module P = PacketTheory D

  Includes : P.SubsetFamily → P.SubsetFamily → Set
  Includes X Y = (c : Context) (x : Fibre c) → X c x → Y c x

  record Seeded : Set₁ where
    field
      packet : P.CoherentPacket
      seedMember : P.Member packet root seed
  open Seeded public

  Least : Seeded → Set₁
  Least s = (q : Seeded) → Includes (P.Member (packet s)) (P.Member (packet q))

  unionPacket : P.CoherentPacket → P.CoherentPacket → P.CoherentPacket
  unionPacket A B = record
    { Member = λ c x → P.Member A c x ⊎ P.Member B c x
    ; inhabited = λ c → proj₁ (P.inhabited A c) , inj₁ (proj₂ (P.inhabited A c))
    ; forward = λ { a x (inj₁ h) → inj₁ (P.forward A a x h)
                   ; a x (inj₂ h) → inj₂ (P.forward B a x h) }
    ; backward = back }
    where
      back : ∀ {c d} (a : Arrow c d) (y : Fibre d) →
        (P.Member A d y ⊎ P.Member B d y) →
        Σ (Fibre c) (λ x → (P.Member A c x ⊎ P.Member B c x) ×
          (U.transport D a x ≡ y))
      back a y (inj₁ h) with P.backward A a y h
      ... | x , (hx , eq) = x , (inj₁ hx , eq)
      back a y (inj₂ h) with P.backward B a y h
      ... | x , (hx , eq) = x , (inj₂ hx , eq)

  -- A stable pruning result is a greatest packet within its initial
  -- candidate whenever it contains the seed and inhabits every fibre.
  rounds : Nat → P.SubsetFamily → P.SubsetFamily
  rounds zero X = X
  rounds (suc n) X = P.Prune (rounds n X)

  survives : (n : Nat) (X : P.SubsetFamily) (s : Seeded) →
    Includes (P.Member (packet s)) X →
    Includes (P.Member (packet s)) (rounds n X)
  survives zero X s h = h
  survives (suc n) X s h =
    P.prunePreservesPacket (packet s) (rounds n X) (survives n X s h)

  seedDeleted : (n : Nat) (X : P.SubsetFamily) →
    (rounds n X root seed → ⊥) → (s : Seeded) →
    Includes (P.Member (packet s)) X → ⊥
  seedDeleted n X absent s h = absent (survives n X s h root seed (seedMember s))

  roundsContained : (n : Nat) (X : P.SubsetFamily) →
    Includes (rounds n X) X
  roundsContained zero X c x h = h
  roundsContained (suc n) X c x h = roundsContained n X c x (proj₁ h)

  stableGreatest : (n : Nat) (X : P.SubsetFamily) →
    ((c : Context) → Σ (Fibre c) (rounds n X c)) →
    Includes (rounds n X) (P.Prune (rounds n X)) →
    rounds n X root seed → Seeded
  stableGreatest n X nonempty stable seedOK = record
    { packet = P.stableIsPacket (rounds n X) nonempty stable
    ; seedMember = seedOK }

  greatestContains : (n : Nat) (X : P.SubsetFamily) →
    (nonempty : (c : Context) → Σ (Fibre c) (rounds n X c)) →
    (stable : Includes (rounds n X) (P.Prune (rounds n X))) →
    (seedOK : rounds n X root seed) →
    (s : Seeded) → Includes (P.Member (packet s)) X →
    Includes (P.Member (packet s))
      (P.Member (packet (stableGreatest n X nonempty stable seedOK)))
  greatestContains n X nonempty stable seedOK s h = survives n X s h

  -- Constructive mandatory core: intersection over all seeded packets.
  -- It lives in Set1 because it quantifies over Set1 packet witnesses.
  Mandatory : (c : Context) → Fibre c → Set₁
  Mandatory c x = (s : Seeded) → P.Member (packet s) c x

  leastIsMandatory : (s : Seeded) → Least s → (c : Context) (x : Fibre c) →
    P.Member (packet s) c x → Mandatory c x
  leastIsMandatory s least c x h q = least q c x h

  mandatoryInAny : (s : Seeded) → (c : Context) (x : Fibre c) →
    Mandatory c x → P.Member (packet s) c x
  mandatoryInAny s c x h = h s

------------------------------------------------------------------------
-- Exact finite obstruction to least seeded completion:
-- two parallel sends. Seed forces both target values, which requires
-- either of two alternative preimages. Neither alternative is mandatory.
------------------------------------------------------------------------
module AlternativePreimages where

  data Context : Set where source target : Context
  data Arrow : Context → Context → Set where
    first second : Arrow source target

  data Origin : Set where seed left right : Origin

  Fibre : Context → Set
  Fibre source = Origin
  Fibre target = Bool

  send : ∀ {c d} → Arrow c d → Fibre c → Fibre d
  send first seed = false
  send first left = true
  send first right = true
  send second seed = true
  send second left = false
  send second right = false

  diagram : U.ContextDiagram Context Arrow Fibre
  diagram = record { transport = send }

  module A = SeededAcquisition diagram source seed
  module P = A.P

  memberLeft : P.SubsetFamily
  memberLeft source seed = ⊤
  memberLeft source left = ⊤
  memberLeft source right = ⊥
  memberLeft target x = ⊤

  memberRight : P.SubsetFamily
  memberRight source seed = ⊤
  memberRight source left = ⊥
  memberRight source right = ⊤
  memberRight target x = ⊤

  packetLeft : P.CoherentPacket
  packetLeft = record
    { Member = memberLeft
    ; inhabited = λ { source → seed , tt ; target → false , tt }
    ; forward = λ { first x h → tt ; second x h → tt }
    ; backward = λ { first false h → seed , (tt , refl)
                   ; first true h → left , (tt , refl)
                   ; second false h → left , (tt , refl)
                   ; second true h → seed , (tt , refl) } }

  packetRight : P.CoherentPacket
  packetRight = record
    { Member = memberRight
    ; inhabited = λ { source → seed , tt ; target → false , tt }
    ; forward = λ { first x h → tt ; second x h → tt }
    ; backward = λ { first false h → seed , (tt , refl)
                   ; first true h → right , (tt , refl)
                   ; second false h → right , (tt , refl)
                   ; second true h → seed , (tt , refl) } }

  seededLeft seededRight : A.Seeded
  seededLeft = record { packet = packetLeft ; seedMember = tt }
  seededRight = record { packet = packetRight ; seedMember = tt }

  noLeast : (s : A.Seeded) → A.Least s → ⊥
  noLeast s least with P.backward (A.packet s) first true
    (P.forward (A.packet s) second seed (A.seedMember s))
  ... | seed , (h , ())
  ... | left , (h , eq) = least seededRight source left h
  ... | right , (h , eq) = least seededLeft source right h


------------------------------------------------------------------------
-- Exact acquisition on a coarse carrier. Forward FactorsThrough is
-- insufficient for inverse-image coherence: every coarse predecessor
-- must lift to an actual predecessor of the particular target.
-- With this edge lifting law, pruning commutes with pullback.
------------------------------------------------------------------------
module FibreCompleteImage {Context : Set} {Arrow : Context → Context → Set}
    {Fine Code : Context → Set}
    (D : U.ContextDiagram Context Arrow Fine)
    (H : U.ContextDiagram Context Arrow Code)
    (project : (c : Context) → Fine c → Code c)
    (commute : ∀ {c d} (a : Arrow c d) (x : Fine c) →
      U.transport H a (project c x) ≡ project d (U.transport D a x))
    (cover : (c : Context) (z : Code c) →
      Σ (Fine c) (λ x → project c x ≡ z))
    (lift : ∀ {c d} (a : Arrow c d) (z : Code c) (y : Fine d) →
      U.transport H a z ≡ project d y →
      Σ (Fine c) (λ x → (project c x ≡ z) × (U.transport D a x ≡ y))) where

  module A = PacketTheory D
  module B = PacketTheory H

  Pull : B.SubsetFamily → A.SubsetFamily
  Pull P c x = P c (project c x)

  -- Pruning inclusion in this direction needs only naturality;
  -- the reverse direction below is the additional lifting obligation.
  pruneTo : (P : B.SubsetFamily) (c : Context) (x : Fine c) →
    A.Prune (Pull P) c x → Pull (B.Prune P) c x
  pruneTo P c x (hx , (incoming , outgoing)) =
    hx , ((λ {b} a → pre a) , (λ {d} a →
      subst (P d) (sym (commute a x)) (outgoing a)))
    where
      pre : ∀ {b} (a : Arrow b c) →
        Σ (Code b) (λ z → P b z × (U.transport H a z ≡ project c x))
      pre {b} a with incoming a
      ... | y , (hy , eq) = project b y ,
        (hy , trans (commute a y) (cong (project c) eq))

  pruneFrom : (P : B.SubsetFamily) (c : Context) (x : Fine c) →
    Pull (B.Prune P) c x → A.Prune (Pull P) c x
  pruneFrom P c x (hx , (incoming , outgoing)) =
    hx , ((λ {b} a → pre a) , (λ {d} a →
      subst (P d) (commute a x) (outgoing a)))
    where
      pre : ∀ {b} (a : Arrow b c) →
        Σ (Fine b) (λ y → Pull P b y × (U.transport D a y ≡ x))
      pre {b} a with incoming a
      ... | z , (hz , eq) with lift a z x eq
      ... | y , (seen , transported) =
        y , (subst (P b) (sym seen) hz , transported)

  pullPacket : B.CoherentPacket → A.CoherentPacket
  pullPacket P = A.stableIsPacket (Pull (B.Member P)) inhabit
    (λ c x h → pruneFrom (B.Member P) c x
      (B.prunePreservesPacket P (B.Member P) (λ _ _ p → p) c (project c x) h))
    where
      inhabit : (c : Context) → Σ (Fine c) (Pull (B.Member P) c)
      inhabit c with B.inhabited P c
      ... | z , hz with cover c z
      ... | x , eq = x , subst (B.Member P c) (sym eq) hz

-- The earlier loss diagram supplies the actual negative control:
-- projection to a singleton commutes, but cannot lift the missing
-- predecessor of true under sendFalse.
module LossConsumer where
  module D = FactorDiagram U.lossDiagram (λ _ _ → tt)
    (λ _ → F.factorizedRefinement (λ _ → tt) (λ _ → refl))

  coarseSection : U.UniversalExists D.coarse
  coarseSection = record { choose = λ _ → tt ; coherent = λ _ → refl }

  coarsePacket : D.Descended.B.CoherentPacket
  coarsePacket = D.Descended.B.singletonPacket coarseSection

  noLift : ((z : ⊤) (y : Bool) →
    Σ ⊤ (λ x → U.transport U.lossDiagram U.sendFalse x ≡ y)) → ⊥
  noLift lift with lift tt true
  ... | tt , ()


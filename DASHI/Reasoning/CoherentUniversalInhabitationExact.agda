module DASHI.Reasoning.CoherentUniversalInhabitationExact where

open import Agda.Primitive using (Level)
open import DASHI.Core.Prelude using
  ( Bool; true; false; ⊥; ⊤; tt; Σ; proj₁; _×_; _,_; []; _∷_; _≡_; refl; sym; trans; cong )
import DASHI.Reasoning.TypedHyperfabricCore as H

------------------------------------------------------------------------
-- DASHI extension of TypedHyperfabricCore (base 9f1bbba7f0c11f1bff65991bdb8cb3855984398b).
-- Its stalk/restriction source calibration is Iulia Duta, Giulia Cassarà,
-- Fabrizio Silvestri and Pietro Liò, "Sheaf Hypergraph Networks",
-- arXiv:2309.17116, DOI 10.48550/arXiv.2309.17116.
-- The coherent-family bridge and finite cycle witnesses below are repo-native
-- constructions, not claims or results attributed to that paper.
-- The context graph contains only explicitly admitted transports. For a
-- presheaf instance take arrows reversed and supply its functorial laws
-- separately. No categorical laws, effective descent, or physical ontology
-- are inferred merely from this graph representation.
------------------------------------------------------------------------

record ContextDiagram {ℓ : Level}
    (Context : Set) (Arrow : Context → Context → Set)
    (Fibre : Context → Set ℓ) : Set ℓ where
  field
    transport : ∀ {c d} → Arrow c d → Fibre c → Fibre d

open ContextDiagram public

-- Constructive pointwise inhabitation chooses a local witness at every
-- context. It does not assert that those witnesses match.
PointwiseInhabited : ∀ {ℓ : Level} {Context : Set} →
  (Context → Set ℓ) → Set ℓ
PointwiseInhabited {Context = Context} Fibre = (c : Context) → Fibre c

record CoherentFamily {ℓ : Level}
    {Context : Set} {Arrow : Context → Context → Set}
    {Fibre : Context → Set ℓ}
    (D : ContextDiagram Context Arrow Fibre) : Set ℓ where
  field
    choose : (c : Context) → Fibre c
    coherent : ∀ {c d} (a : Arrow c d) →
      transport D a (choose c) ≡ choose d

open CoherentFamily public

-- An inhabitant is the positive certificate, not a Boolean flag or an
-- assertion that a search has finished. Universal is relative to D.
UniversalExists : ∀ {ℓ : Level}
  {Context : Set} {Arrow : Context → Context → Set}
  {Fibre : Context → Set ℓ} →
  ContextDiagram Context Arrow Fibre → Set ℓ
UniversalExists = CoherentFamily

universalImpliesPointwise : ∀ {ℓ : Level}
  {Context : Set} {Arrow : Context → Context → Set}
  {Fibre : Context → Set ℓ} {D : ContextDiagram Context Arrow Fibre} →
  UniversalExists D → PointwiseInhabited Fibre
universalImpliesPointwise = choose

-- Constructive acquisition from one retained root. The compatibility
-- equations are obligations, not automatically supplied by rooting.
rootedFamily : ∀ {ℓ : Level}
  {Context : Set} {Arrow : Context → Context → Set}
  {Fibre : Context → Set ℓ} {D : ContextDiagram Context Arrow Fibre}
  (root : Context) (x : Fibre root)
  (extend : (c : Context) → Fibre root → Fibre c) →
  extend root x ≡ x →
  (∀ {c d} (a : Arrow c d) →
    transport D a (extend c x) ≡ extend d x) →
  UniversalExists D
rootedFamily root x extend rootLaw commute = record
  { choose = λ c → extend c x
  ; coherent = commute
  }

------------------------------------------------------------------------
-- Transport closure: compatible sections are fixed by every closed walk.
-- Conversely, on a root-reachable directed diagram, an inhabitant with
-- path-independent transport from the root constructs a compatible section.
------------------------------------------------------------------------

data TransportPath {Context : Set}
    (Arrow : Context → Context → Set) : Context → Context → Set where
  stay : ∀ {c} → TransportPath Arrow c c
  step : ∀ {c d e} → Arrow c d → TransportPath Arrow d e →
    TransportPath Arrow c e

pathMap : ∀ {ℓ : Level} {Context : Set} {Arrow : Context → Context → Set}
  {Fibre : Context → Set ℓ} →
  ContextDiagram Context Arrow Fibre →
  ∀ {c d} → TransportPath Arrow c d → Fibre c → Fibre d
pathMap D stay x = x
pathMap D (step a p) x = pathMap D p (transport D a x)

pathCoherence : ∀ {ℓ : Level} {Context : Set} {Arrow : Context → Context → Set}
  {Fibre : Context → Set ℓ} {D : ContextDiagram Context Arrow Fibre}
  (s : UniversalExists D) {c d} (p : TransportPath Arrow c d) →
  pathMap D p (choose s c) ≡ choose s d
pathCoherence s stay = refl
pathCoherence {D = D} s (step a p) =
  trans (cong (pathMap D p) (coherent s a)) (pathCoherence s p)

closedPathFixed : ∀ {ℓ : Level} {Context : Set} {Arrow : Context → Context → Set}
  {Fibre : Context → Set ℓ} {D : ContextDiagram Context Arrow Fibre}
  (s : UniversalExists D) {c} (p : TransportPath Arrow c c) →
  pathMap D p (choose s c) ≡ choose s c
closedPathFixed s p = pathCoherence s p

closedPathObstruction : ∀ {ℓ : Level} {Context : Set}
  {Arrow : Context → Context → Set}
  {Fibre : Context → Set ℓ} {D : ContextDiagram Context Arrow Fibre}
  {c} (p : TransportPath Arrow c c) →
  ((x : Fibre c) → pathMap D p x ≡ x → ⊥) →
  UniversalExists D → ⊥
closedPathObstruction {c = c} p impossible s =
  impossible (choose s c) (closedPathFixed s p)

rootPathAgreement : ∀ {ℓ : Level} {Context : Set}
  {Arrow : Context → Context → Set} {Fibre : Context → Set ℓ}
  {D : ContextDiagram Context Arrow Fibre}
  (s : UniversalExists D) {root c} (p q : TransportPath Arrow root c) →
  pathMap D p (choose s root) ≡ pathMap D q (choose s root)
rootPathAgreement s p q =
  trans (pathCoherence s p) (sym (pathCoherence s q))

extendPath : ∀ {Context : Set} {Arrow : Context → Context → Set}
  {c d e} → TransportPath Arrow c d → Arrow d e → TransportPath Arrow c e
extendPath stay a = step a stay
extendPath (step b p) a = step b (extendPath p a)

extendPathLaw : ∀ {ℓ : Level} {Context : Set}
  {Arrow : Context → Context → Set} {Fibre : Context → Set ℓ}
  (D : ContextDiagram Context Arrow Fibre) {c d e}
  (p : TransportPath Arrow c d) (a : Arrow d e) (x : Fibre c) →
  pathMap D (extendPath p a) x ≡ transport D a (pathMap D p x)
extendPathLaw D stay a x = refl
extendPathLaw D (step b p) a x = extendPathLaw D p a (transport D b x)

rootFromPathAgreement : ∀ {ℓ : Level} {Context : Set}
  {Arrow : Context → Context → Set} {Fibre : Context → Set ℓ}
  {D : ContextDiagram Context Arrow Fibre}
  (root : Context) (paths : (c : Context) → TransportPath Arrow root c)
  (x : Fibre root) →
  (∀ {c} (p q : TransportPath Arrow root c) →
    pathMap D p x ≡ pathMap D q x) →
  UniversalExists D
rootFromPathAgreement {D = D} root paths x agree = record
  { choose = λ c → pathMap D (paths c) x
  ; coherent = λ {c} {d} a →
      trans (sym (extendPathLaw D (paths c) a x))
        (agree (extendPath (paths c) a) (paths d))
  }

rootFromPathAgreementAtRoot : ∀ {ℓ : Level} {Context : Set}
  {Arrow : Context → Context → Set} {Fibre : Context → Set ℓ}
  {D : ContextDiagram Context Arrow Fibre}
  (root : Context) (paths : (c : Context) → TransportPath Arrow root c)
  (x : Fibre root)
  (agree : ∀ {c} (p q : TransportPath Arrow root c) →
    pathMap D p x ≡ pathMap D q x) →
  choose (rootFromPathAgreement {D = D} root paths x agree) root ≡ x
rootFromPathAgreementAtRoot root paths x agree = agree (paths root) stay

------------------------------------------------------------------------
-- Exact bridge to the existing typed hyperfabric (Set-valued stalks).
-- Each directed transport is represented as one edge. Source restricts
-- by transport, destination restricts by identity. Equality at that edge
-- is precisely the required transport equation.
------------------------------------------------------------------------

data Link (Context : Set) (Arrow : Context → Context → Set) : Set where
  link : ∀ {c d} → Arrow c d → Link Context Arrow

destination : ∀ {Context Arrow} → Link Context Arrow → Context
destination (link {d = d} a) = d

data DiagramIncidence {Context : Set} {Arrow : Context → Context → Set} :
    Context → Link Context Arrow → Set where
  source : ∀ {c d} (a : Arrow c d) → DiagramIncidence c (link a)
  target : ∀ {c d} (a : Arrow c d) → DiagramIncidence d (link a)

diagramFabric : ∀ {Context : Set} {Arrow : Context → Context → Set}
  {Fibre : Context → Set} →
  ContextDiagram Context Arrow Fibre →
  H.TypedHyperfabric Context (Link Context Arrow)
diagramFabric {Fibre = Fibre} D = record
  { vertexStalk = Fibre
  ; edgeStalk = λ e → Fibre (destination e)
  ; incidence = DiagramIncidence
  ; restrict = λ { (source a) x → transport D a x ; (target a) x → x }
  ; edgeProvenance = λ _ → "admitted contextual transport" ∷ []
  ; edgeSalience = λ _ → 1
  ; fabricLabel = "coherent contextual inhabitation"
  }

toGlobalSection : ∀ {Context : Set} {Arrow : Context → Context → Set}
  {Fibre : Context → Set} {D : ContextDiagram Context Arrow Fibre} →
  UniversalExists D → H.GlobalSection (diagramFabric D)
toGlobalSection s = record
  { vertexValue = choose s
  ; edgeValue = λ e → choose s (destination e)
  ; compatible = λ { (source a) → coherent s a ; (target a) → refl }
  ; sectionReceipt = "coherent contextual family"
  }

fromGlobalSection : ∀ {Context : Set} {Arrow : Context → Context → Set}
  {Fibre : Context → Set} {D : ContextDiagram Context Arrow Fibre} →
  H.GlobalSection (diagramFabric D) → UniversalExists D
fromGlobalSection s = record
  { choose = H.vertexValue s
  ; coherent = λ a →
      trans (H.compatible s (source a)) (sym (H.compatible s (target a)))
  }

-- Witness-level correspondence. No proof irrelevance, function
-- extensionality, or equality of receipt strings is assumed.
familyRoundTripAt : ∀ {Context : Set} {Arrow : Context → Context → Set}
  {Fibre : Context → Set} {D : ContextDiagram Context Arrow Fibre}
  (s : UniversalExists D) (c : Context) →
  choose (fromGlobalSection {D = D} (toGlobalSection {D = D} s)) c ≡ choose s c
familyRoundTripAt s c = refl

sectionRoundTripVertex : ∀ {Context : Set} {Arrow : Context → Context → Set}
  {Fibre : Context → Set} {D : ContextDiagram Context Arrow Fibre}
  (s : H.GlobalSection (diagramFabric D)) (c : Context) →
  H.vertexValue (toGlobalSection {D = D} (fromGlobalSection {D = D} s)) c ≡ H.vertexValue s c
sectionRoundTripVertex s c = refl

sectionRoundTripEdge : ∀ {Context : Set} {Arrow : Context → Context → Set}
  {Fibre : Context → Set} {D : ContextDiagram Context Arrow Fibre}
  (s : H.GlobalSection (diagramFabric D)) (e : Link Context Arrow) →
  H.edgeValue (toGlobalSection {D = D} (fromGlobalSection {D = D} s)) e ≡ H.edgeValue s e
sectionRoundTripEdge s (link a) = H.compatible s (target a)

------------------------------------------------------------------------
-- Negative control: three inhabited binary fibres, all edge maps
-- reversible, with one sign reversal on the closed cycle.
------------------------------------------------------------------------

data Corner : Set where
  A B C : Corner

data CycleArrow : Corner → Corner → Set where
  ab : CycleArrow A B
  bc : CycleArrow B C
  ca : CycleArrow C A

flip : Bool → Bool
flip false = true
flip true = false

cycleMap : ∀ {c d} → CycleArrow c d → Bool → Bool
cycleMap ab x = x
cycleMap bc x = x
cycleMap ca x = flip x

binaryCycle : ContextDiagram Corner CycleArrow (λ _ → Bool)
binaryCycle = record { transport = cycleMap }

everyBinaryFibreInhabited : PointwiseInhabited {Context = Corner} (λ _ → Bool)
everyBinaryFibreInhabited c = false

everyBinaryEdgeHasMatch : ∀ {c d} (a : CycleArrow c d) →
  Σ Bool (λ x → Σ Bool (λ y → cycleMap a x ≡ y))
everyBinaryEdgeHasMatch a = false , (cycleMap a false , refl)

binaryEdgeInvolutive : ∀ {c d} (a : CycleArrow c d) (x : Bool) →
  cycleMap a (cycleMap a x) ≡ x
binaryEdgeInvolutive ab x = refl
binaryEdgeInvolutive bc x = refl
binaryEdgeInvolutive ca false = refl
binaryEdgeInvolutive ca true = refl

noBinaryFixedPoint : (x : Bool) → flip x ≡ x → ⊥
noBinaryFixedPoint false ()
noBinaryFixedPoint true ()

binaryCycleForcesFixedPoint : (s : UniversalExists binaryCycle) →
  flip (choose s A) ≡ choose s A
binaryCycleForcesFixedPoint s =
  trans (cong flip (trans (coherent s ab) (coherent s bc))) (coherent s ca)

noBinaryUniversalExistence : UniversalExists binaryCycle → ⊥
noBinaryUniversalExistence s =
  closedPathObstruction {D = binaryCycle}
    (step ab (step bc (step ca stay))) noBinaryFixedPoint s

noBinaryGlobalSection : H.GlobalSection (diagramFabric binaryCycle) → ⊥
noBinaryGlobalSection s = noBinaryUniversalExistence (fromGlobalSection {D = binaryCycle} s)

------------------------------------------------------------------------
-- Positive control: a third, neutral state is invariant under reversal.
-- This is an explicitly admitted fixed point, not evidence that every
-- neutral observation is a productive dialectical synthesis.
------------------------------------------------------------------------

data Sign : Set where
  negative neutral positive : Sign

reverseSign : Sign → Sign
reverseSign negative = positive
reverseSign neutral = neutral
reverseSign positive = negative

ternaryMap : ∀ {c d} → CycleArrow c d → Sign → Sign
ternaryMap ab x = x
ternaryMap bc x = x
ternaryMap ca x = reverseSign x

ternaryCycle : ContextDiagram Corner CycleArrow (λ _ → Sign)
ternaryCycle = record { transport = ternaryMap }

neutralUniversal : UniversalExists ternaryCycle
neutralUniversal = record
  { choose = λ _ → neutral
  ; coherent = λ { ab → refl ; bc → refl ; ca → refl }
  }

neutralGlobalSection : H.GlobalSection (diagramFabric ternaryCycle)
neutralGlobalSection = toGlobalSection {D = ternaryCycle} neutralUniversal

ternaryFixedOnlyNeutral : (x : Sign) → reverseSign x ≡ x → x ≡ neutral
ternaryFixedOnlyNeutral negative ()
ternaryFixedOnlyNeutral neutral p = refl
ternaryFixedOnlyNeutral positive ()

ternaryCycleForcesNeutralA : (s : UniversalExists ternaryCycle) →
  choose s A ≡ neutral
ternaryCycleForcesNeutralA s =
  ternaryFixedOnlyNeutral (choose s A)
    (trans (cong reverseSign (trans (coherent s ab) (coherent s bc)))
      (coherent s ca))

ternaryCycleForcesNeutralAt : (s : UniversalExists ternaryCycle) (c : Corner) →
  choose s c ≡ neutral
ternaryCycleForcesNeutralAt s A = ternaryCycleForcesNeutralA s
ternaryCycleForcesNeutralAt s B =
  trans (sym (coherent s ab)) (ternaryCycleForcesNeutralA s)
ternaryCycleForcesNeutralAt s C =
  trans (sym (coherent s bc)) (ternaryCycleForcesNeutralAt s B)

-- Necessity across a supplied model family is a separate quantifier.
-- Neither a particular diagram nor this type proves that every physically
-- possible model has been enumerated.
NecessaryWithin : ∀ {ℓ : Level} {Model : Set}
  {Context : Model → Set}
  {Arrow : (m : Model) → Context m → Context m → Set}
  {Fibre : (m : Model) → Context m → Set ℓ} →
  ((m : Model) → ContextDiagram (Context m) (Arrow m) (Fibre m)) → Set ℓ
NecessaryWithin {Model = Model} diagrams =
  (m : Model) → UniversalExists (diagrams m)

------------------------------------------------------------------------
-- Universal retained core. The exact assumption is an admitted return
-- path with injective transport at each context, not blanket invertibility.
-- With this assumption, fixing all root loops is equivalent to fixing
-- just the rooted edge loops, and both recover a coherent section.
------------------------------------------------------------------------

appendPath : ∀ {Context : Set} {Arrow : Context → Context → Set}
  {a b c} → TransportPath Arrow a b → TransportPath Arrow b c →
  TransportPath Arrow a c
appendPath stay q = q
appendPath (step a p) q = step a (appendPath p q)

appendPathLaw : ∀ {ℓ : Level} {Context : Set}
  {Arrow : Context → Context → Set} {Fibre : Context → Set ℓ}
  (D : ContextDiagram Context Arrow Fibre) {a b c}
  (p : TransportPath Arrow a b) (q : TransportPath Arrow b c)
  (x : Fibre a) →
  pathMap D (appendPath p q) x ≡ pathMap D q (pathMap D p x)
appendPathLaw D stay q x = refl
appendPathLaw D (step a p) q x = appendPathLaw D p q (transport D a x)

module RetainedCore {ℓ : Level} {Context : Set}
    {Arrow : Context → Context → Set} {Fibre : Context → Set ℓ}
    (D : ContextDiagram Context Arrow Fibre) (root : Context) where

  LoopFixed : Fibre root → Set ℓ
  LoopFixed x = (p : TransportPath Arrow root root) → pathMap D p x ≡ x

  Core : Set ℓ
  Core = Σ (Fibre root) LoopFixed

  restrictToCore : UniversalExists D → Core
  restrictToCore s = choose s root , closedPathFixed s

  module WithReturns
      (out : (c : Context) → TransportPath Arrow root c)
      (back : (c : Context) → TransportPath Arrow c root)
      (cancel : (c : Context) → (x y : Fibre c) →
        pathMap D (back c) x ≡ pathMap D (back c) y → x ≡ y) where

    parallelAgree : (x : Fibre root) → LoopFixed x →
      ∀ {c} (p q : TransportPath Arrow root c) →
      pathMap D p x ≡ pathMap D q x
    parallelAgree x fixed {c} p q =
      cancel c (pathMap D p x) (pathMap D q x)
        (trans
          (trans (sym (appendPathLaw D p (back c) x))
            (fixed (appendPath p (back c))))
          (sym (trans (sym (appendPathLaw D q (back c) x))
            (fixed (appendPath q (back c))))))

    restore : Core → UniversalExists D
    restore (x , fixed) =
      rootFromPathAgreement {D = D} root out x (parallelAgree x fixed)

    restoreRoot : (k : Core) → choose (restore k) root ≡ proj₁ k
    restoreRoot (x , fixed) =
      rootFromPathAgreementAtRoot {D = D} root out x (parallelAgree x fixed)

    restoreSectionAt : (s : UniversalExists D) (c : Context) →
      choose (restore (restrictToCore s)) c ≡ choose s c
    restoreSectionAt s c = pathCoherence s (out c)

    -- Rooted edge equations are a finite family whenever arrows are finite.
    -- Include one root-return equation even if the arrow family is empty.
    -- No enumeration or complexity bound is assumed here.
    ChordFixed : Fibre root → Set ℓ
    ChordFixed x =
      (pathMap D (appendPath (out root) (back root)) x ≡ x)
      × (∀ {c} → pathMap D (appendPath (out c) (back c)) x ≡ x)
      × (∀ {c d} (a : Arrow c d) →
        pathMap D (appendPath (extendPath (out c) a) (back d)) x ≡ x)

    loopsToChords : (x : Fibre root) → LoopFixed x → ChordFixed x
    loopsToChords x fixed =
      fixed (appendPath (out root) (back root)) ,
      ((λ {c} → fixed (appendPath (out c) (back c))) ,
      (λ {c} {d} a → fixed (appendPath (extendPath (out c) a) (back d))))

    -- The root normalisation is explicit: back(root) fixes the selected
    -- x. It follows from LoopFixed and is automatic if back(root)=stay.
    RootNormal : Fibre root → Set ℓ
    RootNormal x = pathMap D (back root) x ≡ x

    chordsRestore : (x : Fibre root) → ChordFixed x → UniversalExists D
    chordsRestore x (rootLoop , returns , edges) = record
      { choose = λ c → pathMap D (out c) x
      ; coherent = λ {c} {d} a →
          trans (sym (extendPathLaw D (out c) a x))
            (cancel d (pathMap D (extendPath (out c) a) x)
              (pathMap D (out d) x)
              (trans
                (trans (sym (appendPathLaw D (extendPath (out c) a) (back d) x))
                  (edges a))
                (sym (trans (sym (appendPathLaw D (out d) (back d) x))
                  (returns {c = d})))))
      }

    chordsRestoreRoot : (x : Fibre root) (h : ChordFixed x) →
      RootNormal x → choose (chordsRestore x h) root ≡ x
    chordsRestoreRoot x (rootLoop , returns , edges) normal =
      cancel root (pathMap D (out root) x) x
        (trans (sym (appendPathLaw D (out root) (back root) x))
          (trans rootLoop (sym normal)))

    chordsToLoops : (x : Fibre root) (h : ChordFixed x) →
      RootNormal x → LoopFixed x
    chordsToLoops x h normal p =
      trans (cong (pathMap D p) (sym (chordsRestoreRoot x h normal)))
        (trans (closedPathFixed (chordsRestore x h) p)
          (chordsRestoreRoot x h normal))

------------------------------------------------------------------------
-- Failure of return cancellation: a singleton root can send two
-- incompatible values to the same leaf. The return forgets the leaf.
-- Every root loop fixes the root, but there is no global section.
------------------------------------------------------------------------

data LossContext : Set where
  origin leaf : LossContext

data LossArrow : LossContext → LossContext → Set where
  sendFalse sendTrue : LossArrow origin leaf
  forgetLeaf : LossArrow leaf origin

LossFibre : LossContext → Set
LossFibre origin = ⊤
LossFibre leaf = Bool

lossMap : ∀ {c d} → LossArrow c d → LossFibre c → LossFibre d
lossMap sendFalse x = false
lossMap sendTrue x = true
lossMap forgetLeaf x = tt

lossDiagram : ContextDiagram LossContext LossArrow LossFibre
lossDiagram = record { transport = lossMap }

unitOnly : (x : ⊤) → x ≡ tt
unitOnly tt = refl

lossCore : RetainedCore.Core lossDiagram origin
lossCore = tt , λ p → unitOnly (pathMap lossDiagram p tt)

falseNotTrue : false ≡ true → ⊥
falseNotTrue ()

lossNoSection : UniversalExists lossDiagram → ⊥
lossNoSection s =
  falseNotTrue (trans (coherent s sendFalse) (sym (coherent s sendTrue)))

lossReturnNotInjective : (false ≡ true → ⊥)
lossReturnNotInjective = falseNotTrue

lossReturnCollides : lossMap forgetLeaf false ≡ lossMap forgetLeaf true
lossReturnCollides = refl

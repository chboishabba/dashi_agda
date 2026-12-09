module DASHI.Governance.AgnotologyFiniteLanguageReplayExact where

open import DASHI.Core.Prelude
import DASHI.Core.TypedDependencyCore as T
import DASHI.Core.AdmissibleReachability as Reach
import DASHI.Core.FutureObservationLanguageQuotientExact as Future
import DASHI.Core.GenericFuturePartitionRefinementExact as Deterministic
import DASHI.Governance.ContestableCompressionResidualExact as Appeal

-- Standard subset construction and closed-pair language-equivalence replay.
-- Attribution: Bonchi and Pous, POPL 2013, Checking NFA equivalence with
-- bisimulations up to congruence, DOI 10.1145/2429069.2429124.
-- Ordinary explicit closure, NOT their up-to-congruence optimization.
-- The DASHI adapter preserves actual admitted action witnesses.
-- The executable reference is separate from native kernel evidence.

module Subsets {W Action Q P Output : Set}
  (system : T.DependentActionSystem W Action)
  (query : W → Q)
  (member : W → P → Set)
  (singleton : W → P)
  (delta : Action → P → P)
  (out : P → Output)
  (contains : Q → Output → Set) where

  record ExactSubsetSemantics : Set₁ where
    field
      singletonExact : (w v : W) →
        Future.LogicalIff (member v (singleton w)) (v ≡ w)
      stepExact : (a : Action) (p : P) (v : W) →
        Future.LogicalIff (member v (delta a p))
          (Σ W (λ u → member u p ×
            Σ (T.AdmissibleAction system u a) (λ move → T.after move ≡ v)))
      outputExact : (p : P) (q : Q) →
        Future.LogicalIff (contains q (out p))
          (Σ W (λ v → member v p × (query v ≡ q)))

  open ExactSubsetSemantics public

  SetExecution : P → List Action → W → Set
  SetExecution p actions v =
    Σ W (λ u → member u p × Reach.Executes system actions u v)

  runSound : ExactSubsetSemantics →
    (actions : List Action) (p : P) (v : W) →
    member v (Deterministic.run delta actions p) →
    SetExecution p actions v
  runSound exact [] p v m = v , (m , Reach.executesNil)
  runSound exact (a ∷ rest) p v m
    with runSound exact rest (delta a p) v m
  ... | middle , (atMiddle , tail)
    with Future.forward (stepExact exact a p middle) atMiddle
  ... | u , (atStart , (move , afterEqual)) =
    u , (atStart , Reach.executesCons move
      (subst (λ start → Reach.Executes system rest start v) (sym afterEqual) tail))

  runComplete : ExactSubsetSemantics →
    (actions : List Action) (p : P) (v : W) →
    SetExecution p actions v →
    member v (Deterministic.run delta actions p)
  runComplete exact [] p v (u , (m , Reach.executesNil)) = m
  runComplete exact (a ∷ rest) p v
    (u , (m , Reach.executesCons move tail)) =
    runComplete exact rest (delta a p) v
      (T.after move ,
        (Future.backward (stepExact exact a p (T.after move))
          (u , (m , (move , refl))) , tail))

  observationSound : ExactSubsetSemantics →
    (w : W) (actions : List Action) (q : Q) →
    contains q (out (Deterministic.run delta actions (singleton w))) →
    Future.FutureObservation system query w actions q
  observationSound exact w actions q observed
    with Future.forward (outputExact exact (Deterministic.run delta actions (singleton w)) q) observed
  ... | v , (m , value)
    with runSound exact actions (singleton w) v m
  ... | u , (initial , execution) =
    Future.futureObservation v
      (subst (λ start → Reach.Executes system actions start v)
        (Future.forward (singletonExact exact w u) initial) execution) value

  observationComplete : ExactSubsetSemantics →
    (w : W) (actions : List Action) (q : Q) →
    Future.FutureObservation system query w actions q →
    contains q (out (Deterministic.run delta actions (singleton w)))
  observationComplete exact w actions q
    (Future.futureObservation v execution value) =
    Future.backward (outputExact exact (Deterministic.run delta actions (singleton w)) q)
      (v , (runComplete exact actions (singleton w) v
        (w , (Future.backward (singletonExact exact w w) refl , execution)) , value))

  record ClosedPairRelation (Related : P → P → Set) : Set₁ where
    field
      equalOutput : ∀ {l r} → Related l r → out l ≡ out r
      closedStep : ∀ {l r} → (a : Action) → Related l r →
        Related (delta a l) (delta a r)

  open ClosedPairRelation public

  closedTrace : ∀ {Related : P → P → Set} →
    ClosedPairRelation Related →
    (actions : List Action) → ∀ {l r} → Related l r →
    out (Deterministic.run delta actions l) ≡ out (Deterministic.run delta actions r)
  closedTrace cert [] related = equalOutput cert related
  closedTrace cert (a ∷ rest) related =
    closedTrace cert rest (closedStep cert a related)

  replaySound : ∀ {Related : P → P → Set} →
    ExactSubsetSemantics → ClosedPairRelation Related →
    {l r : W} → Related (singleton l) (singleton r) →
    Future.FutureObservationEquivalent system query l r
  replaySound exact cert {l} {r} related =
    Future.futureObservationEquivalent λ actions q →
      Future.logicalIff
        (λ witness → observationSound exact r actions q
          (subst (contains q) (closedTrace cert actions related)
            (observationComplete exact l actions q witness)))
        (λ witness → observationSound exact l actions q
          (subst (contains q) (sym (closedTrace cert actions related))
            (observationComplete exact r actions q witness)))

  separatingWordRefutes : ExactSubsetSemantics →
    {l r : W} → (actions : List Action) (q : Q) →
    contains q (out (Deterministic.run delta actions (singleton l))) →
    (contains q (out (Deterministic.run delta actions (singleton r))) → ⊥) →
    Future.FutureObservationEquivalent system query l r → ⊥
  separatingWordRefutes exact {l} {r} actions q yes no equivalent =
    no (observationComplete exact r actions q
      (Future.forward (Future.sameFutureLanguage equivalent actions q)
        (observationSound exact l actions q yes)))

-- Minimality in information order, not a minimum acquisition-cost claim.
everySafeObserverRefinesExactClasses :
  ∀ {W Action Q Code : Set}
    {system : T.DependentActionSystem W Action}
    {query : W → Q} {code : W → Code}
    (presentation : Future.FutureEquivalencePresentation system query) →
    Future.FutureLanguageSafeProjection system query code →
    (l r : W) → code l ≡ code r →
    Future.classOf presentation l ≡ Future.classOf presentation r
everySafeObserverRefinesExactClasses presentation safe l r same =
  Future.classEqualityComplete presentation
    (Future.kernelContainedInFutureEquivalence safe same)

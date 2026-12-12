module DASHI.Governance.AgnotologyAdmissibleFaceTraceExact where

open import DASHI.Core.Prelude
import DASHI.Core.TypedDependencyCore as T
import DASHI.Core.AdmissibleReachability as Reach
import DASHI.Core.FutureObservationLanguageQuotientExact as Future
import DASHI.Governance.AgnotologyAdmissibleFaceSuccessorExact as S

-- Original DASHI application, 2026-12-08, ChatGPT assistance.
-- The attached face and local successor gluing already have owners.
-- Here the exact same source/action/target receipts persist along a trace.
-- No product of independent local trace languages is promoted to a joint
-- trace; no historical action or permission is inferred.

module TraceContract {Action : Set}
  (systems : S.LocalSystems Action)
  (Allowed : S.State → Action → Set)
  (Joint : S.State → Action → S.State → Set)
  (label : Action → String) where

  system : T.DependentActionSystem S.State Action
  system = S.globalSystem systems Allowed Joint label

  data JointTrace : List Action → S.State → S.State → Set where
    jointNil : ∀ {state} → JointTrace [] state state
    jointCons : ∀ {source middle target action actions} →
      Allowed source action →
      S.SuccessorEvidence systems Joint source action middle →
      JointTrace actions middle target →
      JointTrace (action ∷ actions) source target

  -- Both directions use exactly the same intermediate global state.
  liftTrace : ∀ {actions source target} →
    JointTrace actions source target →
    Reach.Executes system actions source target
  liftTrace jointNil = Reach.executesNil
  liftTrace (jointCons {middle = middle} allowed evidence rest) =
    Reach.executesCons
      (record
        { precondition = allowed
        ; after = middle
        ; postcondition = evidence
        ; dependencyReceipt = "synchronized face trace step"
        })
      (liftTrace rest)

  recoverTrace : ∀ {actions source target} →
    Reach.Executes system actions source target →
    JointTrace actions source target
  recoverTrace Reach.executesNil = jointNil
  recoverTrace (Reach.executesCons move rest) =
    jointCons (T.precondition move) (T.postcondition move) (recoverTrace rest)

  -- A reusable projection of each exact local after-state. Transport is
  -- required because the global successor equality is propositional.
  projectTrace :
    (restrict : S.State → S.Edge) →
    (localSystem : T.DependentActionSystem S.Edge Action) →
    (pick : ∀ {source action target} →
      S.SuccessorEvidence systems Joint source action target →
      T.AdmissibleAction localSystem (restrict source) action) →
    (recover : ∀ {source action target}
      (evidence : S.SuccessorEvidence systems Joint source action target) →
      restrict target ≡ T.after (pick evidence)) →
    ∀ {actions source target} →
    JointTrace actions source target →
    Reach.Executes localSystem actions (restrict source) (restrict target)
  projectTrace restrict localSystem pick recover jointNil = Reach.executesNil
  projectTrace restrict localSystem pick recover
    (jointCons {target = target} {actions = actions} allowed evidence rest) =
    Reach.executesCons (pick evidence)
      (subst (λ start → Reach.Executes localSystem actions start (restrict target))
        (recover evidence)
        (projectTrace restrict localSystem pick recover rest))

  projectAB : ∀ {actions source target} →
    JointTrace actions source target →
    Reach.Executes (S.abSystem systems) actions (S.ab source) (S.ab target)
  projectAB = projectTrace S.ab (S.abSystem systems)
    (λ e → S.moveAB (S.moves e)) S.successorRecoversAB

  projectBC : ∀ {actions source target} →
    JointTrace actions source target →
    Reach.Executes (S.bcSystem systems) actions (S.bc source) (S.bc target)
  projectBC = projectTrace S.bc (S.bcSystem systems)
    (λ e → S.moveBC (S.moves e)) S.successorRecoversBC

  projectCA : ∀ {actions source target} →
    JointTrace actions source target →
    Reach.Executes (S.caSystem systems) actions (S.ca source) (S.ca target)
  projectCA = projectTrace S.ca (S.caSystem systems)
    (λ e → S.moveCA (S.moves e)) S.successorRecoversCA

  -- Exact future-language presentation through synchronized receipts,
  -- not through three separately existentially quantified local traces.
  JointObservation : ∀ {Q : Set} →
    (S.State → Q) → S.State → List Action → Q → Set
  JointObservation query start actions value =
    Σ S.State (λ target → JointTrace actions start target × (query target ≡ value))

  observationIff :
    ∀ {Q : Set} (query : S.State → Q)
      (start : S.State) (actions : List Action) (value : Q) →
    Future.LogicalIff (Future.FutureObservation system query start actions value)
      (JointObservation query start actions value)
  observationIff query start actions value = Future.logicalIff
    (λ { (Future.futureObservation target execution observed) →
      target , (recoverTrace execution , observed) })
    (λ { (target , (trace , observed)) →
      Future.futureObservation target (liftTrace trace) observed })

  -- A query-relative summary is safe if and only if equal codes have the
  -- same synchronized observation language. This is a presentation of the
  -- existing future-language quotient; the missing coverage is explicit.
  SummaryCoverage : ∀ {Q Code : Set} →
    (S.State → Q) → (S.State → Code) → Set
  SummaryCoverage {Q} query code =
    ∀ {l r} → code l ≡ code r →
    (actions : List Action) → (value : Q) →
    Future.LogicalIff (JointObservation query l actions value)
      (JointObservation query r actions value)

  coverageImpliesSafe :
    ∀ {Q Code : Set} {query : S.State → Q} {code : S.State → Code} →
    SummaryCoverage query code →
    Future.FutureLanguageSafeProjection system query code
  coverageImpliesSafe {query = query} coverage =
    Future.futureLanguageSafeProjection λ {left} {right} same →
      Future.futureObservationEquivalent λ actions value →
        Future.logicalIff
          (λ w → Future.backward (observationIff query right actions value)
            (Future.forward (coverage same actions value)
              (Future.forward (observationIff query left actions value) w)))
          (λ w → Future.backward (observationIff query left actions value)
            (Future.backward (coverage same actions value)
              (Future.forward (observationIff query right actions value) w)))

  safetyImpliesCoverage :
    ∀ {Q Code : Set} {query : S.State → Q} {code : S.State → Code} →
    Future.FutureLanguageSafeProjection system query code →
    SummaryCoverage query code
  safetyImpliesCoverage {query = query} safe {l} {r} same actions value =
    Future.logicalIff
      (λ w → Future.forward (observationIff query r actions value)
        (Future.forward (Future.sameFutureLanguage
          (Future.kernelContainedInFutureEquivalence safe same) actions value)
          (Future.backward (observationIff query l actions value) w)))
      (λ w → Future.forward (observationIff query l actions value)
        (Future.backward (Future.sameFutureLanguage
          (Future.kernelContainedInFutureEquivalence safe same) actions value)
          (Future.backward (observationIff query r actions value) w)))

  -- If the first joint gate is impossible, no nonempty global trace with
  -- that first action can exist even if the local systems admit it.
  noJointBlocksTrace :
    ∀ {source target action actions} →
    ((middle : S.State) → Joint source action middle → ⊥) →
    JointTrace (action ∷ actions) source target → ⊥
  noJointBlocksTrace noJoint (jointCons {middle = middle} allowed evidence rest) =
    noJoint middle (S.jointReceipt evidence)

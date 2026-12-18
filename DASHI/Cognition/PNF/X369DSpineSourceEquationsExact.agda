module DASHI.Cognition.PNF.X369DSpineSourceEquationsExact where

-- Source: Zhang, Chen, Sun, Gu, Qiao, Sun, Jiang, DSpine v2
-- arXiv:2609.36173v2, sections 4.1–4.5, Appendix A.
-- Original source equations as typed algebraic composition; analytic
-- PCA, RMS, sigmoid and cosine implementations remain separate.
-- No new axioms. Parameters of the source operator are explicit.
-- Original Leech-LILA: Anatolii Kornienko; DASHI formal crosswalk.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong)
import DASHI.Core.ConsumerDescentMinimalObserverExact as D

module Source
  (Hidden Feature Message Token Scores : Set)
  (readFeature : Hidden → Feature)
  (tokenFeature : Token → Feature)
  (Gq Gp A : Feature → Message)
  (bias : Message)
  (add : Message → Message → Message)
  (sigmoid : Message → Message)
  (hadamard : Message → Message → Message)
  -- Write combines W_l, RMS(u), and residual addition to u.
  (write : Hidden → Message → Hidden)
  (score : Hidden → Scores)
  where

  gate : Feature → Feature → Message
  gate z p = sigmoid (add (add (Gq z) (Gp p)) bias)

  inject : Hidden → Feature → Hidden
  inject u p = write u (hadamard (gate (readFeature u) p) (A p))

  -- Both predecessor channels feed the same gate AND the same message.
  predictWrite : Hidden → Hidden → Hidden
  predictWrite u predecessor = inject u (readFeature predecessor)

  decidedWrite : Hidden → Token → Hidden
  decidedWrite u predecessor = inject u (tokenFeature predecessor)

  featureSubstitution : ∀ u p t →
    readFeature p ≡ tokenFeature t →
    predictWrite u p ≡ decidedWrite u t
  featureSubstitution u p t eq = cong (inject u) eq

  -- Last-write rows start from the original pre-injection state u,
  -- not the previous post-injection residual.
  conditional : Hidden → Token → Scores
  conditional u t = score (decidedWrite u t)

  cacheRow : Hidden → List Token → List Scores
  cacheRow u [] = []
  cacheRow u (t ∷ ts) = conditional u t ∷ cacheRow u ts

  rowHead : ∀ u t ts →
    cacheRow u (t ∷ ts) ≡ conditional u t ∷ cacheRow u ts
  rowHead u t ts = refl

  -- Substitution equality is a sufficient observer condition, not an
  -- assertion that cosine alignment entails exact equality.
  scoreSubstitution : ∀ u p t →
    readFeature p ≡ tokenFeature t →
    score (predictWrite u p) ≡ conditional u t
  scoreSubstitution u p t eq = cong score (featureSubstitution u p t eq)

  -- All messages use PRE-update states. The anchor remains unchanged.
  simultaneousTail : Feature → List Hidden → List Hidden
  simultaneousTail predecessor [] = []
  simultaneousTail predecessor (u ∷ us) =
    inject u predecessor ∷ simultaneousTail (readFeature u) us

  simultaneous : Token → List Hidden → List Hidden
  simultaneous anchor [] = []
  simultaneous anchor (u ∷ us) =
    u ∷ simultaneousTail (tokenFeature anchor) us

  anchorUnchanged : ∀ anchor u us →
    simultaneous anchor (u ∷ us) ≡
      u ∷ simultaneousTail (tokenFeature anchor) us
  anchorUnchanged anchor u us = refl

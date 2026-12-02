module DASHI.Crypto.NoisyResidualChartTransportExact where

-- Statewise chart equivalence on literal MLWE residual tests. A law on
-- probabilities/distributions is additional, not a consequence of this.
open import DASHI.Core.Prelude
import DASHI.Crypto.MLWEKeyStateResidualExact as K

record Chart (A B : K.NoisyLinearKeyState) : Set where
  field
    secret : K.Secret A → K.Secret B
    secretBack : K.Secret B → K.Secret A
    secretBackForth : ∀ s → secretBack (secret s) ≡ s
    secretForthBack : ∀ s → secret (secretBack s) ≡ s
    error : K.Error A → K.Error B
    pubMap : K.Public A → K.Public B
    publishExact : ∀ s e → K.publish B (secret s) (error e) ≡ pubMap (K.publish A s e)
    residualExact : ∀ p s → K.candidateResidual B (pubMap p) (secret s) ≡
      error (K.candidateResidual A p s)
    smallForth : ∀ e → K.Small A e → K.Small B (error e)
    smallBack : ∀ e → K.Small B (error e) → K.Small A e
open Chart public

candidateForth : ∀ {A B} (c : Chart A B) p s →
  K.CandidatePlausible A p s → K.CandidatePlausible B (pubMap c p) (secret c s)
candidateForth {A} {B} c p s w =
  subst (K.Small B) (sym (residualExact c p s))
    (smallForth c (K.candidateResidual A p s) w)

candidateBack : ∀ {A B} (c : Chart A B) p s →
  K.CandidatePlausible B (pubMap c p) (secret c s) → K.CandidatePlausible A p s
candidateBack {A} {B} c p s w =
  smallBack c (K.candidateResidual A p s)
    (subst (K.Small B) (residualExact c p s) w)

-- Every supplied target-side candidate corresponds to an original
-- candidate at this mapped pubMap value. Not an enumerator.
candidateCover : ∀ {A B} (c : Chart A B) p t →
  K.CandidatePlausible B (pubMap c p) t →
  Σ (K.Secret A) (λ s → K.CandidatePlausible A p s × (secret c s ≡ t))
candidateCover {A} {B} c p t w =
  secretBack c t ,
  candidateBack c p (secretBack c t)
    (subst (K.CandidatePlausible B (pubMap c p)) (sym (secretForthBack c t)) w) ,
  secretForthBack c t

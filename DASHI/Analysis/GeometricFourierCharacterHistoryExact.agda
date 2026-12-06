module DASHI.Analysis.GeometricFourierCharacterHistoryExact where

-- Johl Brown / DASHI. General finite character-history transport reuses
-- the original group owner used by PolySignBoundaryPhaseHistoryExact.
-- Group action hypotheses are explicit; no arbitrary primitive-root
-- existence, field encoding or shader compilation claim.
open import DASHI.Core.Prelude using (List; []; _∷_; _≡_; refl; cong; trans; sym)
import DASHI.Physics.YangMills.CompactLieGroupCore as G
import DASHI.Analysis.GeometricFourierPackedAlgebraExact as A
import DASHI.Analysis.GeometricFourierDispatchResidualExact as D

module History {C X : Set} (group : G.Group C)
  (act : C → X → X)
  (unit : ∀ x → act (G.identity group) x ≡ x)
  (compose : ∀ a b x → act a (act b x) ≡ act (G.multiply group a b) x) where

  charge : List C → C
  charge [] = G.identity group
  charge (p ∷ ps) = G.multiply group p (charge ps)

  run : List C → X → X
  run [] x = x
  run (p ∷ ps) x = act p (run ps x)

  runCharge : ∀ ps x → run ps x ≡ act (charge ps) x
  runCharge [] x = sym (unit x)
  runCharge (p ∷ ps) x =
    trans (cong (act p) (runCharge ps x)) (compose p (charge ps) x)

  chargeAppend : ∀ ps qs →
    charge (A.append ps qs) ≡ G.multiply group (charge ps) (charge qs)
  chargeAppend [] qs = sym (G.identityLeft group (charge qs))
  chargeAppend (p ∷ ps) qs rewrite chargeAppend ps qs =
    sym (G.multiplyAssociative group p (charge ps) (charge qs))

  fuse : ∀ ps qs x → run ps (run qs x) ≡ run (A.append ps qs) x
  fuse ps qs x =
    trans (runCharge ps (run qs x))
      (trans (cong (act (charge ps)) (runCharge qs x))
        (trans (compose (charge ps) (charge qs) x)
          (trans (cong (λ p → act p x) (sym (chargeAppend ps qs)))
                 (sym (runCharge (A.append ps qs) x)))))

  -- Ordered boundary charge: right increments, not an unordered multiset.
  step : C → C → C
  step q d = G.multiply group q d

  difference : C → C → C
  difference q q′ = G.multiply group (G.inverse group q) q′

  recoverIncrement : ∀ q d → difference q (step q d) ≡ d
  recoverIncrement q d =
    trans (sym (G.multiplyAssociative group (G.inverse group q) q d))
      (trans (cong (λ t → G.multiply group t d) (G.inverseLeft group q))
             (G.identityLeft group d))

  recoverBoundary : ∀ q q′ → step q (difference q q′) ≡ q′
  recoverBoundary q q′ =
    trans (sym (G.multiplyAssociative group q (G.inverse group q) q′))
      (trans (cong (λ t → G.multiply group t q′) (G.inverseRight group q))
             (G.identityLeft group q′))

-- Concrete Fourier action is still the original integer C3 pair rotation.
phaseInverse : A.Phase → A.Phase
phaseInverse A.p0 = A.p0
phaseInverse A.p1 = A.p2
phaseInverse A.p2 = A.p1

phaseRight : ∀ a → A.addPhase a A.p0 ≡ a
phaseRight A.p0 = refl
phaseRight A.p1 = refl
phaseRight A.p2 = refl

phaseInvLeft : ∀ a → A.addPhase (phaseInverse a) a ≡ A.p0
phaseInvLeft A.p0 = refl
phaseInvLeft A.p1 = refl
phaseInvLeft A.p2 = refl

phaseInvRight : ∀ a → A.addPhase a (phaseInverse a) ≡ A.p0
phaseInvRight A.p0 = refl
phaseInvRight A.p1 = refl
phaseInvRight A.p2 = refl

phaseGroup : G.Group A.Phase
phaseGroup = record
  { identity = A.p0
  ; multiply = A.addPhase
  ; inverse = phaseInverse
  ; multiplyAssociative = A.phaseAssoc
  ; identityLeft = λ _ → refl
  ; identityRight = phaseRight
  ; inverseLeft = phaseInvLeft
  ; inverseRight = phaseInvRight
  }

module Packed = History phaseGroup D.act (λ _ → refl) D.actionCompose

-- Explicit homomorphism transports a retained phase history between
-- carriers. This is separate from selecting an admitted native root.
module Transport {C H : Set} (source : G.Group C) (target : G.Group H)
  (hom : G.LieGroupHomomorphism source target) where
  foldC : List C → C
  foldC [] = G.identity source
  foldC (a ∷ as) = G.multiply source a (foldC as)

  foldH : List C → H
  foldH [] = G.identity target
  foldH (a ∷ as) = G.multiply target (G.LieGroupHomomorphism.map hom a) (foldH as)

  transport : ∀ as → G.LieGroupHomomorphism.map hom (foldC as) ≡ foldH as
  transport [] = G.LieGroupHomomorphism.preservesIdentity hom
  transport (a ∷ as) =
    trans (G.LieGroupHomomorphism.preservesMultiply hom a (foldC as))
      (cong (G.multiply target (G.LieGroupHomomorphism.map hom a)) (transport as))

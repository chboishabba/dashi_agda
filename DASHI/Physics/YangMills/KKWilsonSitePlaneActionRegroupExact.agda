module DASHI.Physics.YangMills.KKWilsonSitePlaneActionRegroupExact where

-- Split the literal coupled KK Wilson action, with its original plaquette
-- enumeration and shared links, into three supported site-plane actions.
-- No replacement measure or independent plaquette product is introduced.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; -ℝ_; +-assoc; +-comm;
   +-identityˡ; +-identityʳ; *-distribˡ-+; negℝ-add)
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as T
import DASHI.Physics.YangMills.BalabanClayGate4LiteralPeriodicPlaquetteWitnessExact as P
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as W
import DASHI.Physics.YangMills.KKWilsonSharedPeriodicFibreExact as KK
import DASHI.Physics.YangMills.KKWilsonSideFourSitePlaneSupportExact as S
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as B

open S using (Sector; boundary; positive; negative)

keep : Sector → Sector → ℝ → ℝ
keep boundary boundary q = q
keep positive positive q = q
keep negative negative q = q
keep _ _ q = 0ℝ

split : (s : Sector) (q : ℝ) →
  q ≡ (keep boundary s q +ℝ keep positive s q) +ℝ keep negative s q
split boundary q = sym (trans (cong (_+ℝ 0ℝ) (+-identityʳ q)) (+-identityʳ q))
split positive q = sym (trans (cong (_+ℝ 0ℝ) (+-identityˡ q)) (+-identityʳ q))
split negative q = sym (trans (cong (_+ℝ q) (+-identityˡ 0ℝ)) (+-identityˡ q))

shuffle : (a b c d : ℝ) → (a +ℝ b) +ℝ (c +ℝ d) ≡ (a +ℝ c) +ℝ (b +ℝ d)
shuffle a b c d =
  trans (+-assoc a b (c +ℝ d))
    (trans (cong (a +ℝ_) (sym (+-assoc b c d)))
      (trans (cong (λ z → a +ℝ (z +ℝ d)) (+-comm b c))
        (trans (cong (a +ℝ_) (+-assoc c b d)) (sym (+-assoc a c (b +ℝ d))))))

sumAdd : ∀ {X : Set} (xs : List X) (f g : X → ℝ) →
  W.realSumMap xs (λ x → f x +ℝ g x) ≡ W.realSumMap xs f +ℝ W.realSumMap xs g
sumAdd [] f g = sym (+-identityˡ 0ℝ)
sumAdd (x ∷ xs) f g =
  trans (cong ((f x +ℝ g x) +ℝ_) (sumAdd xs f g))
    (shuffle (f x) (g x) (W.realSumMap xs f) (W.realSumMap xs g))

sumThree : ∀ {X : Set} (xs : List X) (f g h : X → ℝ) →
  W.realSumMap xs (λ x → (f x +ℝ g x) +ℝ h x) ≡
  (W.realSumMap xs f +ℝ W.realSumMap xs g) +ℝ W.realSumMap xs h
sumThree xs f g h =
  trans (sumAdd xs (λ x → f x +ℝ g x) h)
    (cong (_+ℝ W.realSumMap xs h) (sumAdd xs f g))

sumSplit : ∀ {X : Set} (xs : List X) (f : X → ℝ) (s : X → Sector) →
  W.realSumMap xs f ≡
  (W.realSumMap xs (λ x → keep boundary (s x) (f x)) +ℝ
   W.realSumMap xs (λ x → keep positive (s x) (f x))) +ℝ
   W.realSumMap xs (λ x → keep negative (s x) (f x))
sumSplit xs f s =
  trans (W.realSumMapCong xs (λ x → split (s x) (f x)))
    (sumThree xs (λ x → keep boundary (s x) (f x))
      (λ x → keep positive (s x) (f x)) (λ x → keep negative (s x) (f x)))

scaleThree : (a x y z : ℝ) →
  a *ℝ ((x +ℝ y) +ℝ z) ≡ (a *ℝ x +ℝ a *ℝ y) +ℝ a *ℝ z
scaleThree a x y z = trans (*-distribˡ-+ a (x +ℝ y) z)
  (cong (_+ℝ (a *ℝ z)) (*-distribˡ-+ a x y))

combineThree : (a b c d e f : ℝ) →
  ((a +ℝ b) +ℝ c) +ℝ ((d +ℝ e) +ℝ f) ≡
  ((a +ℝ d) +ℝ (b +ℝ e)) +ℝ (c +ℝ f)
combineThree a b c d e f =
  trans (shuffle (a +ℝ b) c (d +ℝ e) f)
    (cong (_+ℝ (c +ℝ f)) (shuffle a b d e))

module _ {Matrix Complex : Set} {N : Nat}
  (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
  (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
  (exponential : Exp.StrictPositiveRealExponential) (k : Nat) where

  module K = KK theory traceData exponential 3 k
  open K using (Links; Layer; Site; Horizontal; Link; group; mul; inv)
  open K.Links using (horizontal; vertical)

  sites = T.elements (T.periodicTorus4Finite 4)
  mixedSites = T.elements (W.periodicSUNSites 3)
  layers = T.allCyclicIndices (suc k)
  axes = T.allCyclicIndices T.four

  plaquetteSector : P.PeriodicPlaquette 3 → Sector
  plaquetteSector (T.pair x p) = S.planeSector x p

  horizontalMark : Links → Layer → P.PeriodicPlaquette 3 → ℝ
  horizontalMark U y p =
    1ℝ -ℝ Trace.matrixWilsonValue traceData
      (W.periodicSUNPositivePlaquette theory 3 (horizontal U y) p)

  mixedMark : Links → Layer → Site → T.Axis4 → ℝ
  mixedMark U y x a =
    1ℝ -ℝ Trace.matrixWilsonValue traceData (K.mixedPlaquette U y x a)

  horizontalAt : Sector → Links → Layer → Site → ℝ
  horizontalAt s U y x = W.realSumMap (P.ownedPeriodicPlaquettes x)
    (λ p → keep s (plaquetteSector p) (horizontalMark U y p))

  mixedAt : Sector → Links → Layer → Site → ℝ
  mixedAt s U y x = W.realSumMap axes
    (λ a → keep s (S.mixedSector x a) (mixedMark U y x a))

  horizontalPart : Sector → Links → Layer → ℝ
  horizontalPart s U y = W.realSumMap sites (horizontalAt s U y)

  mixedPart : Sector → Links → Layer → ℝ
  mixedPart s U y = W.realSumMap mixedSites (mixedAt s U y)

  horizontalSplit : (U : Links) (y : Layer) →
    W.periodicSUNSixDeficit theory traceData 3 (horizontal U y) ≡
    (horizontalPart boundary U y +ℝ horizontalPart positive U y) +ℝ horizontalPart negative U y
  horizontalSplit U y =
    trans (W.realSumMapCong sites (λ x → sumSplit (P.ownedPeriodicPlaquettes x)
      (horizontalMark U y) plaquetteSector))
      (sumThree sites (horizontalAt boundary U y) (horizontalAt positive U y) (horizontalAt negative U y))

  mixedSplit : (U : Links) (y : Layer) →
    K.mixedDeficit U y ≡ (mixedPart boundary U y +ℝ mixedPart positive U y) +ℝ mixedPart negative U y
  mixedSplit U y =
    trans (W.realSumMapCong mixedSites (λ x → sumSplit axes (mixedMark U y x) (S.mixedSector x)))
      (sumThree mixedSites (mixedAt boundary U y) (mixedAt positive U y) (mixedAt negative U y))

  layerPart : Sector → ℝ → ℝ → Links → Layer → ℝ
  layerPart s beta eta U y = beta *ℝ horizontalPart s U y +ℝ eta *ℝ mixedPart s U y

  sectorAction : Sector → ℝ → ℝ → Links → ℝ
  sectorAction s beta eta U = W.realSumMap layers (layerPart s beta eta U)

  layerSplit : (beta eta : ℝ) (U : Links) (y : Layer) →
    W.periodicSUNWilsonAction theory traceData 3 beta (horizontal U y) +ℝ eta *ℝ K.mixedDeficit U y ≡
    (layerPart boundary beta eta U y +ℝ layerPart positive beta eta U y) +ℝ layerPart negative beta eta U y
  layerSplit beta eta U y =
    trans (cong₂ _+ℝ_ (cong (beta *ℝ_) (horizontalSplit U y)) (cong (eta *ℝ_) (mixedSplit U y)))
      (trans (cong₂ _+ℝ_
        (scaleThree beta (horizontalPart boundary U y) (horizontalPart positive U y) (horizontalPart negative U y))
        (scaleThree eta (mixedPart boundary U y) (mixedPart positive U y) (mixedPart negative U y)))
        (combineThree _ _ _ _ _ _))

  actionSplit : (beta eta : ℝ) (U : Links) →
    K.action beta eta U ≡
    (sectorAction boundary beta eta U +ℝ sectorAction positive beta eta U) +ℝ sectorAction negative beta eta U
  actionSplit beta eta U =
    trans (W.realSumMapCong layers (layerSplit beta eta U))
      (sumThree layers (layerPart boundary beta eta U) (layerPart positive beta eta U) (layerPart negative beta eta U))

  -- The original exponential record supplies positivity only. The
  -- additional equality must come from that SAME exponential.
  factorGibbs : ((a b : ℝ) → Exp.expReal exponential (a +ℝ b) ≡
       Exp.expReal exponential a *ℝ Exp.expReal exponential b) →
    (beta eta : ℝ) (U : Links) →
    K.gibbs beta eta U ≡
    (Exp.expReal exponential (-ℝ sectorAction boundary beta eta U) *ℝ
     Exp.expReal exponential (-ℝ sectorAction positive beta eta U)) *ℝ
     Exp.expReal exponential (-ℝ sectorAction negative beta eta U)
  factorGibbs expAdd beta eta U =
    trans (cong (λ a → Exp.expReal exponential (-ℝ a)) (actionSplit beta eta U))
      (trans (cong (Exp.expReal exponential)
        (trans (negℝ-add (sectorAction boundary beta eta U +ℝ sectorAction positive beta eta U)
          (sectorAction negative beta eta U))
          (cong (_+ℝ (-ℝ sectorAction negative beta eta U))
            (negℝ-add (sectorAction boundary beta eta U) (sectorAction positive beta eta U)))))
        (trans (expAdd ((-ℝ sectorAction boundary beta eta U) +ℝ (-ℝ sectorAction positive beta eta U))
          (-ℝ sectorAction negative beta eta U))
          (cong (_*ℝ Exp.expReal exponential (-ℝ sectorAction negative beta eta U))
            (expAdd (-ℝ sectorAction boundary beta eta U) (-ℝ sectorAction positive beta eta U)))))

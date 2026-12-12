module DASHI.Geometry.SSP369CylinderFactorContractionExact where

-- Cut72: compact supplied factors on the existing native address;
-- same signed local kernels and terminal readout as Cuts67-71.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Properties as RP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import DASHI.Foundations.RecursiveRadixHypervoxel as H
open import DASHI.Geometry.SSP369CylinderPathOperatorExact
open import DASHI.Geometry.SSP369CylinderMassExact
open H using (Axis3; axis-low; axis-mid; axis-high; address-root; address-refine; block-cons; block-root)

data Factors : Nat → Set where
  unit : Factors zero
  snoc : ∀ {n} → Factors n → (Axis3 → ℚ) → Factors (suc n)

factorField : ∀ {n} → Factors n → Field n
factorField unit address-root = 1ℚ
factorField (snoc f u) (address-refine p (block-cons a block-root)) =
  factorField f p * u a

hat : (Axis3 → ℚ) → Axis3 → ℚ
hat u j = axisSum (λ a → row j a * u a)

factorTransform : ∀ {n} (f : Factors n) → Site n → ℚ
factorTransform unit address-root = 1ℚ
factorTransform (snoc f u) (address-refine e (block-cons j block-root)) =
  factorTransform f e * hat u j

transformFactorExact : ∀ {n} (f : Factors n) e →
  transform (factorField f) e ≡ factorTransform f e
transformFactorExact unit address-root = refl
transformFactorExact (snoc f u) (address-refine e (block-cons j block-root)) =
  trans (siteSumCong _ _ (λ p →
    trans (axisSumCong _ _ (λ a →
      solve 4 (λ x y z w → (x :* y) :* (z :* w) := (x :* z) :* (y :* w))
        refl (mode e p) (row j a) (factorField f p) (u a)))
      (axisSumScaleLeft (λ a → row j a * u a) (mode e p * factorField f p))))
    (trans (siteSumScale (λ p → mode e p * factorField f p) (hat u j))
      (cong (_* hat u j) (transformFactorExact f e)))

amp : ∀ {n} → Factors n → Site n → Field n
amp unit address-root address-root = 1ℚ
amp (snoc f u) (address-refine e (block-cons j block-root))
               (address-refine p (block-cons a block-root)) =
  amp f e p * localAmplitude (hat u) a j

ampExact : ∀ {n} (f : Factors n) e p →
  amp f e p ≡ (mode e p * modeWeight e) * transform (factorField f) e
ampExact unit address-root address-root = refl
ampExact (snoc f u) (address-refine e (block-cons j block-root))
                    (address-refine p (block-cons a block-root))
  rewrite ampExact f e p
        | transformFactorExact f e
        | transformFactorExact (snoc f u) (append e j) =
  solve 6 (λ a b c d e h →
    ((a :* b) :* c) :* ((d :* e) :* h) :=
      ((a :* e) :* (b :* d)) :* (c :* h))
    refl (mode e p) (modeWeight e) (factorTransform f e)
         (axisWeight j) (row j a) (hat u j)

-- Bilinear cylinder overlap of native spectral factors.
overlap : ∀ {n} → Cylinder n → Factors n → Factors n → Site n → Site n → ℚ
overlap c f g e h = cylinderSum c (λ p → amp f e p * amp g h p)

overlapFixed : ∀ {n} (f g : Factors n) u v p e h x j k →
  overlap (leaf (append p x)) (snoc f u) (snoc g v) (append e j) (append h k)
  ≡ overlap (leaf p) f g e h * fixedKernel (hat u) (hat v) x j k
overlapFixed f g u v p e h x j k =
  solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d))
    refl (amp f e p) (localAmplitude (hat u) x j)
         (amp g h p) (localAmplitude (hat v) x k)

-- Spell out the native snoc reductions by a pointwise lemma. This
-- makes the free-axis contraction independent of the prefix length.
ampAppend : ∀ {n} (f : Factors n) u e p j a →
  amp (snoc f u) (append e j) (append p a) ≡ amp f e p * localAmplitude (hat u) a j
ampAppend f u e p j a = refl

overlapFree : ∀ {n} (c : Cylinder n) (f g : Factors n) u v e h j k →
  overlap (free c) (snoc f u) (snoc g v) (append e j) (append h k)
  ≡ overlap c f g e h * freeKernel (hat u) (hat v) j k
overlapFree c f g u v e h j k =
  trans (cylCong c _ _ (λ p →
    trans (axisSumCong _ _ (λ x →
      solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d))
        refl (amp f e p) (localAmplitude (hat u) x j)
             (amp g h p) (localAmplitude (hat v) x k)))
      (trans (axisSumScaleLeft (λ x → fixedKernel (hat u) (hat v) x j k) (amp f e p * amp g h p))
        (cong ((amp f e p * amp g h p) *_) (childKernelSum (hat u) (hat v) j k)))))
    (cylScale c (λ p → amp f e p * amp g h p) (freeKernel (hat u) (hat v) j k))

-- Fold paired native mode indices together; identical to nested sums.
pairSiteSum : ∀ {n} → (Site n → Site n → ℚ) → ℚ
pairSiteSum {zero} F = F address-root address-root
pairSiteSum {suc n} F = pairSiteSum {n} (λ e h →
  axisSum (λ j → axisSum (λ k → F (append e j) (append h k))))

pairSiteCong : ∀ {n} (F G : Site n → Site n → ℚ) →
  (∀ e h → F e h ≡ G e h) → pairSiteSum F ≡ pairSiteSum G
pairSiteCong {zero} F G eq = eq address-root address-root
pairSiteCong {suc n} F G eq =
  pairSiteCong {n} _ _ (λ e h → axisSumCong _ _ (λ j → axisSumCong _ _ (λ k →
    eq (append e j) (append h k))))

pairSiteExact : ∀ {n} (F : Site n → Site n → ℚ) →
  pairSiteSum F ≡ siteSum (λ e → siteSum (F e))
pairSiteExact {zero} F = refl
pairSiteExact {suc n} F =
  trans (pairSiteExact {n} (λ e h → axisSum (λ j → axisSum (λ k → F (append e j) (append h k)))))
    (siteSumCong _ _ (λ e →
      siteAxisSwap (λ h j → axisSum (λ k → F (append e j) (append h k)))))

-- A shell contraction over native factor data. Reading the last local
-- kernel backward is equivalent to the forward coefficient table.
contract : ∀ {n} → Cylinder n → Factors n → Factors n → Readout → ℚ
contract (leaf address-root) unit unit F = F 0ℚ 0ℚ
contract (leaf (address-refine p (block-cons x block-root))) (snoc f u) (snoc g v) F =
  contract (leaf p) f g (pull (fixedKernel (hat u) (hat v) x) F)
contract (free c) (snoc f u) (snoc g v) F =
  contract c f g (pull (freeKernel (hat u) (hat v)) F)

pullScale : ∀ a K F s q →
  axisSum (λ j → axisSum (λ k → (a * K j k) * F (s + eigen j) (q + eigen k)))
  ≡ a * pull K F s q
pullScale a K F s q =
  trans (axisSumCong _ _ (λ j →
    trans (axisSumCong _ _ (λ k → RP.*-assoc a (K j k) (F (s + eigen j) (q + eigen k))))
      (axisSumScaleLeft (λ k → K j k * F (s + eigen j) (q + eigen k)) a)))
    (axisSumScaleLeft (λ j → axisSum (λ k → K j k * F (s + eigen j) (q + eigen k))) a)

-- Whole-depth contraction invariant for arbitrary terminal readout.
contractExact : ∀ {n} (c : Cylinder n) (f g : Factors n) F →
  contract c f g F ≡ pairSiteSum (λ e h → overlap c f g e h * F (shellValue e) (shellValue h))
contractExact (leaf address-root) unit unit F =
  sym (RP.*-identityˡ (F 0ℚ 0ℚ))
contractExact (leaf (address-refine p (block-cons x block-root))) (snoc f u) (snoc g v) F =
  trans (contractExact (leaf p) f g (pull (fixedKernel (hat u) (hat v) x) F))
    (pairSiteCong _ _ (λ e h →
      trans (sym (pullScale (overlap (leaf p) f g e h) (fixedKernel (hat u) (hat v) x)
        F (shellValue e) (shellValue h)))
        (axisSumCong _ _ (λ j → axisSumCong _ _ (λ k →
          cong (λ z → z * F (shellValue e + eigen j) (shellValue h + eigen k))
            (sym (overlapFixed f g u v p e h x j k)))))))
contractExact (free c) (snoc f u) (snoc g v) F =
  trans (contractExact c f g (pull (freeKernel (hat u) (hat v)) F))
    (pairSiteCong _ _ (λ e h →
      trans (sym (pullScale (overlap c f g e h) (freeKernel (hat u) (hat v))
        F (shellValue e) (shellValue h)))
        (axisSumCong _ _ (λ j → axisSumCong _ _ (λ k →
          cong (λ z → z * F (shellValue e + eigen j) (shellValue h + eigen k))
            (sym (overlapFree c f g u v e h j k)))))))

-- Readout factors are independent of the site; move them out of its
-- cylinder sum. The two terms may differ, preserving cross terms.
termFactor : ∀ {n} t (f : Factors n) e p →
  term t (factorField f) e p ≡ amp f e p * power (diff three (shellValue e)) t
termFactor t f e p =
  trans (sym (RP.*-assoc (mode e p * modeWeight e) (transform (factorField f) e)
    (power (diff three (shellValue e)) t)))
    (cong (λ z → z * power (diff three (shellValue e)) t) (sym (ampExact f e p)))

termPair : ∀ {n} (c : Cylinder n) t (f g : Factors n) e h →
  cylinderSum c (λ p → term t (factorField f) e p * term t (factorField g) h p)
  ≡ overlap c f g e h * terminalReadout t (shellValue e) (shellValue h)
termPair c t f g e h =
  trans (cylCong c _ _ (λ p →
    trans (cong₂ _*_ (termFactor t f e p) (termFactor t g h p))
      (solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d))
        refl (amp f e p) (power (diff three (shellValue e)) t)
             (amp g h p) (power (diff three (shellValue h)) t))))
    (cylScale c (λ p → amp f e p * amp g h p) (terminalReadout t (shellValue e) (shellValue h)))

-- Direct link to the actual native terminal evolution, bilinear form.
-- In particular f=g is squared mass; f/=g is the signed cross term.
factorPairTerminal : ∀ {n} (c : Cylinder n) t (f g : Factors n) →
  contract c f g (terminalReadout t) ≡
    cylinderSum c (λ p → iterate t (factorField f) p * iterate t (factorField g) p) * sq (power six n)
factorPairTerminal {n} c t f g =
  trans (contractExact c f g (terminalReadout t))
    (trans (pairSiteExact (λ e h → overlap c f g e h * terminalReadout t (shellValue e) (shellValue h)))
      (trans (siteSumCong _ _ (λ e → siteSumCong _ _ (λ h → sym (termPair c t f g e h))))
        (trans (sym (siteSumCong _ _ (λ e → cylSiteSwap c (λ p h → term t (factorField f) e p * term t (factorField g) h p))))
          (trans (sym (cylSiteSwap c (λ p e → siteSum (λ h → term t (factorField f) e p * term t (factorField g) h p))))
            (trans (cylCong c _ _ (λ p →
              sym (sumProduct (λ e → term t (factorField f) e p) (λ h → term t (factorField g) h p))))
              (trans (cylCong c _ _ (λ p →
                trans (cong₂ _*_ (terminalExact t (factorField f) p) (terminalExact t (factorField g) p))
                  (solve 3 (λ a b c → (a :* c) :* (b :* c) := (a :* b) :* (c :* c))
                    refl (iterate t (factorField f) p) (iterate t (factorField g) p) (power six n))))
                (cylScale c (λ p → iterate t (factorField f) p * iterate t (factorField g) p) (sq (power six n)))))))))


-- Cut74: the same native tables admit every supplied rational scalar
-- shell multiplier, not just powers of the path shift. Keep the exact
-- scaled inverse convention, so no reciprocal proof or new carrier.
shellAction : ∀ {n} → (ℚ → ℚ) → Field n → Field n
shellAction h f = scaledInverse (λ e → transform f e * h (shellValue e))

shellTerm : ∀ {n} → (ℚ → ℚ) → Field n → Site n → Field n
shellTerm h f e p = (mode e p * modeWeight e) * (transform f e * h (shellValue e))

shellReadout : (ℚ → ℚ) → (ℚ → ℚ) → Readout
shellReadout h k s q = h s * k q

shellTermFactor : ∀ {n} h (f : Factors n) e p →
  shellTerm h (factorField f) e p ≡ amp f e p * h (shellValue e)
shellTermFactor h f e p =
  trans (sym (RP.*-assoc (mode e p * modeWeight e) (transform (factorField f) e)
    (h (shellValue e))))
    (cong (λ z → z * h (shellValue e)) (sym (ampExact f e p)))

shellTermPair : ∀ {n} (c : Cylinder n) h k (f g : Factors n) e j →
  cylinderSum c (λ p → shellTerm h (factorField f) e p * shellTerm k (factorField g) j p)
  ≡ overlap c f g e j * shellReadout h k (shellValue e) (shellValue j)
shellTermPair c h k f g e j =
  trans (cylCong c _ _ (λ p →
    trans (cong₂ _*_ (shellTermFactor h f e p) (shellTermFactor k g j p))
      (solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d))
        refl (amp f e p) (h (shellValue e)) (amp g j p) (k (shellValue j)))))
    (cylScale c (λ p → amp f e p * amp g j p) (shellReadout h k (shellValue e) (shellValue j)))

-- Even two different terminal multipliers can use the same table.
-- This is a mixed inner-product / cylinder correlation, not a
-- claim that the multiplier is unitary or physically realizable.
factorPairShell : ∀ {n} (c : Cylinder n) h k (f g : Factors n) →
  contract c f g (shellReadout h k) ≡
    cylinderSum c (λ p → shellAction h (factorField f) p * shellAction k (factorField g) p)
factorPairShell c h k f g =
  trans (contractExact c f g (shellReadout h k))
    (trans (pairSiteExact (λ e j → overlap c f g e j * shellReadout h k (shellValue e) (shellValue j)))
      (trans (siteSumCong _ _ (λ e → siteSumCong _ _ (λ j → sym (shellTermPair c h k f g e j))))
        (trans (sym (siteSumCong _ _ (λ e → cylSiteSwap c (λ p j → shellTerm h (factorField f) e p * shellTerm k (factorField g) j p))))
          (trans (sym (cylSiteSwap c (λ p e → siteSum (λ j → shellTerm h (factorField f) e p * shellTerm k (factorField g) j p))))
            (cylCong c _ _ (λ p →
              sym (sumProduct (λ e → shellTerm h (factorField f) e p)
                              (λ j → shellTerm k (factorField g) j p))))))))

-- Recover the original actual path iteration (not just a similar
-- operator), with precisely the inherited common scale.
shellPathExact : ∀ {n} t (f : Field n) p →
  shellAction (λ s → power (diff three s) t) f p ≡ iterate t f p * power six n
shellPathExact = terminalExact

shellIdentity : ∀ {n} (f : Field n) p →
  shellAction (λ _ → 1ℚ) f p ≡ f p * power six n
shellIdentity f p =
  trans (siteSumCong _ _ (λ e →
    cong ((mode e p * modeWeight e) *_) (RP.*-identityʳ (transform f e))))
    (inverseExact f p)

-- Linearity in the source field is needed for coherent mixtures.
transformAdd : ∀ {n} (f g : Field n) e →
  transform (λ p → f p + g p) e ≡ transform f e + transform g e
transformAdd f g e =
  trans (siteSumCong _ _ (λ p →
    solve 3 (λ a b c → a :* (b :+ c) := a :* b :+ a :* c)
      refl (mode e p) (f p) (g p)))
    (siteSumAdd (λ p → mode e p * f p) (λ p → mode e p * g p))

shellActionAdd : ∀ {n} h (f g : Field n) p →
  shellAction h (λ q → f q + g q) p ≡ shellAction h f p + shellAction h g p
shellActionAdd h f g p =
  trans (siteSumCong _ _ (λ e →
    trans (cong (λ z → (mode e p * modeWeight e) * (z * h (shellValue e))) (transformAdd f g e))
      (solve 4 (λ a b c d → a :* ((b :+ c) :* d) := a :* (b :* d) :+ a :* (c :* d))
        refl (mode e p * modeWeight e) (transform f e) (transform g e) (h (shellValue e)))))
    (siteSumAdd (λ e → shellTerm h f e p) (λ e → shellTerm h g e p))

siteSumZero : ∀ {n} → siteSum {n} (λ _ → 0ℚ) ≡ 0ℚ
siteSumZero {zero} = refl
siteSumZero {suc n} = siteSumZero {n}

shellActionZero : ∀ {n} h (p : Site n) → shellAction h (λ _ → 0ℚ) p ≡ 0ℚ
shellActionZero h p =
  trans (siteSumCong _ _ (λ e →
    trans (cong (λ z → (mode e p * modeWeight e) * (z * h (shellValue e)))
      (trans (siteSumCong _ _ (λ q → RP.*-zeroʳ (mode e q))) siteSumZero))
      (trans (cong ((mode e p * modeWeight e) *_) (RP.*-zeroˡ (h (shellValue e))))
        (RP.*-zeroʳ (mode e p * modeWeight e)))))
    siteSumZero


-- Cut74: the other resolution of identity, now summing over actual
-- physical sites. The weights belong to the second mode, not the site.
axisDualResolution : ∀ j k →
  axisSum (λ a → (row j a * row k a) * axisWeight k) ≡ axisDelta j k
axisDualResolution axis-low axis-low = refl
axisDualResolution axis-low axis-mid = refl
axisDualResolution axis-low axis-high = refl
axisDualResolution axis-mid axis-low = refl
axisDualResolution axis-mid axis-mid = refl
axisDualResolution axis-mid axis-high = refl
axisDualResolution axis-high axis-low = refl
axisDualResolution axis-high axis-mid = refl
axisDualResolution axis-high axis-high = refl

dualKernel : ∀ {n} → Site n → Site n → Site n → ℚ
dualKernel e j p = (mode e p * mode j p) * modeWeight j

dualResolution : ∀ {n} (e j : Site n) →
  siteSum (λ p → dualKernel e j p) ≡ scaledDelta e j
dualResolution address-root address-root = refl
dualResolution (address-refine e (block-cons a block-root))
               (address-refine j (block-cons b block-root)) =
  trans (siteSumCong _ _ (λ p →
    trans (axisSumCong _ _ (λ x →
      solve 6 (λ u v w x y z →
        ((u :* x) :* (v :* y)) :* (w :* z) :=
        ((u :* v) :* w) :* ((x :* y) :* z))
        refl (mode e p) (mode j p) (modeWeight j)
             (row a x) (row b x) (axisWeight b)))
      (trans (axisSumScaleLeft (λ x → (row a x * row b x) * axisWeight b)
                              (dualKernel e j p))
        (cong (dualKernel e j p *_) (axisDualResolution a b)))))
    (trans (siteSumScale (λ p → dualKernel e j p) (axisDelta a b))
      (cong (_* axisDelta a b) (dualResolution e j)))

-- Forward transform of the original scaled inverse, on the SAME
-- native carrier. No division, new basis, or extensionality axiom.
transformInverse : ∀ {n} (z : Field n) e →
  transform (scaledInverse z) e ≡ z e * power six n
transformInverse z e =
  trans (siteSumCong _ _ (λ p →
    trans (sym (siteSumScaleLeft (λ j → (mode j p * modeWeight j) * z j) (mode e p)))
      (siteSumCong _ _ (λ j →
        solve 4 (λ a b c d → a :* ((b :* c) :* d) := ((a :* b) :* c) :* d)
          refl (mode e p) (mode j p) (modeWeight j) (z j)))))
    (trans (siteSumSwap (λ p j → dualKernel e j p * z j))
      (trans (siteSumCong _ _ (λ j →
        trans (siteSumScale (λ p → dualKernel e j p) (z j))
          (cong (_* z j) (dualResolution e j))))
        (deltaSelect e z)))

-- All finite successive SAME-SHELL multipliers fuse before acquiring
-- a cylinder table. Each scaled action introduces 6^n; after removing
-- that common scale the usual product law has no extra factor.
shellCompose : ∀ {n} h k (f : Field n) p →
  shellAction h (shellAction k f) p ≡
  shellAction (λ s → k s * h s) f p * power six n
shellCompose {n} h k f p =
  trans (siteSumCong _ _ (λ e →
    trans (cong (λ z → (mode e p * modeWeight e) * (z * h (shellValue e)))
      (transformInverse (λ j → transform f j * k (shellValue j)) e))
      (solve 5 (λ w a b c d →
        w :* (((a :* b) :* c) :* d) := (w :* (a :* (b :* d))) :* c)
        refl (mode e p * modeWeight e) (transform f e)
          (k (shellValue e)) (power six n) (h (shellValue e)))))
    (siteSumScale (λ e → shellTerm (λ s → k s * h s) f e p) (power six n))

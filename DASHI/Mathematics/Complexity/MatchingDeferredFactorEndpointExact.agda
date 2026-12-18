module DASHI.Mathematics.Complexity.MatchingDeferredFactorEndpointExact where

-- Paper9 deferred projective scale (#1546/#1559) is the optimization
-- donor. Classical multilinearity of determinant/permanent is the
-- mathematical authority. Here the consumer is absolute, not a ratio:
-- retain the factor ledger and reopen exactly when the consumer asks.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicTreeGaugeCanonicalFreeBasisExact as F
import DASHI.Physics.YangMills.BalabanClayGate4FiniteCoordinateMatrixEquivalenceExact as M
import DASHI.Mathematics.Complexity.ParityMatchingCoordinateExact as P
import DASHI.Mathematics.Complexity.ParityMatchingSubsetConsumerExact as Cache

scaleMass : ℚ → P.Mass → P.Mass
scaleMass g = P.scale g false

zeroScale : ∀ g → g * 0ℚ ≡ 0ℚ
zeroScale = Ring.solve-∀
oneScale : ∀ g → 1ℚ * g ≡ g
oneScale = Ring.solve-∀
assoc : ∀ a b c → (a * b) * c ≡ a * (b * c)
assoc = Ring.solve-∀
reorder : ∀ g h w x → (g * w) * (h * x) ≡ (g * h) * (w * x)
reorder = Ring.solve-∀
dist : ∀ g a b → g * (a + b) ≡ g * a + g * b
dist = Ring.solve-∀

scalePlus : ∀ g a b → scaleMass g (P.plus a b) ≡
  P.plus (scaleMass g a) (scaleMass g b)
scalePlus g (a , b) (c , d) rewrite dist g a c | dist g b d = refl

scaleCompose : ∀ g h w p v →
  P.scale (g * w) p (scaleMass h v) ≡ scaleMass (g * h) (P.scale w p v)
scaleCompose g h w false (a , b)
  rewrite reorder g h w a | reorder g h w b = refl
scaleCompose g h w true (a , b)
  rewrite reorder g h w b | reorder g h w a = refl

foldPointwise : ∀ {A : Set} (f g : P.Choice A → P.Mass) cs →
  (∀ c → f c ≡ g c) → P.foldChoices f cs ≡ P.foldChoices g cs
foldPointwise f g [] eq = refl
foldPointwise f g (c ∷ cs) eq =
  cong₂ P.plus (eq c) (foldPointwise f g cs eq)

scaleFold : ∀ {A : Set} k (f : P.Choice A → P.Mass) cs →
  P.foldChoices (λ c → scaleMass k (f c)) cs ≡ scaleMass k (P.foldChoices f cs)
scaleFold k f [] rewrite zeroScale k = refl
scaleFold k f (c ∷ cs) =
  trans (cong (P.plus (scaleMass k (f c))) (scaleFold k f cs))
    (sym (scalePlus k (f c) (P.foldChoices f cs)))

scaleRow : ∀ {n} → ℚ → F.Vec ℚ n → F.Vec ℚ n
scaleRow g F.vnil = F.vnil
scaleRow g (x F.v∷ xs) = (g * x) F.v∷ scaleRow g xs

rowEntry : ∀ {n} g (r : F.Vec ℚ n) i →
  F.lookupVec (scaleRow g r) i ≡ g * F.lookupVec r i
rowEntry g (x F.v∷ xs) F.fzero = refl
rowEntry g (x F.v∷ xs) (F.fsuc i) = rowEntry g xs i

scaleRows : ∀ {n rows} → F.Vec ℚ rows →
  F.Vec (F.Vec ℚ n) rows → F.Vec (F.Vec ℚ n) rows
scaleRows F.vnil F.vnil = F.vnil
scaleRows (g F.v∷ gs) (r F.v∷ rs) = scaleRow g r F.v∷ scaleRows gs rs

factor : ∀ {n} → F.Vec ℚ n → ℚ
factor F.vnil = 1ℚ
factor (g F.v∷ gs) = g * factor gs

-- Every surviving matching uses exactly one entry of every row.
-- No invertibility or positivity of the supplied row factors is needed.
matchingScale : ∀ {n rows} (gs : F.Vec ℚ rows)
  (rs : F.Vec (F.Vec ℚ n) rows) cs →
  P.matching (scaleRows gs rs) cs ≡ scaleMass (factor gs) (P.matching rs cs)
matchingScale F.vnil F.vnil [] rewrite oneScale 1ℚ | zeroScale 1ℚ = refl
matchingScale F.vnil F.vnil (c ∷ cs) rewrite zeroScale 1ℚ = refl
matchingScale (g F.v∷ gs) (r F.v∷ rs) cs =
  trans (foldPointwise _ _ (P.choices cs) (λ c →
    trans
      (cong₂ (λ w m → P.scale w (P.Choice.oddPosition c) m)
        (rowEntry g r (P.Choice.chosen c))
        (matchingScale gs rs (P.Choice.rest c)))
      (scaleCompose g (factor gs) (F.lookupVec r (P.Choice.chosen c))
        (P.Choice.oddPosition c) (P.matching rs (P.Choice.rest c)))))
    (scaleFold (g * factor gs)
      (λ c → P.scale (F.lookupVec r (P.Choice.chosen c))
        (P.Choice.oddPosition c) (P.matching rs (P.Choice.rest c))) (P.choices cs))

cachedScale : ∀ {n} (gs : F.Vec ℚ n) (a : M.FiniteMatrix ℚ n) →
  Cache.cachedChannels (scaleRows gs a) ≡
  scaleMass (factor gs) (Cache.cachedChannels a)
cachedScale {n} gs a =
  trans (Cache.channelsCorrect (scaleRows gs a))
    (trans (matchingScale gs a (F.allFin n))
      (cong (scaleMass (factor gs)) (sym (Cache.channelsCorrect a))))

-- Two parity values compose on disconnected balanced support blocks,
-- conditional on the actual matching enumeration factoring into them.
-- The global row/column reordering parity is a single channel swap.
combine : P.Mass → P.Mass → P.Mass
combine (p , q) (r , s) = (p * r + q * s , p * s + q * r)

unsignedCombineLaw : ∀ p q r s →
  (p * r + q * s) + (p * s + q * r) ≡ (p + q) * (r + s)
unsignedCombineLaw = Ring.solve-∀
signedCombineLaw : ∀ p q r s →
  (p * r + q * s) - (p * s + q * r) ≡ (p - q) * (r - s)
signedCombineLaw = Ring.solve-∀

unsignedCombine : ∀ a b → P.unsigned (combine a b) ≡ P.unsigned a * P.unsigned b
unsignedCombine (p , q) (r , s) = unsignedCombineLaw p q r s
signedCombine : ∀ a b → P.signed (combine a b) ≡ P.signed a * P.signed b
signedCombine (p , q) (r , s) = signedCombineLaw p q r s

-- Absolute endpoint values, not projective equality. No full factor
-- product is needed to compute a normalized matching; the product is
-- an explicit decoder. Factor discovery and bit-cost are separate.
compactPermanent : ∀ {n} (gs : F.Vec ℚ n) (a : M.FiniteMatrix ℚ n) →
  P.permanent (scaleRows gs a) ≡ factor gs * P.unsigned (Cache.cachedChannels a)
compactPermanent {n} gs a =
  trans (cong P.unsigned (matchingScale gs a (F.allFin n)))
    (trans (P.unsignedScale (factor gs) false (P.channels a))
      (cong (factor gs *_) (cong P.unsigned (sym (Cache.channelsCorrect a)))))

compactDeterminant : ∀ {n} (gs : F.Vec ℚ n) (a : M.FiniteMatrix ℚ n) →
  P.determinant (scaleRows gs a) ≡ factor gs * P.signed (Cache.cachedChannels a)
compactDeterminant {n} gs a =
  trans (cong P.signed (matchingScale gs a (F.allFin n)))
    (trans (P.signedScale (factor gs) false (P.channels a))
      (cong (factor gs *_) (cong P.signed (sym (Cache.channelsCorrect a)))))

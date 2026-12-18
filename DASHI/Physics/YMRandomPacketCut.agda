{-# OPTIONS --safe #-}
module DASHI.Physics.YMRandomPacketCut where

-- Johl Brown / DASHI, ChatGPT-assisted, 14 December 2026.
-- New discrete extension of TG158, JP3–4, "Joint phase population and
-- thermal pinching of noncommuting relative actors", chboishabba/dashi_agda
-- 7a902b23b4359b92c60578c86aaf26c7bfa9664d,
-- Docs/physics/YMClayP408JointPhasePinching20261214.md.
-- Count every relative offset once. Amplitudes and squared matrix-entry
-- weights are rational. This establishes the finite numerator only.
-- No positivity of cut kernels, continuous averaging or mass gap is assumed.

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Ring

-- The lower energy is r + 1 grid steps from the next packet boundary.
-- A point on the boundary belongs to the new packet. Further boundaries
-- cannot separate this pair a second time.
crosses : Nat → Nat → Bool
crosses zero    r       = false
crosses (suc g) zero    = true
crosses (suc g) (suc r) = crosses g r

minimum : Nat → Nat → Nat
minimum zero    w       = zero
minimum (suc g) zero    = zero
minimum (suc g) (suc w) = suc (minimum g w)

tail : (Nat → Bool) → Nat → Bool
tail f r = f (suc r)

count : Nat → (Nat → Bool) → Nat
count zero    f = zero
count (suc w) f with f zero
... | true  = suc (count w (tail f))
... | false = count w (tail f)

no-crossing : ∀ w → count w (crosses zero) ≡ zero
no-crossing zero    = refl
no-crossing (suc w) = no-crossing w

separated-count : ∀ g w → count w (crosses g) ≡ minimum g w
separated-count zero    w       = no-crossing w
separated-count (suc g) zero    = refl
separated-count (suc g) (suc w) = cong suc (separated-count g w)

-- Each offset contributes the sum over packets of squared differences.
-- In a split pair each amplitude occurs in its own packet against zero.
pairCost : ℚ → ℚ → ℚ → Bool → ℚ
pairCost a s t false = a * ((s - t) * (s - t))
pairCost a s t true  = a * (s * s + t * t)

extra : ℚ → ℚ → ℚ → ℚ
extra a s t = a * (s * t + s * t)

copies : Nat → ℚ → ℚ
copies zero    x = 0ℚ
copies (suc n) x = x + copies n x

total : Nat → (Nat → Bool) → ℚ → ℚ → ℚ → ℚ
total zero    f a s t = 0ℚ
total (suc w) f a s t = pairCost a s t (f zero) + total w (tail f) a s t

private
  empty : 0ℚ ≡ 0ℚ + 0ℚ
  empty = refl

  same-step : ∀ x y z → x + (y + z) ≡ (x + y) + z
  same-step x y z = Ring.solve-∀ x y z

  split-step : ∀ a s t y z →
    a * (s * s + t * t) + (y + z) ≡
    (a * ((s - t) * (s - t)) + y) + (a * (s * t + s * t) + z)
  split-step a s t y z = Ring.solve-∀ a s t y z

-- Any binary partition history is allowed here if both amplitudes are kept.
-- Projecting out one endpoint changes the inputs to the cost itself.
total-by-count : ∀ w f a s t →
  total w f a s t ≡
  copies w (pairCost a s t false) + copies (count w f) (extra a s t)
total-by-count zero f a s t = empty
total-by-count (suc w) f a s t with f zero
... | true = trans
  (cong (λ z → pairCost a s t true + z) (total-by-count w (tail f) a s t))
  (split-step a s t (copies w (pairCost a s t false))
    (copies (count w (tail f)) (extra a s t)))
... | false = trans
  (cong (λ z → pairCost a s t false + z) (total-by-count w (tail f) a s t))
  (same-step (pairCost a s t false) (copies w (pairCost a s t false))
    (copies (count w (tail f)) (extra a s t)))

-- For positive w divide both sides by w to obtain the mean.
packet-cost : ∀ g w a s t →
  total w (crosses g) a s t ≡
  copies w (a * ((s - t) * (s - t))) +
  copies (minimum g w) (a * (s * t + s * t))
packet-cost g w a s t = trans (total-by-count w (crosses g) a s t)
  (cong (λ n → copies w (pairCost a s t false) + copies n (extra a s t))
    (separated-count g w))


-- A fixed high-energy projector can keep t = 1 and discard s = 1 + d.
-- The uncut difference scales as d² whereas the projected cost is constant,
-- for every offset, even before introducing any random packet boundary.
uncut-neighbours : ∀ a d →
  a * (((1ℚ + d) - 1ℚ) * ((1ℚ + d) - 1ℚ)) ≡ a * (d * d)
uncut-neighbours a d = Ring.solve-∀ a d

projected-neighbours : ∀ a b → pairCost a 0ℚ 1ℚ b ≡ a
projected-neighbours a false = same a
  where
  same : ∀ x → x * ((0ℚ - 1ℚ) * (0ℚ - 1ℚ)) ≡ x
  same x = Ring.solve-∀ x
projected-neighbours a true = split a
  where
  split : ∀ x → x * (0ℚ * 0ℚ + 1ℚ * 1ℚ) ≡ x
  split x = Ring.solve-∀ x

-- Independent offsets form a Cartesian grid. Count the second row of
-- residues whenever the first event occurs. Using the same offset twice
-- would count the diagonal and would not give this square law.
open import Agda.Builtin.Nat using () renaming (_+_ to _+ℕ_; _*_ to _*ℕ_)

bothCount : Nat → (Nat → Bool) → Nat → (Nat → Bool) → Nat
bothCount zero    f v h = zero
bothCount (suc w) f v h with f zero
... | true  = count v h +ℕ bothCount w (tail f) v h
... | false = bothCount w (tail f) v h

independent-count : ∀ w f v h →
  bothCount w f v h ≡ count w f *ℕ count v h
independent-count zero    f v h = refl
independent-count (suc w) f v h with f zero
... | true  = cong (λ n → count v h +ℕ n) (independent-count w (tail f) v h)
... | false = independent-count w (tail f) v h

-- Adjacent means crossing exactly one boundary. The next two boundaries
-- are r + 1 and w + r + 1 steps ahead. For g ≤ w the second is out of reach.
exactlyOne : Bool → Bool → Bool
exactlyOne x false = x
exactlyOne x true  = false

adjacent : Nat → Nat → Nat → Bool
adjacent g w r = exactlyOne (crosses g r) (crosses g (w +ℕ r))

private
  beyond : ∀ g slack r → crosses g ((g +ℕ slack) +ℕ r) ≡ false
  beyond zero    slack r = refl
  beyond (suc g) slack r = beyond g slack r

  count-cong : ∀ w (f h : Nat → Bool) → (∀ r → f r ≡ h r) → count w f ≡ count w h
  count-cong zero f h eq = refl
  count-cong (suc w) f h eq with f zero | h zero | eq zero
  ... | true  | true  | refl = cong suc
    (count-cong w (tail f) (tail h) (λ r → eq (suc r)))
  ... | false | false | refl =
    count-cong w (tail f) (tail h) (λ r → eq (suc r))

  minimum-with-slack : ∀ g slack → minimum g (g +ℕ slack) ≡ g
  minimum-with-slack zero    slack = refl
  minimum-with-slack (suc g) slack = cong suc (minimum-with-slack g slack)

adjacent-count : ∀ g slack →
  count (g +ℕ slack) (adjacent g (g +ℕ slack)) ≡ g
adjacent-count g slack = trans
  (count-cong (g +ℕ slack) (adjacent g (g +ℕ slack)) (crosses g)
    (λ r → cong (exactlyOne (crosses g r)) (beyond g slack r)))
  (trans (separated-count g (g +ℕ slack)) (minimum-with-slack g slack))

two-adjacent-count : ∀ g slack →
  bothCount (g +ℕ slack) (adjacent g (g +ℕ slack))
            (g +ℕ slack) (adjacent g (g +ℕ slack)) ≡ g *ℕ g
two-adjacent-count g slack = trans
  (independent-count (g +ℕ slack) (adjacent g (g +ℕ slack))
                     (g +ℕ slack) (adjacent g (g +ℕ slack)))
  (cong (λ n → n *ℕ n) (adjacent-count g slack))

equal-energy-zero : ∀ w →
  bothCount w (adjacent zero w) w (adjacent zero w) ≡ zero
equal-energy-zero w = two-adjacent-count zero w

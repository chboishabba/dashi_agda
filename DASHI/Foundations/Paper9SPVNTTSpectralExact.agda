module DASHI.Foundations.Paper9SPVNTTSpectralExact where

-- Classical finite Fourier/NTT algebra, with the actual asymmetric
-- normalization (forward unscaled; inverse multiplied by invN).
-- Reuse the scalar reduction insight of ShorCyclicCharacterResolutionExact,
-- NOT its assumed complex-field inversion authority. Equality laws below
-- are ordinary commutative field laws. No Fourier identity is a premise.
open import DASHI.Core.Prelude
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)

module Algebra (A : Set) (z e : A) (add mul : A → A → A)
  (aa : ∀ a b c → add (add a b) c ≡ add a (add b c))
  (ac : ∀ a b → add a b ≡ add b a)
  (az : ∀ a → add z a ≡ a)
  (ma : ∀ a b c → mul (mul a b) c ≡ mul a (mul b c))
  (mc : ∀ a b → mul a b ≡ mul b a)
  (mz : ∀ a → mul z a ≡ z)
  (me : ∀ a → mul e a ≡ a)
  (dist : ∀ a b c → mul a (add b c) ≡ add (mul a b) (mul a c))
  (cancelAdd : ∀ {a b c} → add a c ≡ add b c → a ≡ b)
  (fixed : ∀ a b → (a ≡ e → ⊥) → mul a b ≡ b → b ≡ z) where

  shuffle : (op : A → A → A) →
    (∀ a b c → op (op a b) c ≡ op a (op b c)) →
    (∀ a b → op a b ≡ op b a) →
    ∀ a b c d → op (op a b) (op c d) ≡ op (op a c) (op b d)
  shuffle op assoc comm a b c d =
    trans (assoc a b (op c d))
      (trans (cong (op a) (sym (assoc b c d)))
        (trans (cong (λ x → op a (op x d)) (comm b c))
          (trans (cong (op a) (assoc c b d))
            (sym (assoc a c (op b d))))))

  sum : Nat → (Nat → A) → A
  sum zero f = z
  sum (suc n) f = add (sum n f) (f n)

  sumCong : ∀ n (f g : Nat → A) → (∀ i → f i ≡ g i) → sum n f ≡ sum n g
  sumCong zero f g h = refl
  sumCong (suc n) f g h = cong₂ add (sumCong n f g h) (h n)

  sumCongBounded : ∀ n (f g : Nat → A) →
    (∀ i → i < n → f i ≡ g i) → sum n f ≡ sum n g
  sumCongBounded zero f g h = refl
  sumCongBounded (suc n) f g h =
    cong₂ add (sumCongBounded n f g (λ i lt → h i (≤-trans lt (n≤1+n n))))
      (h n ≤-refl)

  sumZero : ∀ n → sum n (λ _ → z) ≡ z
  sumZero zero = refl
  sumZero (suc n) = trans (cong (λ v → add v z) (sumZero n)) (az z)

  sumAdd : ∀ n (f g : Nat → A) →
    sum n (λ i → add (f i) (g i)) ≡ add (sum n f) (sum n g)
  sumAdd zero f g = sym (az z)
  sumAdd (suc n) f g =
    trans (cong (λ v → add v (add (f n) (g n))) (sumAdd n f g))
      (shuffle add aa ac (sum n f) (sum n g) (f n) (g n))

  sumScale : ∀ n s (f : Nat → A) →
    mul s (sum n f) ≡ sum n (λ i → mul s (f i))
  sumScale zero s f = trans (mc s z) (mz s)
  sumScale (suc n) s f =
    trans (dist s (sum n f) (f n))
      (cong (λ v → add v (mul s (f n))) (sumScale n s f))

  sumScaleRight : ∀ n s (f : Nat → A) →
    mul (sum n f) s ≡ sum n (λ i → mul (f i) s)
  sumScaleRight n s f =
    trans (mc (sum n f) s)
      (trans (sumScale n s f)
        (sumCong n _ _ (λ i → mc s (f i))))

  sumSwap : ∀ m n (f : Nat → Nat → A) →
    sum m (λ i → sum n (f i)) ≡ sum n (λ j → sum m (λ i → f i j))
  sumSwap zero n f = sym (sumZero n)
  sumSwap (suc m) n f =
    trans (cong (λ v → add v (sum n (f m))) (sumSwap m n f))
      (sym (sumAdd n (λ j → sum m (λ i → f i j)) (f m)))

  sumProduct : ∀ m n (f g : Nat → A) →
    mul (sum m f) (sum n g) ≡ sum m (λ i → sum n (λ j → mul (f i) (g j)))
  sumProduct m n f g =
    trans (sumScaleRight m (sum n g) f)
      (sumCong m _ _ (λ i → sumScale n (f i) g))

  pow : A → Nat → A
  pow a zero = e
  pow a (suc n) = mul a (pow a n)

  powAdd : ∀ a m n → pow a (m + n) ≡ mul (pow a m) (pow a n)
  powAdd a zero n = sym (me (pow a n))
  powAdd a (suc m) n =
    trans (cong (mul a) (powAdd a m n)) (sym (ma a (pow a m) (pow a n)))

  powMul : ∀ a b n → pow (mul a b) n ≡ mul (pow a n) (pow b n)
  powMul a b zero = sym (me e)
  powMul a b (suc n) =
    trans (cong (mul (mul a b)) (powMul a b n))
      (shuffle mul ma mc a b (pow a n) (pow b n))

  powIter : ∀ a i k → pow (pow a i) k ≡ pow a (i * k)
  powIter a i zero rewrite *-zeroʳ i = refl
  powIter a i (suc k) =
    trans (cong (mul (pow a i)) (powIter a i k))
      (trans (sym (powAdd a i (i * k))) (cong (pow a) (sym (*-suc i k))))

  powOne : ∀ n → pow e n ≡ e
  powOne zero = refl
  powOne (suc n) = trans (me (pow e n)) (powOne n)

  geom : Nat → A → A
  geom n a = sum n (pow a)

  -- Telescoping without division, inverse-root assumptions or summation
  -- of geometric series imported from the complex DFT.
  geomBalance : ∀ n a → add (mul a (geom n a)) e ≡ add (geom n a) (pow a n)
  geomBalance zero a = cong (λ v → add v e) (trans (mc a z) (mz a))
  geomBalance (suc n) a =
    trans (cong (λ v → add v e) (dist a (geom n a) (pow a n)))
      (trans (aa (mul a (geom n a)) (mul a (pow a n)) e)
        (trans (cong (add (mul a (geom n a))) (ac (mul a (pow a n)) e))
          (trans (sym (aa (mul a (geom n a)) e (mul a (pow a n))))
            (cong (λ v → add v (mul a (pow a n))) (geomBalance n a)))))

  geomCancel : ∀ n a → pow a n ≡ e → (a ≡ e → ⊥) → geom n a ≡ z
  geomCancel n a root nontrivial =
    fixed a (geom n a) nontrivial
      (cancelAdd (trans (geomBalance n a) (cong (add (geom n a)) root)))

  -- Root powers use a literal asymmetric Fourier chart.
  phase : A → Nat → Nat → A
  phase w i k = pow (pow w i) k

  phaseLiteral : ∀ w i k → phase w i k ≡ pow w (i * k)
  phaseLiteral = powIter

  kernel : Nat → A → A → A → Nat → Nat → Nat → A
  kernel n norm w v t i j =
    sum n (λ k → mul (mul norm (phase v t k)) (mul (phase w i k) (phase w j k)))

  pairRoot : A → A → Nat → Nat → Nat → A
  pairRoot w v t i j = mul (pow v t) (mul (pow w i) (pow w j))

  kernelGeom : ∀ n norm w v t i j →
    kernel n norm w v t i j ≡ mul norm (geom n (pairRoot w v t i j))
  kernelGeom n norm w v t i j =
    trans (sumCong n _ _ (λ k →
      trans (ma norm (phase v t k) (mul (phase w i k) (phase w j k)))
        (cong (mul norm)
          (trans (cong (mul (phase v t k)) (sym (powMul (pow w i) (pow w j) k)))
            (sym (powMul (pow v t) (mul (pow w i) (pow w j)) k))))))
      (sym (sumScale n norm (pow (pairRoot w v t i j))))

  kernelZero : ∀ n norm w v t i j →
    pow (pairRoot w v t i j) n ≡ e →
    (pairRoot w v t i j ≡ e → ⊥) →
    kernel n norm w v t i j ≡ z
  kernelZero n norm w v t i j root nontrivial =
    trans (kernelGeom n norm w v t i j)
      (trans (cong (mul norm) (geomCancel n (pairRoot w v t i j) root nontrivial))
        (trans (mc norm z) (mz norm)))

  kernelOne : ∀ n norm w v t i j →
    pairRoot w v t i j ≡ e → mul norm (sum n (λ _ → e)) ≡ e →
    kernel n norm w v t i j ≡ e
  kernelOne n norm w v t i j diagonal normalized =
    trans (kernelGeom n norm w v t i j)
      (trans (cong (mul norm)
        (trans (cong (geom n) diagonal) (sumCong n _ _ powOne))) normalized)

  forward : Nat → A → (Nat → A) → Nat → A
  forward m w f k = sum m (λ i → mul (phase w i k) (f i))

  inverseProduct : Nat → Nat → Nat → A → A → A → (Nat → A) → (Nat → A) → Nat → A
  inverseProduct n m l norm w v f g t =
    sum n (λ k → mul (mul norm (phase v t k)) (mul (forward m w f k) (forward l w g k)))

  term : A → A → A → (Nat → A) → (Nat → A) → Nat → Nat → Nat → Nat → A
  term norm w v f g t k i j =
    mul (mul norm (phase v t k)) (mul (mul (phase w i k) (f i)) (mul (phase w j k) (g j)))

  expandAt : ∀ m l norm w v f g t k →
    mul (mul norm (phase v t k)) (mul (forward m w f k) (forward l w g k)) ≡
    sum m (λ i → sum l (λ j → term norm w v f g t k i j))
  expandAt m l norm w v f g t k =
    trans (cong (mul (mul norm (phase v t k)))
      (sumProduct m l (λ i → mul (phase w i k) (f i)) (λ j → mul (phase w j k) (g j))))
      (trans (sumScale m (mul norm (phase v t k)) _)
        (sumCong m _ _ (λ i → sumScale l (mul norm (phase v t k)) _)))

  factorAt : ∀ norm w v f g t k i j →
    term norm w v f g t k i j ≡
    mul (mul (mul norm (phase v t k)) (mul (phase w i k) (phase w j k))) (mul (f i) (g j))
  factorAt norm w v f g t k i j =
    trans (cong (mul (mul norm (phase v t k)))
      (shuffle mul ma mc (phase w i k) (f i) (phase w j k) (g j)))
      (sym (ma (mul norm (phase v t k)) (mul (phase w i k) (phase w j k)) (mul (f i) (g j))))

  -- Complete product expansion, including the finite-sum permutation.
  -- This is not an assumption that the transforms are already inverse.
  spectralExpansion : ∀ n m l norm w v f g t →
    inverseProduct n m l norm w v f g t ≡
    sum m (λ i → sum l (λ j → mul (kernel n norm w v t i j) (mul (f i) (g j))))
  spectralExpansion n m l norm w v f g t =
    trans (sumCong n _ _ (expandAt m l norm w v f g t))
      (trans (sumSwap n m (λ k i → sum l (term norm w v f g t k i)))
        (sumCong m _ _ (λ i →
          trans (sumSwap n l (λ k j → term norm w v f g t k i j))
            (sumCong l _ _ (λ j →
              trans (sumCong n _ _ (λ k → factorAt norm w v f g t k i j))
                (sym (sumScaleRight n (mul (f i) (g j)) _)))))))

  -- Once the concrete pair-root diagonal/off-diagonal witness is paid,
  -- this is the exact coefficient (linear if padding prevents aliasing).
  convolutionFromKernel : ∀ n m l norm w v f g t (indicator : Nat → Nat → A) →
    (∀ i j → i < m → j < l → kernel n norm w v t i j ≡ indicator i j) →
    inverseProduct n m l norm w v f g t ≡
    sum m (λ i → sum l (λ j → mul (indicator i j) (mul (f i) (g j))))
  convolutionFromKernel n m l norm w v f g t indicator exact =
    trans (spectralExpansion n m l norm w v f g t)
      (sumCongBounded m _ _ (λ i ib → sumCongBounded l _ _ (λ j jb →
        cong (λ k → mul k (mul (f i) (g j))) (exact i j ib jb))))


  -- A dyadic primitive root needs only its full/half-power witness.
  -- The following proof excludes every intermediate exponent, rather
  -- than assuming the full character resolution.
  D : Nat → Nat
  D zero = 1
  D (suc b) = 2 * D b

  data Order : Nat → A → Set where
    singleton : ∀ {w} → pow w 1 ≡ e → Order zero w
    double : ∀ {b w} → pow w (D (suc b)) ≡ e →
      (pow w (D b) ≡ e → ⊥) → Order (suc b) w

  orderFull : ∀ {b w} → Order b w → pow w (D b) ≡ e
  orderFull (singleton h) = h
  orderFull (double h _) = h

  rightOne : ∀ a → mul a e ≡ a
  rightOne a = trans (mc a e) (me a)

  powTwo : ∀ w → pow w 2 ≡ mul w w
  powTwo w = cong (mul w) (rightOne w)

  powSquare : ∀ w k → pow (mul w w) k ≡ pow w (2 * k)
  powSquare w k = trans (cong (λ a → pow a k) (sym (powTwo w))) (powIter w 2 k)

  powerExchange : ∀ w i j → pow (pow w i) j ≡ pow (pow w j) i
  powerExchange w i j =
    trans (powIter w i j) (trans (cong (pow w) (*-comm i j)) (sym (powIter w j i)))

  orderSquare : ∀ b w → Order (suc b) w → Order b (mul w w)
  orderSquare zero w (double full half) = singleton (trans (powSquare w 1) full)
  orderSquare (suc b) w (double full half) =
    double (trans (powSquare w (D (suc b))) full)
      (λ eq → half (trans (sym (powSquare w (D b))) eq))

  twice : ∀ h → h + h ≡ 2 * h
  twice h = solve 1 (λ h → h :+ h := con 2 :* h) refl h

  halfSquared : ∀ b w → Order (suc b) w →
    mul (pow w (D b)) (pow w (D b)) ≡ e
  halfSquared b w order =
    trans (sym (powAdd w (D b) (D b)))
      (trans (cong (pow w) (twice (D b))) (orderFull order))

  oddPower : ∀ a j → mul a a ≡ e → pow a (suc (2 * j)) ≡ a
  oddPower a j square =
    trans (cong (mul a) (trans (sym (powSquare a j))
      (trans (cong (λ v → pow v j) square) (powOne j))))
      (rightOne a)

  data Parity (k : Nat) : Set where
    even : (j : Nat) → k ≡ 2 * j → Parity k
    odd : (j : Nat) → k ≡ suc (2 * j) → Parity k

  twoSucc : ∀ j → 2 * suc j ≡ suc (suc (2 * j))
  twoSucc j = solve 1 (λ j → con 2 :* (con 1 :+ j) := con 2 :+ con 2 :* j) refl j

  parity : ∀ k → Parity k
  parity zero = even zero refl
  parity (suc k) with parity k
  ... | even j eq = odd j (cong suc eq)
  ... | odd j eq = even (suc j) (trans (cong suc eq) (sym (twoSucc j)))

  separate : ∀ b w → Order b w → (k : Nat) →
    (k ≡ zero → ⊥) → k < D b → pow w k ≡ e → ⊥
  separate zero w order zero nonzero bound eq = nonzero refl
  separate zero w order (suc k) nonzero (s≤s ()) eq
  separate (suc b) w order@(double full half) k nonzero bound eq with parity k
  ... | even j kj =
    separate b (mul w w) (orderSquare b w order) j
      (λ jz → nonzero (trans kj (cong (2 *_) jz)))
      (*-cancelˡ-< 2 j (D b) (subst (_< D (suc b)) kj bound))
      (trans (powSquare w j) (trans (cong (pow w) (sym kj)) eq))
  ... | odd j kj =
    half (trans (sym (oddPower (pow w (D b)) j (halfSquared b w order)))
      (trans (cong (pow (pow w (D b))) (sym kj))
        (trans (powerExchange w (D b) k)
          (trans (cong (λ v → pow v (D b)) eq) (powOne (D b))))))

  inversePowers : ∀ w v n → mul w v ≡ e → mul (pow w n) (pow v n) ≡ e
  inversePowers w v n inverse =
    trans (sym (powMul w v n)) (trans (cong (λ a → pow a n) inverse) (powOne n))

  inverseFull : ∀ w v n → mul w v ≡ e → pow w n ≡ e → pow v n ≡ e
  inverseFull w v n inverse full =
    trans (sym (me (pow v n)))
      (trans (cong (λ a → mul a (pow v n)) (sym full)) (inversePowers w v n inverse))

  inverseOrder : ∀ b w v → mul w v ≡ e → Order b w → Order b v
  inverseOrder zero w v inv (singleton full) = singleton (inverseFull w v 1 inv full)
  inverseOrder (suc b) w v inv (double full half) =
    double (inverseFull w v (D (suc b)) inv full)
      (λ ve → half (inverseFull v w (D b) (trans (mc v w) inv) ve))

  pairDiagonal : ∀ w v t i j → mul w v ≡ e → i + j ≡ t → pairRoot w v t i j ≡ e
  pairDiagonal w v t i j inv eq =
    trans (cong (mul (pow v t)) (sym (powAdd w i j)))
      (trans (cong (λ x → mul (pow v t) (pow w x)) eq)
        (trans (mc (pow v t) (pow w t)) (inversePowers w v t inv)))

  pairAbove : ∀ w v t i j gap → mul w v ≡ e → i + j ≡ t + gap →
    pairRoot w v t i j ≡ pow w gap
  pairAbove w v t i j gap inv eq =
    trans (cong (mul (pow v t)) (sym (powAdd w i j)))
      (trans (cong (λ x → mul (pow v t) (pow w x)) eq)
        (trans (cong (mul (pow v t)) (powAdd w t gap))
          (trans (sym (ma (pow v t) (pow w t) (pow w gap)))
            (trans (cong (λ a → mul a (pow w gap))
              (trans (mc (pow v t) (pow w t)) (inversePowers w v t inv)))
              (me (pow w gap))))))

  pairBelow : ∀ w v t i j gap → mul w v ≡ e → t ≡ (i + j) + gap →
    pairRoot w v t i j ≡ pow v gap
  pairBelow w v t i j gap inv eq =
    trans (cong (mul (pow v t)) (sym (powAdd w i j)))
      (trans (cong (λ x → mul (pow v x) (pow w (i + j))) eq)
        (trans (cong (λ a → mul a (pow w (i + j))) (powAdd v (i + j) gap))
          (trans (cong (λ a → mul a (pow w (i + j))) (mc (pow v (i + j)) (pow v gap)))
            (trans (ma (pow v gap) (pow v (i + j)) (pow w (i + j)))
              (trans (cong (mul (pow v gap))
                (trans (mc (pow v (i + j)) (pow w (i + j))) (inversePowers w v (i + j) inv)))
                (rightOne (pow v gap)))))))

  data Gap (a b : Nat) : Set where
    equal : a ≡ b → Gap a b
    below : (k : Nat) → b ≡ a + suc k → Gap a b
    above : (k : Nat) → a ≡ b + suc k → Gap a b

  compareGap : ∀ a b → Gap a b
  compareGap zero zero = equal refl
  compareGap zero (suc b) = below b refl
  compareGap (suc a) zero = above a refl
  compareGap (suc a) (suc b) with compareGap a b
  ... | equal eq = equal (cong suc eq)
  ... | below k eq = below k (cong suc eq)
  ... | above k eq = above k (cong suc eq)

  gapIndicator : ∀ {a b} → Gap a b → A
  gapIndicator (equal _) = e
  gapIndicator (below _ _) = z
  gapIndicator (above _ _) = z

  indicator : Nat → Nat → A
  indicator a b = gapIndicator (compareGap a b)

  gapLess : ∀ a b k n → b ≡ a + suc k → b < n → suc k < n
  gapLess a b k n eq bound =
    ≤-<-trans (subst (suc k ≤_) (sym eq) (m≤n+m (suc k) a)) bound

  powerRoot : ∀ n w k → pow w n ≡ e → pow (pow w k) n ≡ e
  powerRoot n w k root =
    trans (powerExchange w k n) (trans (cong (λ a → pow a k) root) (powOne k))

  nonzeroSuc : ∀ k → suc k ≡ zero → ⊥
  nonzeroSuc k ()

  dyadicKernel : ∀ b norm w v t i j →
    Order b w → mul w v ≡ e →
    mul norm (sum (D b) (λ _ → e)) ≡ e →
    t < D b → i + j < D b →
    kernel (D b) norm w v t i j ≡ indicator (i + j) t
  dyadicKernel b norm w v t i j order inv normal tb sb with compareGap (i + j) t
  ... | equal eq = kernelOne (D b) norm w v t i j (pairDiagonal w v t i j inv eq) normal
  ... | below k eq =
    kernelZero (D b) norm w v t i j
      (trans (cong (λ a → pow a (D b)) (pairBelow w v t i j (suc k) inv eq))
        (powerRoot (D b) v (suc k) (orderFull (inverseOrder b w v inv))))
      (λ equalRoot → separate b v (inverseOrder b w v inv) (suc k) (nonzeroSuc k)
        (gapLess (i + j) t k (D b) eq tb)
        (trans (sym (pairBelow w v t i j (suc k) inv eq)) equalRoot))
  ... | above k eq =
    kernelZero (D b) norm w v t i j
      (trans (cong (λ a → pow a (D b)) (pairAbove w v t i j (suc k) inv eq))
        (powerRoot (D b) w (suc k) (orderFull order)))
      (λ equalRoot → separate b w order (suc k) (nonzeroSuc k)
        (gapLess t (i + j) k (D b) eq sb)
        (trans (sym (pairAbove w v t i j (suc k) inv eq)) equalRoot))

  -- Padding bound supplied by the exact operand shape; no wrap or
  -- arbitrary unbounded index is allowed in the coefficient theorem.
  linearConvolution : ∀ b m l norm w v f g t →
    Order b w → mul w v ≡ e →
    mul norm (sum (D b) (λ _ → e)) ≡ e →
    t < D b → (∀ i j → i < m → j < l → i + j < D b) →
    inverseProduct (D b) m l norm w v f g t ≡
    sum m (λ i → sum l (λ j → mul (indicator (i + j) t) (mul (f i) (g j))))
  linearConvolution b m l norm w v f g t order inv normal tb padded =
    convolutionFromKernel (D b) m l norm w v f g t (λ i j → indicator (i + j) t)
      (λ i j ib jb → dyadicKernel b norm w v t i j order inv normal tb (padded i j ib jb))

  -- Shape admission m+l-1≤N gives actual no-alias, not a circular
  -- convolution assumption. This uses both literal operand lengths.
  paddedSupport : ∀ m l n i j →
    m + l ≤ suc n → i < m → j < l → i + j < n
  paddedSupport m l n i j shape ib jb with
    subst (_≤ suc n) (cong suc (+-suc i j))
      (≤-trans (+-mono-≤ ib jb) shape)
  ... | s≤s bound = bound

  shapeConvolution : ∀ b m l norm w v f g t →
    Order b w → mul w v ≡ e →
    mul norm (sum (D b) (λ _ → e)) ≡ e →
    t < D b → m + l ≤ suc (D b) →
    inverseProduct (D b) m l norm w v f g t ≡
    sum m (λ i → sum l (λ j → mul (indicator (i + j) t) (mul (f i) (g j))))
  shapeConvolution b m l norm w v f g t order inv normal tb shape =
    linearConvolution b m l norm w v f g t order inv normal tb
      (λ i j ib jb → paddedSupport m l (D b) i j shape ib jb)

  -- Radix-2 even/odd polynomial split. This is the mathematical owner
  -- behind each DIT layer after bit reversal, independent of memory.
  eval : A → List A → A
  eval w [] = z
  eval w (a ∷ as) = add a (mul w (eval w as))

  evens odds : List (A × A) → List A
  evens [] = []
  evens ((a , b) ∷ xs) = a ∷ evens xs
  odds [] = []
  odds ((a , b) ∷ xs) = b ∷ odds xs

  interleave : List (A × A) → List A
  interleave [] = []
  interleave ((a , b) ∷ xs) = a ∷ b ∷ interleave xs

  pairStep : ∀ w a b x y →
    add a (mul w (add b (mul w (add x (mul w y))))) ≡
    add (add a (mul (mul w w) x)) (mul w (add b (mul (mul w w) y)))
  pairStep w a b x y =
    trans (cong (add a) (dist w b (mul w (add x (mul w y)))))
      (trans (cong (λ v → add a (add (mul w b) v)) (sym (ma w w (add x (mul w y)))))
        (trans (cong (λ v → add a (add (mul w b) v)) (dist (mul w w) x (mul w y)))
          (trans (cong (λ v → add a (add (mul w b) (add (mul (mul w w) x) v)))
            (trans (sym (ma (mul w w) w y))
              (trans (cong (λ v → mul v y) (mc (mul w w) w)) (ma w (mul w w) y))))
            (trans (sym (aa a (mul w b) (add (mul (mul w w) x) (mul w (mul (mul w w) y)))))
              (trans (shuffle add aa ac a (mul w b) (mul (mul w w) x) (mul w (mul (mul w w) y)))
                (cong (add (add a (mul (mul w w) x)))
                  (sym (dist w b (mul (mul w w) y)))))))))

  evenOdd : ∀ w xs →
    eval w (interleave xs) ≡ add (eval (mul w w) (evens xs)) (mul w (eval (mul w w) (odds xs)))
  evenOdd w [] = sym (trans (cong (add z) (trans (mc w z) (mz w))) (az z))
  evenOdd w ((a , b) ∷ xs) =
    trans (cong (λ v → add a (mul w (add b (mul w v)))) (evenOdd w xs))
      (pairStep w a b (eval (mul w w) (evens xs)) (eval (mul w w) (odds xs)))

  sameSquare : ∀ w u xs → mul u u ≡ mul w w →
    eval u (interleave xs) ≡
    add (eval (mul w w) (evens xs)) (mul u (eval (mul w w) (odds xs)))
  sameSquare w u xs sq =
    trans (evenOdd u xs)
      (cong₂ add (cong (λ v → eval v (evens xs)) sq)
        (cong (λ v → mul u (eval v (odds xs))) sq))


  -- Literal DIT stage: pair the even/odd source addresses. The bounded
  -- frequency type stores the low frequency bits first, with the final
  -- butterfly side as a high bit. This is the contiguous block chart
  -- after initial input bit reversal, not an assumed Fourier operator.
  data Frequency : Nat → Set where
    origin : Frequency zero
    lower : ∀ {b} → Frequency b → Frequency (suc b)
    upper : ∀ {b} → Frequency b → Frequency (suc b)

  frequency : ∀ {b} → Frequency b → Nat
  frequency origin = zero
  frequency (lower k) = frequency k
  frequency (upper {b} k) = frequency k + D b

  sizePositive : ∀ b → 1 ≤ D b
  sizePositive zero = ≤-refl
  sizePositive (suc b) = *-mono-≤ (s≤s z≤n) (sizePositive b)

  frequencyBound : ∀ {b} (k : Frequency b) → frequency k < D b
  frequencyBound origin = ≤-refl
  frequencyBound (lower {b} k) =
    <-≤-trans (frequencyBound k)
      (subst (D b ≤_) (twice (D b)) (m≤m+n (D b) (D b)))
  frequencyBound (upper {b} k) =
    subst (frequency k + D b <_) (twice (D b))
      (+-mono-<-≤ (frequencyBound k) ≤-refl)

  -- Split a finite snoc sum into pairs at the actual even/odd addresses.
  sumPair : ∀ n (f : Nat → A) →
    sum (2 * n) f ≡
    add (sum n (λ i → f (2 * i))) (sum n (λ i → f (suc (2 * i))))
  sumPair zero f = sym (az z)
  sumPair (suc n) f rewrite twoSucc n =
    trans (cong (λ v → add (add v (f (2 * n))) (f (suc (2 * n))))
      (sumPair n f))
      (trans (aa (add (sum n (λ i → f (2 * i))) (sum n (λ i → f (suc (2 * i)))))
        (f (2 * n)) (f (suc (2 * n))))
        (shuffle add aa ac (sum n (λ i → f (2 * i))) (sum n (λ i → f (suc (2 * i))))
          (f (2 * n)) (f (suc (2 * n)))))

  evalSum : Nat → A → (Nat → A) → A
  evalSum n u f = sum n (λ i → mul (pow u i) (f i))

  evalForward : ∀ n w f k → evalSum n (pow w k) f ≡ forward n w f k
  evalForward n w f k =
    sumCong n _ _ (λ i → cong (λ x → mul x (f i)) (powerExchange w k i))

  evalPair : ∀ n u f →
    evalSum (2 * n) u f ≡
    add (evalSum n (mul u u) (λ i → f (2 * i)))
        (mul u (evalSum n (mul u u) (λ i → f (suc (2 * i)))))
  evalPair n u f =
    trans (sumPair n (λ i → mul (pow u i) (f i)))
      (cong₂ add
        (sumCong n _ _ (λ i → cong (λ x → mul x (f (2 * i))) (sym (powSquare u i))))
        (trans (sumCong n _ _ (λ i →
          trans (cong (λ x → mul (mul u x) (f (suc (2 * i)))) (sym (powSquare u i)))
            (ma u (pow (mul u u) i) (f (suc (2 * i))))))
          (sym (sumScale n u _))))

  squaredPhase : ∀ w k →
    mul (pow w k) (pow w k) ≡ pow (mul w w) k
  squaredPhase w k =
    trans (sym (powTwo (pow w k)))
      (trans (powerExchange w k 2) (cong (λ a → pow a k) (powTwo w)))

  upperSquare : ∀ b w k → Order (suc b) w →
    mul (pow w (k + D b)) (pow w (k + D b)) ≡ pow (mul w w) k
  upperSquare b w k order =
    trans (cong₂ mul (powAdd w k (D b)) (powAdd w k (D b)))
      (trans (shuffle mul ma mc (pow w k) (pow w (D b)) (pow w k) (pow w (D b)))
        (trans (cong (mul (mul (pow w k) (pow w k))) (halfSquared b w order))
          (trans (rightOne (mul (pow w k) (pow w k))) (squaredPhase w k))))

  -- Pointwise structural semantics of the bit-reversed DIT schedule.
  -- Each stage uses the same two preceding transforms at k, then applies
  -- the stage root twiddle. Upper side uses the half-root multiplier.
  dit : ∀ {b} → A → (Nat → A) → Frequency b → A
  dit w f origin = f zero
  dit w f (lower k) =
    add (dit (mul w w) (λ i → f (2 * i)) k)
        (mul (pow w (frequency k)) (dit (mul w w) (λ i → f (suc (2 * i))) k))
  dit w f (upper {b} k) =
    add (dit (mul w w) (λ i → f (2 * i)) k)
        (mul (mul (pow w (frequency k)) (pow w (D b)))
          (dit (mul w w) (λ i → f (suc (2 * i))) k))

  ditEval : ∀ {b} w f (k : Frequency b) → Order b w →
    dit w f k ≡ evalSum (D b) (pow w (frequency k)) f
  ditEval w f origin order = sym (trans
    (cong (add z) (me (f zero))) (az (f zero)))
  ditEval w f (lower {b} k) order =
    trans (cong₂ add
      (ditEval (mul w w) (λ i → f (2 * i)) k (orderSquare b w order))
      (cong (mul (pow w (frequency k)))
        (ditEval (mul w w) (λ i → f (suc (2 * i))) k (orderSquare b w order))))
      (trans (cong₂ add
        (cong (λ u → evalSum (D b) u (λ i → f (2 * i))) (sym (squaredPhase w (frequency k))))
        (cong (λ u → mul (pow w (frequency k)) (evalSum (D b) u (λ i → f (suc (2 * i)))))
          (sym (squaredPhase w (frequency k)))))
        (sym (evalPair (D b) (pow w (frequency k)) f)))
  ditEval w f (upper {b} k) order =
    trans (cong₂ add
      (ditEval (mul w w) (λ i → f (2 * i)) k (orderSquare b w order))
      (cong (mul (mul (pow w (frequency k)) (pow w (D b))))
        (ditEval (mul w w) (λ i → f (suc (2 * i))) k (orderSquare b w order))))
      (trans (cong₂ add
        (cong (λ u → evalSum (D b) u (λ i → f (2 * i))) (sym (upperSquare b w (frequency k) order)))
        (cong₂ mul (sym (powAdd w (frequency k) (D b)))
          (cong (λ u → evalSum (D b) u (λ i → f (suc (2 * i))))
            (sym (upperSquare b w (frequency k) order)))))
        (sym (evalPair (D b) (pow w (frequency k + D b)) f)))

  ditForward : ∀ {b} w f (k : Frequency b) → Order b w →
    dit w f k ≡ forward (D b) w f (frequency k)
  ditForward {b} w f k order =
    trans (ditEval w f k order) (evalForward (D b) w f (frequency k))

  -- The second physical butterfly is subtraction if the half-root
  -- is -1. This equality is the ordinary coefficient-field negation
  -- witness; it is not a new spectral hypothesis.
  upperAsSubtract : ∀ b w k x y (neg : A → A) →
    (∀ a → mul (pow w (D b)) a ≡ neg a) →
    add x (mul (mul (pow w k) (pow w (D b))) y) ≡
    add x (neg (mul (pow w k) y))
  upperAsSubtract b w k x y neg half =
    cong (add x) (trans
      (cong (λ a → mul a y) (mc (pow w k) (pow w (D b))))
      (trans (ma (pow w (D b)) (pow w k) y) (half (mul (pow w k) y))))

-- Still pay concrete p0/p1 field laws, primitive roots/inverse lengths,
-- actual finite operand shape witness, and the actual address/stage
-- refinement. Neither this file nor Shor's complex DFT receipt is an
-- instruction-level proof of SPIR-V.

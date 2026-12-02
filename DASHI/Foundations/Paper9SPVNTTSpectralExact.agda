module DASHI.Foundations.Paper9SPVNTTSpectralExact where

-- Classical finite Fourier/NTT algebra, with the actual asymmetric
-- normalization (forward unscaled; inverse multiplied by invN).
-- Reuse the scalar reduction insight of ShorCyclicCharacterResolutionExact,
-- NOT its assumed complex-field inversion authority. Equality laws below
-- are ordinary commutative field laws. No Fourier identity is a premise.
open import DASHI.Core.Prelude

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
                (sym (sumScaleRight n (mul (f i) (g j)) _))))))))

  -- Once the concrete pair-root diagonal/off-diagonal witness is paid,
  -- this is the exact coefficient (linear if padding prevents aliasing).
  convolutionFromKernel : ∀ n m l norm w v f g t (indicator : Nat → Nat → A) →
    (∀ i j → kernel n norm w v t i j ≡ indicator i j) →
    inverseProduct n m l norm w v f g t ≡
    sum m (λ i → sum l (λ j → mul (indicator i j) (mul (f i) (g j))))
  convolutionFromKernel n m l norm w v f g t indicator exact =
    trans (spectralExpansion n m l norm w v f g t)
      (sumCong m _ _ (λ i → sumCong l _ _ (λ j →
        cong (λ k → mul k (mul (f i) (g j))) (exact i j))))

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

-- Still pay concrete p0/p1 field laws, primitive roots/inverse lengths,
-- dyadic root separation, no cyclic alias, and the actual address/stage
-- refinement. Neither this file nor Shor's complex DFT receipt is an
-- instruction-level proof of SPIR-V.

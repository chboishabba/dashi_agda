{-# OPTIONS --safe #-}
module DASHI.ArithmeticGeometry.MarkedRootTensorAcquisitionExact where

-- External donor: Jose Brox, Absolute-shtukas-reverse-engineering,
-- CP093-N1/N3, Sharp native derived tensor descent (2026-12-14).
-- https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/main/research/intrinsic-comparison/derived-tensor-descent-and-integral-paths.md
-- Source blob e6cee35c1fe19c17a59f9d168f6eb12549f3b483.
-- DASHI extension: scalar coordinate of marked lattice acquisition.
-- This proves the cancellation step, not Smith reduction, absolute shtukas,
-- derived comparison, or a global arithmetic degree inequality.
open import Data.Nat using (ℕ; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; trans; sym)

module Scalar
  (S : Set)
  (mul : S → S → S)
  (pow : ℕ → S)
  (assoc : (a b c : S) → mul (mul a b) c ≡ mul a (mul b c))
  (pow-add : (k d : ℕ) → pow (k + d) ≡ mul (pow k) (pow d))
  (cancel : (k : ℕ) (a b : S) → mul (pow k) a ≡ mul (pow k) b → a ≡ b)
  where

  high-composite : (k d : ℕ) (x : S) →
    mul (pow (k + d)) x ≡ mul (pow k) (mul (pow d) x)
  high-composite k d x =
    trans (cong (λ a → mul a x) (pow-add k d))
          (assoc (pow k) (pow d) x)

  high-forward : (k d : ℕ) (x y : S) →
    mul (pow k) y ≡ mul (pow (k + d)) x →
    y ≡ mul (pow d) x
  high-forward k d x y h =
    cancel k y (mul (pow d) x) (trans h (high-composite k d x))

  high-backward : (k d : ℕ) (x y : S) →
    y ≡ mul (pow d) x →
    mul (pow k) y ≡ mul (pow (k + d)) x
  high-backward k d x y h =
    trans (cong (mul (pow k)) h) (sym (high-composite k d x))

  low-witness : (q d : ℕ) (y : S) →
    mul (pow (q + d)) y ≡ mul (pow q) (mul (pow d) y)
  low-witness q d y = high-composite q d y

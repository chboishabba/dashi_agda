module DASHI.Cognition.PNF.X369AdjacentDraftCommitExact where

-- Zhang et al., DSpine, arXiv:2609.36173v2; speculative decoding
-- Leviathan/Kalman/Matias and Chen et al. (2023); original Leech-LILA
-- Anatolii Kornienko. DASHI bounded deterministic commit law.
-- Reuse original candidatePrefixTransport for immutable prefix reuse.
-- Batched causal argmax consistency remains a source premise.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Properties using (_≟_)
open import Relation.Nullary using (yes; no)
import DASHI.Cognition.PNF.X369ForwardOnlyBlockRefinementExact as B

data Prefix {A : Set} : List A → List A → Set where
  empty : ∀ {xs} → Prefix [] xs
  keep : ∀ {x xs ys} → Prefix xs ys → Prefix (x ∷ xs) (x ∷ ys)

module Commit (H : Set) (next : H → Nat) (advance : H → Nat → H) (eos : Nat) where
  serial : Nat → H → List Nat
  serial zero h = []
  serial (suc n) h with next h ≟ eos
  ... | yes _ = []
  ... | no _ = next h ∷ serial n (advance h (next h))

  -- A matching draft advances the verified state. At the first
  -- mismatch emit the target correction and discard the entire suffix.
  commit : Nat → H → List Nat → List Nat
  commit zero h ds = []
  commit (suc n) h ds with next h ≟ eos
  ... | yes _ = []
  ... | no _ with ds
  ...   | [] = next h ∷ []
  ...   | d ∷ rest with next h ≟ d
  ...     | no _ = next h ∷ []
  ...     | yes _ = next h ∷ commit n (advance h (next h)) rest

  sound : ∀ n h ds → Prefix (commit n h ds) (serial n h)
  sound zero h ds = empty
  sound (suc n) h ds with next h ≟ eos
  ... | yes _ = empty
  ... | no _ with ds
  ...   | [] = keep empty
  ...   | d ∷ rest with next h ≟ d
  ...     | no _ = keep empty
  ...     | yes _ = keep (sound n (advance h (next h)) rest)

-- This theorem only uses the exact deterministic target state.
-- A native batched verifier must realize that target read for every
-- admitted prefix. It does not establish sampled distribution parity,
-- floating-point equivalence, or DSpine's empirical speed.

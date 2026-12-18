module DASHI.Reasoning.TrialecticGlobalReflectionRechartExact where

-- Source owners: Trialectic369DyadicLocalComplementFactorizationExact,
-- TrialecticKernel5ReflectionCodecExact. Matrix transpose reverses relations;
-- it is NOT logical negation. Finite field chart, not a physical action.
open import Agda.Builtin.Equality using (_≡_; refl)
open import DASHI.Algebra.Trit using (Trit; neg; zer; pos)
import DASHI.Codec.TriadicPAdicCodec as K
import DASHI.Reasoning.Trialectic369DyadicLocalComplementFactorizationExact as L
import DASHI.Reasoning.TrialecticKernel5ReflectionCodecExact as R
import DASHI.Moonshine.Monster3BFiniteHeisenbergGeneratorsExact as A
open K using ([]ᵥ; _∷ᵥ_)

-- Local AB has 3 symmetric and 1 antisymmetric coordinate.
-- The relative C complement has 3 symmetric and 2 antisymmetric coordinates.
record GlobalChart : Set where
  constructor global
  field
    symmetric : K.Kernel 6
    directed : K.Kernel 3

encode : L.Kernel4xKernel5 → GlobalChart
encode (L.kernel4xkernel5 (aa ∷ᵥ ab ∷ᵥ ba ∷ᵥ bb ∷ᵥ []ᵥ)
                          (ac ∷ᵥ bc ∷ᵥ ca ∷ᵥ cb ∷ᵥ cc ∷ᵥ []ᵥ)) =
  global (aa ∷ᵥ bb ∷ᵥ cc ∷ᵥ R.symPair ab ba ∷ᵥ R.symPair ac ca ∷ᵥ R.symPair bc cb ∷ᵥ []ᵥ)
         (R.antiPair ab ba ∷ᵥ R.antiPair ac ca ∷ᵥ R.antiPair bc cb ∷ᵥ []ᵥ)

decode : GlobalChart → L.Kernel4xKernel5
decode (global (aa ∷ᵥ bb ∷ᵥ cc ∷ᵥ u ∷ᵥ v ∷ᵥ w ∷ᵥ []ᵥ)
               (r ∷ᵥ s ∷ᵥ t ∷ᵥ []ᵥ)) =
  L.kernel4xkernel5
    (aa ∷ᵥ R.restoreLeft u r ∷ᵥ R.restoreRight u r ∷ᵥ bb ∷ᵥ []ᵥ)
    (R.restoreLeft v s ∷ᵥ R.restoreLeft w t ∷ᵥ R.restoreRight v s ∷ᵥ R.restoreRight w t ∷ᵥ cc ∷ᵥ []ᵥ)

decodeEncode : (x : L.Kernel4xKernel5) → decode (encode x) ≡ x
decodeEncode (L.kernel4xkernel5 (aa ∷ᵥ ab ∷ᵥ ba ∷ᵥ bb ∷ᵥ []ᵥ)
                               (ac ∷ᵥ bc ∷ᵥ ca ∷ᵥ cb ∷ᵥ cc ∷ᵥ []ᵥ))
  rewrite R.leftRound ab ba | R.rightRound ab ba
        | R.leftRound ac ca | R.rightRound ac ca
        | R.leftRound bc cb | R.rightRound bc cb = refl

encodeDecode : (x : GlobalChart) → encode (decode x) ≡ x
encodeDecode (global (aa ∷ᵥ bb ∷ᵥ cc ∷ᵥ u ∷ᵥ v ∷ᵥ w ∷ᵥ []ᵥ)
                     (r ∷ᵥ s ∷ᵥ t ∷ᵥ []ᵥ))
  rewrite R.symRound u r | R.antiRound u r
        | R.symRound v s | R.antiRound v s
        | R.symRound w t | R.antiRound w t = refl

transpose : L.Kernel4xKernel5 → L.Kernel4xKernel5
transpose (L.kernel4xkernel5 (aa ∷ᵥ ab ∷ᵥ ba ∷ᵥ bb ∷ᵥ []ᵥ) k) =
  L.kernel4xkernel5 (aa ∷ᵥ ba ∷ᵥ ab ∷ᵥ bb ∷ᵥ []ᵥ) (R.reverseRelations k)

flipDirected : GlobalChart → GlobalChart
flipDirected (global p (r ∷ᵥ s ∷ᵥ t ∷ᵥ []ᵥ)) =
  global p (A.negate3 r ∷ᵥ A.negate3 s ∷ᵥ A.negate3 t ∷ᵥ []ᵥ)

transposeCommutes : (x : L.Kernel4xKernel5) →
  encode (transpose x) ≡ flipDirected (encode x)
transposeCommutes (L.kernel4xkernel5 (aa ∷ᵥ ab ∷ᵥ ba ∷ᵥ bb ∷ᵥ []ᵥ)
                                    (ac ∷ᵥ bc ∷ᵥ ca ∷ᵥ cb ∷ᵥ cc ∷ᵥ []ᵥ))
  rewrite R.symSwap ab ba | R.antiSwap ab ba
        | R.symSwap ac ca | R.antiSwap ac ca
        | R.symSwap bc cb | R.antiSwap bc cb = refl

-- Relabel A,B,C by B,C,A. Local AB becomes the previous BC chart.
cycle : L.Kernel4xKernel5 → L.Kernel4xKernel5
cycle (L.kernel4xkernel5 (aa ∷ᵥ ab ∷ᵥ ba ∷ᵥ bb ∷ᵥ []ᵥ)
                        (ac ∷ᵥ bc ∷ᵥ ca ∷ᵥ cb ∷ᵥ cc ∷ᵥ []ᵥ)) =
  L.kernel4xkernel5 (bb ∷ᵥ bc ∷ᵥ cb ∷ᵥ cc ∷ᵥ []ᵥ)
                    (ba ∷ᵥ ca ∷ᵥ ab ∷ᵥ ac ∷ᵥ aa ∷ᵥ []ᵥ)

cycleCube : (x : L.Kernel4xKernel5) → cycle (cycle (cycle x)) ≡ x
cycleCube (L.kernel4xkernel5 (aa ∷ᵥ ab ∷ᵥ ba ∷ᵥ bb ∷ᵥ []ᵥ)
                            (ac ∷ᵥ bc ∷ᵥ ca ∷ᵥ cb ∷ᵥ cc ∷ᵥ []ᵥ)) = refl

cycleChart : GlobalChart → GlobalChart
cycleChart (global (aa ∷ᵥ bb ∷ᵥ cc ∷ᵥ u ∷ᵥ v ∷ᵥ w ∷ᵥ []ᵥ)
                   (r ∷ᵥ s ∷ᵥ t ∷ᵥ []ᵥ)) =
  global (bb ∷ᵥ cc ∷ᵥ aa ∷ᵥ w ∷ᵥ u ∷ᵥ v ∷ᵥ []ᵥ)
         (t ∷ᵥ A.negate3 r ∷ᵥ A.negate3 s ∷ᵥ []ᵥ)

cycleCommutes : (x : L.Kernel4xKernel5) →
  encode (cycle x) ≡ cycleChart (encode x)
cycleCommutes (L.kernel4xkernel5 (aa ∷ᵥ ab ∷ᵥ ba ∷ᵥ bb ∷ᵥ []ᵥ)
                                (ac ∷ᵥ bc ∷ᵥ ca ∷ᵥ cb ∷ᵥ cc ∷ᵥ []ᵥ))
  rewrite R.symSwap ab ba | R.antiSwap ab ba
        | R.symSwap ac ca | R.antiSwap ac ca = refl

cycleTranspose : (x : L.Kernel4xKernel5) →
  cycle (transpose x) ≡ transpose (cycle x)
cycleTranspose (L.kernel4xkernel5 (aa ∷ᵥ ab ∷ᵥ ba ∷ᵥ bb ∷ᵥ []ᵥ)
                                 (ac ∷ᵥ bc ∷ᵥ ca ∷ᵥ cb ∷ᵥ cc ∷ᵥ []ᵥ)) = refl

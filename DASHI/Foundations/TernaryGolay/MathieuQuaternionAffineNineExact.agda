module DASHI.Foundations.TernaryGolay.MathieuQuaternionAffineNineExact where

-- Literal words in the already transported Leech generators. Native
-- finite equations written, kernel pending. No new Mathieu group carrier.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import DASHI.Algebra.Trit using (Trit; zer; pos; neg)
import DASHI.Algebra.FiniteQuaternionDoubleCover as Q
import DASHI.Moonshine.Monster3BFiniteHeisenbergGeneratorsExact as G
import DASHI.Foundations.TernaryGolay.MathieuPresentationAction as M

open M using (Coordinate12; c0; c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11)

data Generator : Set where
  sStep tStep : Generator

act : Generator → Coordinate12 → Coordinate12
act sStep = M.sForward
act tStep = M.tForward

wordAct : List Generator → Coordinate12 → Coordinate12
wordAct [] x = x
wordAct (g ∷ gs) x = wordAct gs (act g x)

qWord : Q.Q8 → List Generator
qWord (Q.quaternion Q.positiveSign Q.basisOne) = []
qWord (Q.quaternion Q.negativeSign Q.basisOne) = tStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ []
qWord (Q.quaternion Q.positiveSign Q.basisI) = sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ []
qWord (Q.quaternion Q.negativeSign Q.basisI) = tStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ []
qWord (Q.quaternion Q.positiveSign Q.basisJ) = tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ []
qWord (Q.quaternion Q.negativeSign Q.basisJ) = sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ tStep ∷ []
qWord (Q.quaternion Q.positiveSign Q.basisK) = sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ []
qWord (Q.quaternion Q.negativeSign Q.basisK) = sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ []

qAction : Q.Q8 → Coordinate12 → Coordinate12
qAction q = wordAct (qWord q)

-- Each branch reduces the literal generator word, rather than
-- using a group-order assertion to identify the action.
qActionMultiply : ∀ p q x →
  qAction (Q.q8Multiply p q) x ≡ qAction p (qAction q x)
qActionMultiply (Q.quaternion Q.positiveSign Q.basisOne) (Q.quaternion Q.positiveSign Q.basisOne) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisOne) (Q.quaternion Q.negativeSign Q.basisOne) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisOne) (Q.quaternion Q.positiveSign Q.basisI) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisOne) (Q.quaternion Q.negativeSign Q.basisI) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisOne) (Q.quaternion Q.positiveSign Q.basisJ) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisOne) (Q.quaternion Q.negativeSign Q.basisJ) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisOne) (Q.quaternion Q.positiveSign Q.basisK) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisOne) (Q.quaternion Q.negativeSign Q.basisK) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisOne) (Q.quaternion Q.positiveSign Q.basisOne) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisOne) (Q.quaternion Q.negativeSign Q.basisOne) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisOne) (Q.quaternion Q.positiveSign Q.basisI) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisOne) (Q.quaternion Q.negativeSign Q.basisI) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisOne) (Q.quaternion Q.positiveSign Q.basisJ) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisOne) (Q.quaternion Q.negativeSign Q.basisJ) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisOne) (Q.quaternion Q.positiveSign Q.basisK) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisOne) (Q.quaternion Q.negativeSign Q.basisK) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisI) (Q.quaternion Q.positiveSign Q.basisOne) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisI) (Q.quaternion Q.negativeSign Q.basisOne) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisI) (Q.quaternion Q.positiveSign Q.basisI) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisI) (Q.quaternion Q.negativeSign Q.basisI) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisI) (Q.quaternion Q.positiveSign Q.basisJ) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisI) (Q.quaternion Q.negativeSign Q.basisJ) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisI) (Q.quaternion Q.positiveSign Q.basisK) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisI) (Q.quaternion Q.negativeSign Q.basisK) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisI) (Q.quaternion Q.positiveSign Q.basisOne) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisI) (Q.quaternion Q.negativeSign Q.basisOne) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisI) (Q.quaternion Q.positiveSign Q.basisI) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisI) (Q.quaternion Q.negativeSign Q.basisI) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisI) (Q.quaternion Q.positiveSign Q.basisJ) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisI) (Q.quaternion Q.negativeSign Q.basisJ) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisI) (Q.quaternion Q.positiveSign Q.basisK) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisI) (Q.quaternion Q.negativeSign Q.basisK) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisJ) (Q.quaternion Q.positiveSign Q.basisOne) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisJ) (Q.quaternion Q.negativeSign Q.basisOne) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisJ) (Q.quaternion Q.positiveSign Q.basisI) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisJ) (Q.quaternion Q.negativeSign Q.basisI) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisJ) (Q.quaternion Q.positiveSign Q.basisJ) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisJ) (Q.quaternion Q.negativeSign Q.basisJ) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisJ) (Q.quaternion Q.positiveSign Q.basisK) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisJ) (Q.quaternion Q.negativeSign Q.basisK) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisJ) (Q.quaternion Q.positiveSign Q.basisOne) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisJ) (Q.quaternion Q.negativeSign Q.basisOne) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisJ) (Q.quaternion Q.positiveSign Q.basisI) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisJ) (Q.quaternion Q.negativeSign Q.basisI) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisJ) (Q.quaternion Q.positiveSign Q.basisJ) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisJ) (Q.quaternion Q.negativeSign Q.basisJ) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisJ) (Q.quaternion Q.positiveSign Q.basisK) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisJ) (Q.quaternion Q.negativeSign Q.basisK) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisK) (Q.quaternion Q.positiveSign Q.basisOne) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisK) (Q.quaternion Q.negativeSign Q.basisOne) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisK) (Q.quaternion Q.positiveSign Q.basisI) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisK) (Q.quaternion Q.negativeSign Q.basisI) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisK) (Q.quaternion Q.positiveSign Q.basisJ) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisK) (Q.quaternion Q.negativeSign Q.basisJ) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisK) (Q.quaternion Q.positiveSign Q.basisK) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.positiveSign Q.basisK) (Q.quaternion Q.negativeSign Q.basisK) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisK) (Q.quaternion Q.positiveSign Q.basisOne) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisK) (Q.quaternion Q.negativeSign Q.basisOne) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisK) (Q.quaternion Q.positiveSign Q.basisI) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisK) (Q.quaternion Q.negativeSign Q.basisI) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisK) (Q.quaternion Q.positiveSign Q.basisJ) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisK) (Q.quaternion Q.negativeSign Q.basisJ) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisK) (Q.quaternion Q.positiveSign Q.basisK) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }
qActionMultiply (Q.quaternion Q.negativeSign Q.basisK) (Q.quaternion Q.negativeSign Q.basisK) = λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl ; c5 → refl ; c6 → refl ; c7 → refl ; c8 → refl ; c9 → refl ; c10 → refl ; c11 → refl }

qFixesFour : ∀ q →
  (qAction q c0 ≡ c0) × ((qAction q c1 ≡ c1) ×
  ((qAction q c2 ≡ c2) × (qAction q c3 ≡ c3)))
qFixesFour (Q.quaternion Q.positiveSign Q.basisOne) = refl , (refl , (refl , refl))
qFixesFour (Q.quaternion Q.negativeSign Q.basisOne) = refl , (refl , (refl , refl))
qFixesFour (Q.quaternion Q.positiveSign Q.basisI) = refl , (refl , (refl , refl))
qFixesFour (Q.quaternion Q.negativeSign Q.basisI) = refl , (refl , (refl , refl))
qFixesFour (Q.quaternion Q.positiveSign Q.basisJ) = refl , (refl , (refl , refl))
qFixesFour (Q.quaternion Q.negativeSign Q.basisJ) = refl , (refl , (refl , refl))
qFixesFour (Q.quaternion Q.positiveSign Q.basisK) = refl , (refl , (refl , refl))
qFixesFour (Q.quaternion Q.negativeSign Q.basisK) = refl , (refl , (refl , refl))

-- Decode the free eight-point orbit of c4. The four fixed points
-- are outside this orbit and have no asserted inverse law.
qRead : Coordinate12 → Q.Q8
qRead c0 = Q.plusOne
qRead c1 = Q.plusOne
qRead c2 = Q.plusOne
qRead c3 = Q.plusOne
qRead c4 = Q.plusOne
qRead c5 = Q.plusJ
qRead c6 = Q.minusOne
qRead c7 = Q.plusI
qRead c8 = Q.minusK
qRead c9 = Q.minusJ
qRead c10 = Q.plusK
qRead c11 = Q.minusI

qReadAfterAction : ∀ q → qRead (qAction q c4) ≡ q
qReadAfterAction (Q.quaternion Q.positiveSign Q.basisOne) = refl
qReadAfterAction (Q.quaternion Q.negativeSign Q.basisOne) = refl
qReadAfterAction (Q.quaternion Q.positiveSign Q.basisI) = refl
qReadAfterAction (Q.quaternion Q.negativeSign Q.basisI) = refl
qReadAfterAction (Q.quaternion Q.positiveSign Q.basisJ) = refl
qReadAfterAction (Q.quaternion Q.negativeSign Q.basisJ) = refl
qReadAfterAction (Q.quaternion Q.positiveSign Q.basisK) = refl
qReadAfterAction (Q.quaternion Q.negativeSign Q.basisK) = refl

translationI translationJ : Coordinate12 → Coordinate12
translationI = wordAct (sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ [])
translationJ = wordAct (sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ [])

translationIThree : ∀ x → translationI (translationI (translationI x)) ≡ x
translationIThree c0 = refl
translationIThree c1 = refl
translationIThree c2 = refl
translationIThree c3 = refl
translationIThree c4 = refl
translationIThree c5 = refl
translationIThree c6 = refl
translationIThree c7 = refl
translationIThree c8 = refl
translationIThree c9 = refl
translationIThree c10 = refl
translationIThree c11 = refl
translationJThree : ∀ x → translationJ (translationJ (translationJ x)) ≡ x
translationJThree c0 = refl
translationJThree c1 = refl
translationJThree c2 = refl
translationJThree c3 = refl
translationJThree c4 = refl
translationJThree c5 = refl
translationJThree c6 = refl
translationJThree c7 = refl
translationJThree c8 = refl
translationJThree c9 = refl
translationJThree c10 = refl
translationJThree c11 = refl
translationCommute : ∀ x → translationI (translationJ x) ≡ translationJ (translationI x)
translationCommute c0 = refl
translationCommute c1 = refl
translationCommute c2 = refl
translationCommute c3 = refl
translationCommute c4 = refl
translationCommute c5 = refl
translationCommute c6 = refl
translationCommute c7 = refl
translationCommute c8 = refl
translationCommute c9 = refl
translationCommute c10 = refl
translationCommute c11 = refl

power : (Coordinate12 → Coordinate12) → Trit → Coordinate12 → Coordinate12
power f zer x = x
power f pos x = f x
power f neg x = f (f x)

nineAt : Trit → Trit → Coordinate12
nineAt a b = power translationI a (power translationJ b c3)

nineRead : Coordinate12 → Trit × Trit
nineRead c0 = zer , zer
nineRead c1 = zer , zer
nineRead c2 = zer , zer
nineRead c3 = zer , zer
nineRead c4 = pos , neg
nineRead c5 = neg , zer
nineRead c6 = neg , pos
nineRead c7 = zer , neg
nineRead c8 = pos , pos
nineRead c9 = pos , zer
nineRead c10 = neg , neg
nineRead c11 = zer , pos

nineReadAfterAt : ∀ a b → nineRead (nineAt a b) ≡ (a , b)
nineReadAfterAt zer zer = refl
nineReadAfterAt zer pos = refl
nineReadAfterAt zer neg = refl
nineReadAfterAt pos zer = refl
nineReadAfterAt pos pos = refl
nineReadAfterAt pos neg = refl
nineReadAfterAt neg zer = refl
nineReadAfterAt neg pos = refl
nineReadAfterAt neg neg = refl

-- Actual affine linear action of the quaternion point stabilizer,
-- in the original two-trit translation chart. Coefficients obtained
-- from the images of the two unit translations.
open G using (_+3_; negate3)
scalar : Trit → Trit → Trit
scalar zer x = zer
scalar pos x = x
scalar neg x = negate3 x

matrix : Q.Q8 → (Trit × Trit) × (Trit × Trit)
matrix (Q.quaternion Q.positiveSign Q.basisOne) = (pos , zer) , (zer , pos)
matrix (Q.quaternion Q.negativeSign Q.basisOne) = (neg , zer) , (zer , neg)
matrix (Q.quaternion Q.positiveSign Q.basisI) = (pos , pos) , (pos , neg)
matrix (Q.quaternion Q.negativeSign Q.basisI) = (neg , neg) , (neg , pos)
matrix (Q.quaternion Q.positiveSign Q.basisJ) = (pos , neg) , (neg , neg)
matrix (Q.quaternion Q.negativeSign Q.basisJ) = (neg , pos) , (pos , pos)
matrix (Q.quaternion Q.positiveSign Q.basisK) = (zer , neg) , (pos , zer)
matrix (Q.quaternion Q.negativeSign Q.basisK) = (zer , pos) , (neg , zer)

linear : Q.Q8 → Trit → Trit → Trit × Trit
linear q a b with matrix q
... | (u , v) , (w , x) = (scalar u a +3 scalar w b) , (scalar v a +3 scalar x b)

qNineIntertwines : ∀ q a b →
  nineRead (qAction q (nineAt a b)) ≡ linear q a b
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisOne) zer zer = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisOne) zer pos = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisOne) zer neg = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisOne) pos zer = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisOne) pos pos = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisOne) pos neg = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisOne) neg zer = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisOne) neg pos = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisOne) neg neg = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisOne) zer zer = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisOne) zer pos = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisOne) zer neg = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisOne) pos zer = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisOne) pos pos = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisOne) pos neg = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisOne) neg zer = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisOne) neg pos = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisOne) neg neg = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisI) zer zer = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisI) zer pos = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisI) zer neg = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisI) pos zer = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisI) pos pos = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisI) pos neg = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisI) neg zer = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisI) neg pos = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisI) neg neg = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisI) zer zer = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisI) zer pos = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisI) zer neg = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisI) pos zer = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisI) pos pos = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisI) pos neg = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisI) neg zer = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisI) neg pos = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisI) neg neg = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisJ) zer zer = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisJ) zer pos = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisJ) zer neg = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisJ) pos zer = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisJ) pos pos = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisJ) pos neg = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisJ) neg zer = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisJ) neg pos = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisJ) neg neg = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisJ) zer zer = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisJ) zer pos = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisJ) zer neg = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisJ) pos zer = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisJ) pos pos = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisJ) pos neg = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisJ) neg zer = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisJ) neg pos = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisJ) neg neg = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisK) zer zer = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisK) zer pos = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisK) zer neg = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisK) pos zer = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisK) pos pos = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisK) pos neg = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisK) neg zer = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisK) neg pos = refl
qNineIntertwines (Q.quaternion Q.positiveSign Q.basisK) neg neg = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisK) zer zer = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisK) zer pos = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisK) zer neg = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisK) pos zer = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisK) pos pos = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisK) pos neg = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisK) neg zer = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisK) neg pos = refl
qNineIntertwines (Q.quaternion Q.negativeSign Q.basisK) neg neg = refl

-- The central quaternion sign is literal balanced ternary negation.
centralSignOnNine : ∀ a b → linear Q.minusOne a b ≡ (negate3 a , negate3 b)
centralSignOnNine zer zer = refl
centralSignOnNine zer pos = refl
centralSignOnNine zer neg = refl
centralSignOnNine pos zer = refl
centralSignOnNine pos pos = refl
centralSignOnNine pos neg = refl
centralSignOnNine neg zer = refl
centralSignOnNine neg pos = refl
centralSignOnNine neg neg = refl

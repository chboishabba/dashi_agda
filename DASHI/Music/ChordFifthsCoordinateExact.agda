module DASHI.Music.ChordFifthsCoordinateExact where

-- JMD/DASHI. Classical circle of fifths and CRT prior art.
-- Reuse the actual finite catalogue carrier. Source-written; kernel pending.
open import Agda.Builtin.Equality using (_≡_; refl)
import Data.Vec.Base as V
open import DASHI.Music.ChordFiniteCatalogueExact using (Mask)

fifths : Mask → Mask
fifths (a V.∷ b V.∷ c V.∷ d V.∷ e V.∷ f V.∷ g V.∷ h V.∷ i V.∷ j V.∷ k V.∷ l V.∷ V.[]) = (a V.∷ h V.∷ c V.∷ j V.∷ e V.∷ l V.∷ g V.∷ b V.∷ i V.∷ d V.∷ k V.∷ f V.∷ V.[])

chromaticStep : Mask → Mask
chromaticStep (a V.∷ b V.∷ c V.∷ d V.∷ e V.∷ f V.∷ g V.∷ h V.∷ i V.∷ j V.∷ k V.∷ l V.∷ V.[]) = (l V.∷ a V.∷ b V.∷ c V.∷ d V.∷ e V.∷ f V.∷ g V.∷ h V.∷ i V.∷ j V.∷ k V.∷ V.[])

fifthStep : Mask → Mask
fifthStep (a V.∷ b V.∷ c V.∷ d V.∷ e V.∷ f V.∷ g V.∷ h V.∷ i V.∷ j V.∷ k V.∷ l V.∷ V.[]) = (f V.∷ g V.∷ h V.∷ i V.∷ j V.∷ k V.∷ l V.∷ a V.∷ b V.∷ c V.∷ d V.∷ e V.∷ V.[])

fifthsInvolution : ∀ x → fifths (fifths x) ≡ x
fifthsInvolution (a V.∷ b V.∷ c V.∷ d V.∷ e V.∷ f V.∷ g V.∷ h V.∷ i V.∷ j V.∷ k V.∷ l V.∷ V.[]) = refl

fifthsConjugacy : ∀ x → fifths (fifthStep x) ≡ chromaticStep (fifths x)
fifthsConjugacy (a V.∷ b V.∷ c V.∷ d V.∷ e V.∷ f V.∷ g V.∷ h V.∷ i V.∷ j V.∷ k V.∷ l V.∷ V.[]) = refl

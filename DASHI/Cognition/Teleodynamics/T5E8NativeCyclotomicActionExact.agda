module DASHI.Cognition.Teleodynamics.T5E8NativeCyclotomicActionExact where

-- Johl Brown / DASHI: actual 243+5 coefficient reader over the EXISTING
-- Cyclotomic3 amplitude carrier. Classical Chevalley/Tits and Washington
-- cyclotomic source (DOI 10.1007/978-1-4612-1934-7) retain attribution.
-- Original JMD/Ibrahim, Monster and F81 owners remain separate.
-- F81 has characteristic 3; Q(zeta3) has characteristic zero. No field
-- identification is made. Source-written, not kernel-run.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _/_)
open import Data.Rational.Tactic.RingSolver using (solve)
import Data.Integer as Z
import Data.Vec as Vec
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (cong)
open import DASHI.Algebra.Trit using (Trit; neg; zer; pos)
import DASHI.Moonshine.C3CyclotomicAmplitudeAlgebraExact as C
import DASHI.Moonshine.Monster3BFiniteSchrodingerFunctionModuleExact as S
import DASHI.Cognition.Teleodynamics.ExceptionalE6E8PluckerDualityExact as P
import DASHI.Cognition.Teleodynamics.T5E8OriginalResidueExact as R
import DASHI.Cognition.Teleodynamics.T5Antipodal5E8FreeModuleExact as F
import DASHI.Cognition.Teleodynamics.T5Antipodal5E8IndexedBasisExact as B
import DASHI.Cognition.Teleodynamics.T5Antipodal5E8NativePhaseCubeExact as N
import DASHI.Cognition.Teleodynamics.T5E8OriginalWeylActionExact as W

Module : Set
Module = F.Coordinate → C.Cyclotomic3

NativeModule : Set
NativeModule = N.BasisLabel → C.Cyclotomic3

toModule : NativeModule → Module
toModule f i = f (B.basisBackward i)

fromModule : Module → NativeModule
fromModule f i = f (B.basisForward i)

nativeLeft : (f : NativeModule) (i : N.BasisLabel) →
  fromModule (toModule f) i ≡ f i
nativeLeft f i = cong f (B.basisLeft i)

nativeRight : (f : Module) (i : F.Coordinate) →
  toModule (fromModule f) i ≡ f i
nativeRight f i = cong f (B.basisRight i)

integerScalar : Z.ℤ → ℚ
integerScalar z = z / 1

third : ℚ
third = (Z.+ 1) / 3

sumC : {A : Set} → List A → (A → C.Cyclotomic3) → C.Cyclotomic3
sumC [] f = C.zero
sumC (x ∷ xs) f = S.addC3 (f x) (sumC xs f)

-- Same C structure tensor; same actual original 248 indexed directions.
bracket : Module → Module → Module
bracket f g l = sumC F.coordinates (λ i →
  sumC F.coordinates (λ j →
    S.scaleC3 (integerScalar (F.C i j l)) (C.multiply (f i) (g j))))

nativeBracket : NativeModule → NativeModule → NativeModule
nativeBracket f g = fromModule (bracket (toModule f) (toModule g))

scaledTits : W.Simple → Module → Module
scaledTits a f l = sumC F.coordinates (λ i →
  S.scaleC3 (integerScalar (W.matrix a i l)) (f i))

tits : W.Simple → Module → Module
tits a f l = S.scaleC3 third (scaledTits a f l)

nativeTits : W.Simple → NativeModule → NativeModule
nativeTits a f = fromModule (tits a (toModule f))

-- Eight simple-lattice-coordinate characters. The Finite-field residue is
-- only the exponent; the amplitude itself lies in Q(zeta3).
grade : W.Simple → F.Coordinate → Trit
grade a (inj₁ i) = R.res (F.at (W.actorCode a) (Vec.lookup F.simpleCoordinates i))
grade a (inj₂ h) = zer

character : W.Simple → Module → Module
character a f l = C.multiply (S.phase (grade a l)) (f l)

nativeCharacter : W.Simple → NativeModule → NativeModule
nativeCharacter a f = fromModule (character a (toModule f))

phaseAdd : (a b : Trit) → S.phase (a P.⊕ b) ≡ C.multiply (S.phase a) (S.phase b)
phaseAdd zer zer = refl
phaseAdd zer pos = refl
phaseAdd zer neg = refl
phaseAdd pos zer = refl
phaseAdd pos pos = refl
phaseAdd pos neg = refl
phaseAdd neg zer = refl
phaseAdd neg pos = refl
phaseAdd neg neg = refl

-- The actual original cyclotomic pair arithmetic is used here; this is
-- not an integer exponent test promoted to a field identity.
phaseCube : (t : Trit) (x : C.Cyclotomic3) →
  C.multiply (S.phase t) (C.multiply (S.phase t) (C.multiply (S.phase t) x)) ≡ x
phaseCube zer (C.cyclotomic3 u v) = C.cyclotomic3Ext
  (solve (u ∷ v ∷ [])) (solve (u ∷ v ∷ []))
phaseCube pos (C.cyclotomic3 u v) = C.cyclotomic3Ext
  (solve (u ∷ v ∷ [])) (solve (u ∷ v ∷ []))
phaseCube neg (C.cyclotomic3 u v) = C.cyclotomic3Ext
  (solve (u ∷ v ∷ [])) (solve (u ∷ v ∷ []))

characterCube : (a : W.Simple) (f : Module) (l : F.Coordinate) →
  character a (character a (character a f)) l ≡ f l
characterCube a f l = phaseCube (grade a l) (f l)

-- The Lean companion proves field-generic structure-tensor and action
-- laws on the same generated table. The Agda-to-mathlib pair-coordinate
-- identification remains a separate pinned proof gate, not an axiom.

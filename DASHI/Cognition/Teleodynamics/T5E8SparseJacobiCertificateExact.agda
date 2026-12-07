module DASHI.Cognition.Teleodynamics.T5E8SparseJacobiCertificateExact where

-- Johl Brown / DASHI: actual native sparse Jacobi receiver.
-- Classical finite-sum algebra and E8 lattice bracket retain prior art
-- (Frenkel--Kac, Conway--Sloane, Manivel); original M81 is Griess's.
-- All finite obligations are kernel reduction proof bodies, not imported
-- JS/Lean booleans or postulates. Kernel replay remains outstanding.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
import Data.Integer.Properties as Z
open import Data.List.Base as L using (List; []; _∷_; _++_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)
import Data.Fin as Fin
import Data.Vec as Vec
import DASHI.Cognition.Teleodynamics.T5Antipodal5E8IndexedBasisExact as B
import DASHI.Cognition.Teleodynamics.T5Antipodal5E8NativePhaseCubeExact as Native
import DASHI.Cognition.Teleodynamics.T5Antipodal5E8FreeModuleExact as F
import DASHI.Cognition.Teleodynamics.T5E8SparseJacobiTableExact as D

open F using (Coordinate; Sparse; Term; coordinates; coefficient; code; sum)

infixr 5 _∷ᵃ_
data AllP {A : Set} (P : A → Set) : List A → Set where
  []ᵃ : AllP P []
  _∷ᵃ_ : ∀ {x xs} → P x → AllP P xs → AllP P (x ∷ xs)

data Member {A : Set} (x : A) : List A → Set where
  here : ∀ {xs} → Member x (x ∷ xs)
  there : ∀ {y xs} → Member x xs → Member x (y ∷ xs)

allGet : ∀ {A : Set} {P : A → Set} {x xs} →
  AllP P xs → Member x xs → P x
allGet (p ∷ᵃ ps) here = p
allGet (p ∷ᵃ ps) (there m) = allGet ps m

mapMember : ∀ {A C : Set} (f : A → C) {x xs} →
  Member x xs → Member (f x) (L.map f xs)
mapMember f here = here
mapMember f (there p) = there (mapMember f p)

appendLeft : ∀ {A : Set} {x : A} {xs} (ys : List A) →
  Member x xs → Member x (xs ++ ys)
appendLeft ys here = here
appendLeft ys (there p) = there (appendLeft ys p)

appendRight : ∀ {A : Set} {x : A} (xs : List A) {ys} →
  Member x ys → Member x (xs ++ ys)
appendRight [] p = p
appendRight (x ∷ xs) p = there (appendRight xs p)

lookupMember : ∀ {A : Set} {n} (xs : Vec.Vec A n) (i : Fin.Fin n) →
  Member (Vec.lookup xs i) (Vec.toList xs)
lookupMember Vec.[] ()
lookupMember (x Vec.∷ xs) Fin.zero = here
lookupMember (x Vec.∷ xs) (Fin.suc i) = there (lookupMember xs i)

rootMember : (i : B.RootIndex) → Member i F.rootIndices
rootMember i = subst (λ x → Member x F.rootIndices) (B.lookupAll 240 i)
  (lookupMember (B.allIndices 240) i)

cartanMember : (h : Native.CartanCoordinate) → Member h F.cartans
cartanMember (Native.blockSecondAxis , false) = here
cartanMember (Native.blockSecondAxis , true) = there (here)
cartanMember (Native.blockFirstAxis , false) = there (there (here))
cartanMember (Native.blockFirstAxis , true) = there (there (there (here)))
cartanMember (Native.blockSameSign , false) = there (there (there (there (here))))
cartanMember (Native.blockSameSign , true) = there (there (there (there (there (here)))))
cartanMember (Native.blockOppositeSign , false) = there (there (there (there (there (there (here))))))
cartanMember (Native.blockOppositeSign , true) = there (there (there (there (there (there (there (here)))))))

complete : (i : Coordinate) → Member i coordinates
complete (inj₁ i) = appendLeft (L.map inj₂ F.cartans) (mapMember inj₁ (rootMember i))
complete (inj₂ h) = appendRight (L.map inj₁ F.rootIndices) (mapMember inj₂ (cartanMember h))

infixr 6 _and_
_and_ : Bool → Bool → Bool
true and b = b
false and b = false

not : Bool → Bool
not true = false
not false = true

andL : ∀ {a b} → a and b ≡ true → a ≡ true
andL {true} p = refl
andL {false} ()

andR : ∀ {a b} → a and b ≡ true → b ≡ true
andR {true} p = p
andR {false} ()

notFalse : ∀ {b} → not b ≡ true → b ≡ false
notFalse {true} ()
notFalse {false} p = refl

all : ∀ {A : Set} → (A → Bool) → List A → Bool
all f [] = true
all f (x ∷ xs) = f x and all f xs

allSound : ∀ {A : Set} (f : A → Bool) {x xs} →
  all f xs ≡ true → Member x xs → f x ≡ true
allSound f h here = andL h
allSound f h (there p) = allSound f (andR h) p

mapEqAt : ∀ {A C : Set} (f g : A → C) {x xs} →
  L.map f xs ≡ L.map g xs → Member x xs → f x ≡ g x
mapEqAt f g h here = justInj (cong head h)
  where
  head : ∀ {A : Set} → List A → Maybe A
  head [] = nothing
  head (x ∷ xs) = just x
  justInj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  justInj refl = refl
mapEqAt f g h (there p) = mapEqAt f g (cong tail h) p
  where
  tail : ∀ {A : Set} → List A → List A
  tail [] = []
  tail (x ∷ xs) = xs

nonEmpty : ∀ {A : Set} → List A → Bool
nonEmpty [] = false
nonEmpty (x ∷ xs) = true

emptySound : ∀ {A : Set} (xs : List A) → nonEmpty xs ≡ false → xs ≡ []
emptySound [] p = refl
emptySound (x ∷ xs) ()

keep : ∀ {A : Set} → (A → Bool) → List A → List A
keep f [] = []
keep f (x ∷ xs) with f x
... | true = x ∷ keep f xs
... | false = keep f xs

keepMember : ∀ {A : Set} (f : A → Bool) {x xs} →
  Member x xs → f x ≡ true → Member x (keep f xs)
keepMember f here h rewrite h = here
keepMember f (there {y = y} p) h with f y
... | true = there (keepMember f p h)
... | false = keepMember f p h

-- First finite obligation: exact equality to the existing native formula.
FormulaRow : Coordinate → Set
FormulaRow i = L.map (F.basisBracket i) coordinates ≡ L.map (D.fast i) coordinates

-- Second finite obligation: transpose incidence, not a guessed support list.
ActiveRow : Coordinate → Set
ActiveRow m = D.active m ≡ keep (λ i → nonEmpty (D.fast i m)) coordinates

-- Finite obligations are factored into independent closed row proof bodies.
-- Their definitions below are generated by the existing native coordinate order.
formula0 : FormulaRow (D.coord 0)
formula0 = refl

formula1 : FormulaRow (D.coord 1)
formula1 = refl

formula2 : FormulaRow (D.coord 2)
formula2 = refl

formula3 : FormulaRow (D.coord 3)
formula3 = refl

formula4 : FormulaRow (D.coord 4)
formula4 = refl

formula5 : FormulaRow (D.coord 5)
formula5 = refl

formula6 : FormulaRow (D.coord 6)
formula6 = refl

formula7 : FormulaRow (D.coord 7)
formula7 = refl

formula8 : FormulaRow (D.coord 8)
formula8 = refl

formula9 : FormulaRow (D.coord 9)
formula9 = refl

formula10 : FormulaRow (D.coord 10)
formula10 = refl

formula11 : FormulaRow (D.coord 11)
formula11 = refl

formula12 : FormulaRow (D.coord 12)
formula12 = refl

formula13 : FormulaRow (D.coord 13)
formula13 = refl

formula14 : FormulaRow (D.coord 14)
formula14 = refl

formula15 : FormulaRow (D.coord 15)
formula15 = refl

formula16 : FormulaRow (D.coord 16)
formula16 = refl

formula17 : FormulaRow (D.coord 17)
formula17 = refl

formula18 : FormulaRow (D.coord 18)
formula18 = refl

formula19 : FormulaRow (D.coord 19)
formula19 = refl

formula20 : FormulaRow (D.coord 20)
formula20 = refl

formula21 : FormulaRow (D.coord 21)
formula21 = refl

formula22 : FormulaRow (D.coord 22)
formula22 = refl

formula23 : FormulaRow (D.coord 23)
formula23 = refl

formula24 : FormulaRow (D.coord 24)
formula24 = refl

formula25 : FormulaRow (D.coord 25)
formula25 = refl

formula26 : FormulaRow (D.coord 26)
formula26 = refl

formula27 : FormulaRow (D.coord 27)
formula27 = refl

formula28 : FormulaRow (D.coord 28)
formula28 = refl

formula29 : FormulaRow (D.coord 29)
formula29 = refl

formula30 : FormulaRow (D.coord 30)
formula30 = refl

formula31 : FormulaRow (D.coord 31)
formula31 = refl

formula32 : FormulaRow (D.coord 32)
formula32 = refl

formula33 : FormulaRow (D.coord 33)
formula33 = refl

formula34 : FormulaRow (D.coord 34)
formula34 = refl

formula35 : FormulaRow (D.coord 35)
formula35 = refl

formula36 : FormulaRow (D.coord 36)
formula36 = refl

formula37 : FormulaRow (D.coord 37)
formula37 = refl

formula38 : FormulaRow (D.coord 38)
formula38 = refl

formula39 : FormulaRow (D.coord 39)
formula39 = refl

formula40 : FormulaRow (D.coord 40)
formula40 = refl

formula41 : FormulaRow (D.coord 41)
formula41 = refl

formula42 : FormulaRow (D.coord 42)
formula42 = refl

formula43 : FormulaRow (D.coord 43)
formula43 = refl

formula44 : FormulaRow (D.coord 44)
formula44 = refl

formula45 : FormulaRow (D.coord 45)
formula45 = refl

formula46 : FormulaRow (D.coord 46)
formula46 = refl

formula47 : FormulaRow (D.coord 47)
formula47 = refl

formula48 : FormulaRow (D.coord 48)
formula48 = refl

formula49 : FormulaRow (D.coord 49)
formula49 = refl

formula50 : FormulaRow (D.coord 50)
formula50 = refl

formula51 : FormulaRow (D.coord 51)
formula51 = refl

formula52 : FormulaRow (D.coord 52)
formula52 = refl

formula53 : FormulaRow (D.coord 53)
formula53 = refl

formula54 : FormulaRow (D.coord 54)
formula54 = refl

formula55 : FormulaRow (D.coord 55)
formula55 = refl

formula56 : FormulaRow (D.coord 56)
formula56 = refl

formula57 : FormulaRow (D.coord 57)
formula57 = refl

formula58 : FormulaRow (D.coord 58)
formula58 = refl

formula59 : FormulaRow (D.coord 59)
formula59 = refl

formula60 : FormulaRow (D.coord 60)
formula60 = refl

formula61 : FormulaRow (D.coord 61)
formula61 = refl

formula62 : FormulaRow (D.coord 62)
formula62 = refl

formula63 : FormulaRow (D.coord 63)
formula63 = refl

formula64 : FormulaRow (D.coord 64)
formula64 = refl

formula65 : FormulaRow (D.coord 65)
formula65 = refl

formula66 : FormulaRow (D.coord 66)
formula66 = refl

formula67 : FormulaRow (D.coord 67)
formula67 = refl

formula68 : FormulaRow (D.coord 68)
formula68 = refl

formula69 : FormulaRow (D.coord 69)
formula69 = refl

formula70 : FormulaRow (D.coord 70)
formula70 = refl

formula71 : FormulaRow (D.coord 71)
formula71 = refl

formula72 : FormulaRow (D.coord 72)
formula72 = refl

formula73 : FormulaRow (D.coord 73)
formula73 = refl

formula74 : FormulaRow (D.coord 74)
formula74 = refl

formula75 : FormulaRow (D.coord 75)
formula75 = refl

formula76 : FormulaRow (D.coord 76)
formula76 = refl

formula77 : FormulaRow (D.coord 77)
formula77 = refl

formula78 : FormulaRow (D.coord 78)
formula78 = refl

formula79 : FormulaRow (D.coord 79)
formula79 = refl

formula80 : FormulaRow (D.coord 80)
formula80 = refl

formula81 : FormulaRow (D.coord 81)
formula81 = refl

formula82 : FormulaRow (D.coord 82)
formula82 = refl

formula83 : FormulaRow (D.coord 83)
formula83 = refl

formula84 : FormulaRow (D.coord 84)
formula84 = refl

formula85 : FormulaRow (D.coord 85)
formula85 = refl

formula86 : FormulaRow (D.coord 86)
formula86 = refl

formula87 : FormulaRow (D.coord 87)
formula87 = refl

formula88 : FormulaRow (D.coord 88)
formula88 = refl

formula89 : FormulaRow (D.coord 89)
formula89 = refl

formula90 : FormulaRow (D.coord 90)
formula90 = refl

formula91 : FormulaRow (D.coord 91)
formula91 = refl

formula92 : FormulaRow (D.coord 92)
formula92 = refl

formula93 : FormulaRow (D.coord 93)
formula93 = refl

formula94 : FormulaRow (D.coord 94)
formula94 = refl

formula95 : FormulaRow (D.coord 95)
formula95 = refl

formula96 : FormulaRow (D.coord 96)
formula96 = refl

formula97 : FormulaRow (D.coord 97)
formula97 = refl

formula98 : FormulaRow (D.coord 98)
formula98 = refl

formula99 : FormulaRow (D.coord 99)
formula99 = refl

formula100 : FormulaRow (D.coord 100)
formula100 = refl

formula101 : FormulaRow (D.coord 101)
formula101 = refl

formula102 : FormulaRow (D.coord 102)
formula102 = refl

formula103 : FormulaRow (D.coord 103)
formula103 = refl

formula104 : FormulaRow (D.coord 104)
formula104 = refl

formula105 : FormulaRow (D.coord 105)
formula105 = refl

formula106 : FormulaRow (D.coord 106)
formula106 = refl

formula107 : FormulaRow (D.coord 107)
formula107 = refl

formula108 : FormulaRow (D.coord 108)
formula108 = refl

formula109 : FormulaRow (D.coord 109)
formula109 = refl

formula110 : FormulaRow (D.coord 110)
formula110 = refl

formula111 : FormulaRow (D.coord 111)
formula111 = refl

formula112 : FormulaRow (D.coord 112)
formula112 = refl

formula113 : FormulaRow (D.coord 113)
formula113 = refl

formula114 : FormulaRow (D.coord 114)
formula114 = refl

formula115 : FormulaRow (D.coord 115)
formula115 = refl

formula116 : FormulaRow (D.coord 116)
formula116 = refl

formula117 : FormulaRow (D.coord 117)
formula117 = refl

formula118 : FormulaRow (D.coord 118)
formula118 = refl

formula119 : FormulaRow (D.coord 119)
formula119 = refl

formula120 : FormulaRow (D.coord 120)
formula120 = refl

formula121 : FormulaRow (D.coord 121)
formula121 = refl

formula122 : FormulaRow (D.coord 122)
formula122 = refl

formula123 : FormulaRow (D.coord 123)
formula123 = refl

formula124 : FormulaRow (D.coord 124)
formula124 = refl

formula125 : FormulaRow (D.coord 125)
formula125 = refl

formula126 : FormulaRow (D.coord 126)
formula126 = refl

formula127 : FormulaRow (D.coord 127)
formula127 = refl

formula128 : FormulaRow (D.coord 128)
formula128 = refl

formula129 : FormulaRow (D.coord 129)
formula129 = refl

formula130 : FormulaRow (D.coord 130)
formula130 = refl

formula131 : FormulaRow (D.coord 131)
formula131 = refl

formula132 : FormulaRow (D.coord 132)
formula132 = refl

formula133 : FormulaRow (D.coord 133)
formula133 = refl

formula134 : FormulaRow (D.coord 134)
formula134 = refl

formula135 : FormulaRow (D.coord 135)
formula135 = refl

formula136 : FormulaRow (D.coord 136)
formula136 = refl

formula137 : FormulaRow (D.coord 137)
formula137 = refl

formula138 : FormulaRow (D.coord 138)
formula138 = refl

formula139 : FormulaRow (D.coord 139)
formula139 = refl

formula140 : FormulaRow (D.coord 140)
formula140 = refl

formula141 : FormulaRow (D.coord 141)
formula141 = refl

formula142 : FormulaRow (D.coord 142)
formula142 = refl

formula143 : FormulaRow (D.coord 143)
formula143 = refl

formula144 : FormulaRow (D.coord 144)
formula144 = refl

formula145 : FormulaRow (D.coord 145)
formula145 = refl

formula146 : FormulaRow (D.coord 146)
formula146 = refl

formula147 : FormulaRow (D.coord 147)
formula147 = refl

formula148 : FormulaRow (D.coord 148)
formula148 = refl

formula149 : FormulaRow (D.coord 149)
formula149 = refl

formula150 : FormulaRow (D.coord 150)
formula150 = refl

formula151 : FormulaRow (D.coord 151)
formula151 = refl

formula152 : FormulaRow (D.coord 152)
formula152 = refl

formula153 : FormulaRow (D.coord 153)
formula153 = refl

formula154 : FormulaRow (D.coord 154)
formula154 = refl

formula155 : FormulaRow (D.coord 155)
formula155 = refl

formula156 : FormulaRow (D.coord 156)
formula156 = refl

formula157 : FormulaRow (D.coord 157)
formula157 = refl

formula158 : FormulaRow (D.coord 158)
formula158 = refl

formula159 : FormulaRow (D.coord 159)
formula159 = refl

formula160 : FormulaRow (D.coord 160)
formula160 = refl

formula161 : FormulaRow (D.coord 161)
formula161 = refl

formula162 : FormulaRow (D.coord 162)
formula162 = refl

formula163 : FormulaRow (D.coord 163)
formula163 = refl

formula164 : FormulaRow (D.coord 164)
formula164 = refl

formula165 : FormulaRow (D.coord 165)
formula165 = refl

formula166 : FormulaRow (D.coord 166)
formula166 = refl

formula167 : FormulaRow (D.coord 167)
formula167 = refl

formula168 : FormulaRow (D.coord 168)
formula168 = refl

formula169 : FormulaRow (D.coord 169)
formula169 = refl

formula170 : FormulaRow (D.coord 170)
formula170 = refl

formula171 : FormulaRow (D.coord 171)
formula171 = refl

formula172 : FormulaRow (D.coord 172)
formula172 = refl

formula173 : FormulaRow (D.coord 173)
formula173 = refl

formula174 : FormulaRow (D.coord 174)
formula174 = refl

formula175 : FormulaRow (D.coord 175)
formula175 = refl

formula176 : FormulaRow (D.coord 176)
formula176 = refl

formula177 : FormulaRow (D.coord 177)
formula177 = refl

formula178 : FormulaRow (D.coord 178)
formula178 = refl

formula179 : FormulaRow (D.coord 179)
formula179 = refl

formula180 : FormulaRow (D.coord 180)
formula180 = refl

formula181 : FormulaRow (D.coord 181)
formula181 = refl

formula182 : FormulaRow (D.coord 182)
formula182 = refl

formula183 : FormulaRow (D.coord 183)
formula183 = refl

formula184 : FormulaRow (D.coord 184)
formula184 = refl

formula185 : FormulaRow (D.coord 185)
formula185 = refl

formula186 : FormulaRow (D.coord 186)
formula186 = refl

formula187 : FormulaRow (D.coord 187)
formula187 = refl

formula188 : FormulaRow (D.coord 188)
formula188 = refl

formula189 : FormulaRow (D.coord 189)
formula189 = refl

formula190 : FormulaRow (D.coord 190)
formula190 = refl

formula191 : FormulaRow (D.coord 191)
formula191 = refl

formula192 : FormulaRow (D.coord 192)
formula192 = refl

formula193 : FormulaRow (D.coord 193)
formula193 = refl

formula194 : FormulaRow (D.coord 194)
formula194 = refl

formula195 : FormulaRow (D.coord 195)
formula195 = refl

formula196 : FormulaRow (D.coord 196)
formula196 = refl

formula197 : FormulaRow (D.coord 197)
formula197 = refl

formula198 : FormulaRow (D.coord 198)
formula198 = refl

formula199 : FormulaRow (D.coord 199)
formula199 = refl

formula200 : FormulaRow (D.coord 200)
formula200 = refl

formula201 : FormulaRow (D.coord 201)
formula201 = refl

formula202 : FormulaRow (D.coord 202)
formula202 = refl

formula203 : FormulaRow (D.coord 203)
formula203 = refl

formula204 : FormulaRow (D.coord 204)
formula204 = refl

formula205 : FormulaRow (D.coord 205)
formula205 = refl

formula206 : FormulaRow (D.coord 206)
formula206 = refl

formula207 : FormulaRow (D.coord 207)
formula207 = refl

formula208 : FormulaRow (D.coord 208)
formula208 = refl

formula209 : FormulaRow (D.coord 209)
formula209 = refl

formula210 : FormulaRow (D.coord 210)
formula210 = refl

formula211 : FormulaRow (D.coord 211)
formula211 = refl

formula212 : FormulaRow (D.coord 212)
formula212 = refl

formula213 : FormulaRow (D.coord 213)
formula213 = refl

formula214 : FormulaRow (D.coord 214)
formula214 = refl

formula215 : FormulaRow (D.coord 215)
formula215 = refl

formula216 : FormulaRow (D.coord 216)
formula216 = refl

formula217 : FormulaRow (D.coord 217)
formula217 = refl

formula218 : FormulaRow (D.coord 218)
formula218 = refl

formula219 : FormulaRow (D.coord 219)
formula219 = refl

formula220 : FormulaRow (D.coord 220)
formula220 = refl

formula221 : FormulaRow (D.coord 221)
formula221 = refl

formula222 : FormulaRow (D.coord 222)
formula222 = refl

formula223 : FormulaRow (D.coord 223)
formula223 = refl

formula224 : FormulaRow (D.coord 224)
formula224 = refl

formula225 : FormulaRow (D.coord 225)
formula225 = refl

formula226 : FormulaRow (D.coord 226)
formula226 = refl

formula227 : FormulaRow (D.coord 227)
formula227 = refl

formula228 : FormulaRow (D.coord 228)
formula228 = refl

formula229 : FormulaRow (D.coord 229)
formula229 = refl

formula230 : FormulaRow (D.coord 230)
formula230 = refl

formula231 : FormulaRow (D.coord 231)
formula231 = refl

formula232 : FormulaRow (D.coord 232)
formula232 = refl

formula233 : FormulaRow (D.coord 233)
formula233 = refl

formula234 : FormulaRow (D.coord 234)
formula234 = refl

formula235 : FormulaRow (D.coord 235)
formula235 = refl

formula236 : FormulaRow (D.coord 236)
formula236 = refl

formula237 : FormulaRow (D.coord 237)
formula237 = refl

formula238 : FormulaRow (D.coord 238)
formula238 = refl

formula239 : FormulaRow (D.coord 239)
formula239 = refl

formula240 : FormulaRow (D.coord 240)
formula240 = refl

formula241 : FormulaRow (D.coord 241)
formula241 = refl

formula242 : FormulaRow (D.coord 242)
formula242 = refl

formula243 : FormulaRow (D.coord 243)
formula243 = refl

formula244 : FormulaRow (D.coord 244)
formula244 = refl

formula245 : FormulaRow (D.coord 245)
formula245 = refl

formula246 : FormulaRow (D.coord 246)
formula246 = refl

formula247 : FormulaRow (D.coord 247)
formula247 = refl

formulaRows : AllP FormulaRow coordinates
formulaRows =
  formula0 ∷ᵃ
  formula1 ∷ᵃ
  formula2 ∷ᵃ
  formula3 ∷ᵃ
  formula4 ∷ᵃ
  formula5 ∷ᵃ
  formula6 ∷ᵃ
  formula7 ∷ᵃ
  formula8 ∷ᵃ
  formula9 ∷ᵃ
  formula10 ∷ᵃ
  formula11 ∷ᵃ
  formula12 ∷ᵃ
  formula13 ∷ᵃ
  formula14 ∷ᵃ
  formula15 ∷ᵃ
  formula16 ∷ᵃ
  formula17 ∷ᵃ
  formula18 ∷ᵃ
  formula19 ∷ᵃ
  formula20 ∷ᵃ
  formula21 ∷ᵃ
  formula22 ∷ᵃ
  formula23 ∷ᵃ
  formula24 ∷ᵃ
  formula25 ∷ᵃ
  formula26 ∷ᵃ
  formula27 ∷ᵃ
  formula28 ∷ᵃ
  formula29 ∷ᵃ
  formula30 ∷ᵃ
  formula31 ∷ᵃ
  formula32 ∷ᵃ
  formula33 ∷ᵃ
  formula34 ∷ᵃ
  formula35 ∷ᵃ
  formula36 ∷ᵃ
  formula37 ∷ᵃ
  formula38 ∷ᵃ
  formula39 ∷ᵃ
  formula40 ∷ᵃ
  formula41 ∷ᵃ
  formula42 ∷ᵃ
  formula43 ∷ᵃ
  formula44 ∷ᵃ
  formula45 ∷ᵃ
  formula46 ∷ᵃ
  formula47 ∷ᵃ
  formula48 ∷ᵃ
  formula49 ∷ᵃ
  formula50 ∷ᵃ
  formula51 ∷ᵃ
  formula52 ∷ᵃ
  formula53 ∷ᵃ
  formula54 ∷ᵃ
  formula55 ∷ᵃ
  formula56 ∷ᵃ
  formula57 ∷ᵃ
  formula58 ∷ᵃ
  formula59 ∷ᵃ
  formula60 ∷ᵃ
  formula61 ∷ᵃ
  formula62 ∷ᵃ
  formula63 ∷ᵃ
  formula64 ∷ᵃ
  formula65 ∷ᵃ
  formula66 ∷ᵃ
  formula67 ∷ᵃ
  formula68 ∷ᵃ
  formula69 ∷ᵃ
  formula70 ∷ᵃ
  formula71 ∷ᵃ
  formula72 ∷ᵃ
  formula73 ∷ᵃ
  formula74 ∷ᵃ
  formula75 ∷ᵃ
  formula76 ∷ᵃ
  formula77 ∷ᵃ
  formula78 ∷ᵃ
  formula79 ∷ᵃ
  formula80 ∷ᵃ
  formula81 ∷ᵃ
  formula82 ∷ᵃ
  formula83 ∷ᵃ
  formula84 ∷ᵃ
  formula85 ∷ᵃ
  formula86 ∷ᵃ
  formula87 ∷ᵃ
  formula88 ∷ᵃ
  formula89 ∷ᵃ
  formula90 ∷ᵃ
  formula91 ∷ᵃ
  formula92 ∷ᵃ
  formula93 ∷ᵃ
  formula94 ∷ᵃ
  formula95 ∷ᵃ
  formula96 ∷ᵃ
  formula97 ∷ᵃ
  formula98 ∷ᵃ
  formula99 ∷ᵃ
  formula100 ∷ᵃ
  formula101 ∷ᵃ
  formula102 ∷ᵃ
  formula103 ∷ᵃ
  formula104 ∷ᵃ
  formula105 ∷ᵃ
  formula106 ∷ᵃ
  formula107 ∷ᵃ
  formula108 ∷ᵃ
  formula109 ∷ᵃ
  formula110 ∷ᵃ
  formula111 ∷ᵃ
  formula112 ∷ᵃ
  formula113 ∷ᵃ
  formula114 ∷ᵃ
  formula115 ∷ᵃ
  formula116 ∷ᵃ
  formula117 ∷ᵃ
  formula118 ∷ᵃ
  formula119 ∷ᵃ
  formula120 ∷ᵃ
  formula121 ∷ᵃ
  formula122 ∷ᵃ
  formula123 ∷ᵃ
  formula124 ∷ᵃ
  formula125 ∷ᵃ
  formula126 ∷ᵃ
  formula127 ∷ᵃ
  formula128 ∷ᵃ
  formula129 ∷ᵃ
  formula130 ∷ᵃ
  formula131 ∷ᵃ
  formula132 ∷ᵃ
  formula133 ∷ᵃ
  formula134 ∷ᵃ
  formula135 ∷ᵃ
  formula136 ∷ᵃ
  formula137 ∷ᵃ
  formula138 ∷ᵃ
  formula139 ∷ᵃ
  formula140 ∷ᵃ
  formula141 ∷ᵃ
  formula142 ∷ᵃ
  formula143 ∷ᵃ
  formula144 ∷ᵃ
  formula145 ∷ᵃ
  formula146 ∷ᵃ
  formula147 ∷ᵃ
  formula148 ∷ᵃ
  formula149 ∷ᵃ
  formula150 ∷ᵃ
  formula151 ∷ᵃ
  formula152 ∷ᵃ
  formula153 ∷ᵃ
  formula154 ∷ᵃ
  formula155 ∷ᵃ
  formula156 ∷ᵃ
  formula157 ∷ᵃ
  formula158 ∷ᵃ
  formula159 ∷ᵃ
  formula160 ∷ᵃ
  formula161 ∷ᵃ
  formula162 ∷ᵃ
  formula163 ∷ᵃ
  formula164 ∷ᵃ
  formula165 ∷ᵃ
  formula166 ∷ᵃ
  formula167 ∷ᵃ
  formula168 ∷ᵃ
  formula169 ∷ᵃ
  formula170 ∷ᵃ
  formula171 ∷ᵃ
  formula172 ∷ᵃ
  formula173 ∷ᵃ
  formula174 ∷ᵃ
  formula175 ∷ᵃ
  formula176 ∷ᵃ
  formula177 ∷ᵃ
  formula178 ∷ᵃ
  formula179 ∷ᵃ
  formula180 ∷ᵃ
  formula181 ∷ᵃ
  formula182 ∷ᵃ
  formula183 ∷ᵃ
  formula184 ∷ᵃ
  formula185 ∷ᵃ
  formula186 ∷ᵃ
  formula187 ∷ᵃ
  formula188 ∷ᵃ
  formula189 ∷ᵃ
  formula190 ∷ᵃ
  formula191 ∷ᵃ
  formula192 ∷ᵃ
  formula193 ∷ᵃ
  formula194 ∷ᵃ
  formula195 ∷ᵃ
  formula196 ∷ᵃ
  formula197 ∷ᵃ
  formula198 ∷ᵃ
  formula199 ∷ᵃ
  formula200 ∷ᵃ
  formula201 ∷ᵃ
  formula202 ∷ᵃ
  formula203 ∷ᵃ
  formula204 ∷ᵃ
  formula205 ∷ᵃ
  formula206 ∷ᵃ
  formula207 ∷ᵃ
  formula208 ∷ᵃ
  formula209 ∷ᵃ
  formula210 ∷ᵃ
  formula211 ∷ᵃ
  formula212 ∷ᵃ
  formula213 ∷ᵃ
  formula214 ∷ᵃ
  formula215 ∷ᵃ
  formula216 ∷ᵃ
  formula217 ∷ᵃ
  formula218 ∷ᵃ
  formula219 ∷ᵃ
  formula220 ∷ᵃ
  formula221 ∷ᵃ
  formula222 ∷ᵃ
  formula223 ∷ᵃ
  formula224 ∷ᵃ
  formula225 ∷ᵃ
  formula226 ∷ᵃ
  formula227 ∷ᵃ
  formula228 ∷ᵃ
  formula229 ∷ᵃ
  formula230 ∷ᵃ
  formula231 ∷ᵃ
  formula232 ∷ᵃ
  formula233 ∷ᵃ
  formula234 ∷ᵃ
  formula235 ∷ᵃ
  formula236 ∷ᵃ
  formula237 ∷ᵃ
  formula238 ∷ᵃ
  formula239 ∷ᵃ
  formula240 ∷ᵃ
  formula241 ∷ᵃ
  formula242 ∷ᵃ
  formula243 ∷ᵃ
  formula244 ∷ᵃ
  formula245 ∷ᵃ
  formula246 ∷ᵃ
  formula247 ∷ᵃ []ᵃ
active0 : ActiveRow (D.coord 0)
active0 = refl

active1 : ActiveRow (D.coord 1)
active1 = refl

active2 : ActiveRow (D.coord 2)
active2 = refl

active3 : ActiveRow (D.coord 3)
active3 = refl

active4 : ActiveRow (D.coord 4)
active4 = refl

active5 : ActiveRow (D.coord 5)
active5 = refl

active6 : ActiveRow (D.coord 6)
active6 = refl

active7 : ActiveRow (D.coord 7)
active7 = refl

active8 : ActiveRow (D.coord 8)
active8 = refl

active9 : ActiveRow (D.coord 9)
active9 = refl

active10 : ActiveRow (D.coord 10)
active10 = refl

active11 : ActiveRow (D.coord 11)
active11 = refl

active12 : ActiveRow (D.coord 12)
active12 = refl

active13 : ActiveRow (D.coord 13)
active13 = refl

active14 : ActiveRow (D.coord 14)
active14 = refl

active15 : ActiveRow (D.coord 15)
active15 = refl

active16 : ActiveRow (D.coord 16)
active16 = refl

active17 : ActiveRow (D.coord 17)
active17 = refl

active18 : ActiveRow (D.coord 18)
active18 = refl

active19 : ActiveRow (D.coord 19)
active19 = refl

active20 : ActiveRow (D.coord 20)
active20 = refl

active21 : ActiveRow (D.coord 21)
active21 = refl

active22 : ActiveRow (D.coord 22)
active22 = refl

active23 : ActiveRow (D.coord 23)
active23 = refl

active24 : ActiveRow (D.coord 24)
active24 = refl

active25 : ActiveRow (D.coord 25)
active25 = refl

active26 : ActiveRow (D.coord 26)
active26 = refl

active27 : ActiveRow (D.coord 27)
active27 = refl

active28 : ActiveRow (D.coord 28)
active28 = refl

active29 : ActiveRow (D.coord 29)
active29 = refl

active30 : ActiveRow (D.coord 30)
active30 = refl

active31 : ActiveRow (D.coord 31)
active31 = refl

active32 : ActiveRow (D.coord 32)
active32 = refl

active33 : ActiveRow (D.coord 33)
active33 = refl

active34 : ActiveRow (D.coord 34)
active34 = refl

active35 : ActiveRow (D.coord 35)
active35 = refl

active36 : ActiveRow (D.coord 36)
active36 = refl

active37 : ActiveRow (D.coord 37)
active37 = refl

active38 : ActiveRow (D.coord 38)
active38 = refl

active39 : ActiveRow (D.coord 39)
active39 = refl

active40 : ActiveRow (D.coord 40)
active40 = refl

active41 : ActiveRow (D.coord 41)
active41 = refl

active42 : ActiveRow (D.coord 42)
active42 = refl

active43 : ActiveRow (D.coord 43)
active43 = refl

active44 : ActiveRow (D.coord 44)
active44 = refl

active45 : ActiveRow (D.coord 45)
active45 = refl

active46 : ActiveRow (D.coord 46)
active46 = refl

active47 : ActiveRow (D.coord 47)
active47 = refl

active48 : ActiveRow (D.coord 48)
active48 = refl

active49 : ActiveRow (D.coord 49)
active49 = refl

active50 : ActiveRow (D.coord 50)
active50 = refl

active51 : ActiveRow (D.coord 51)
active51 = refl

active52 : ActiveRow (D.coord 52)
active52 = refl

active53 : ActiveRow (D.coord 53)
active53 = refl

active54 : ActiveRow (D.coord 54)
active54 = refl

active55 : ActiveRow (D.coord 55)
active55 = refl

active56 : ActiveRow (D.coord 56)
active56 = refl

active57 : ActiveRow (D.coord 57)
active57 = refl

active58 : ActiveRow (D.coord 58)
active58 = refl

active59 : ActiveRow (D.coord 59)
active59 = refl

active60 : ActiveRow (D.coord 60)
active60 = refl

active61 : ActiveRow (D.coord 61)
active61 = refl

active62 : ActiveRow (D.coord 62)
active62 = refl

active63 : ActiveRow (D.coord 63)
active63 = refl

active64 : ActiveRow (D.coord 64)
active64 = refl

active65 : ActiveRow (D.coord 65)
active65 = refl

active66 : ActiveRow (D.coord 66)
active66 = refl

active67 : ActiveRow (D.coord 67)
active67 = refl

active68 : ActiveRow (D.coord 68)
active68 = refl

active69 : ActiveRow (D.coord 69)
active69 = refl

active70 : ActiveRow (D.coord 70)
active70 = refl

active71 : ActiveRow (D.coord 71)
active71 = refl

active72 : ActiveRow (D.coord 72)
active72 = refl

active73 : ActiveRow (D.coord 73)
active73 = refl

active74 : ActiveRow (D.coord 74)
active74 = refl

active75 : ActiveRow (D.coord 75)
active75 = refl

active76 : ActiveRow (D.coord 76)
active76 = refl

active77 : ActiveRow (D.coord 77)
active77 = refl

active78 : ActiveRow (D.coord 78)
active78 = refl

active79 : ActiveRow (D.coord 79)
active79 = refl

active80 : ActiveRow (D.coord 80)
active80 = refl

active81 : ActiveRow (D.coord 81)
active81 = refl

active82 : ActiveRow (D.coord 82)
active82 = refl

active83 : ActiveRow (D.coord 83)
active83 = refl

active84 : ActiveRow (D.coord 84)
active84 = refl

active85 : ActiveRow (D.coord 85)
active85 = refl

active86 : ActiveRow (D.coord 86)
active86 = refl

active87 : ActiveRow (D.coord 87)
active87 = refl

active88 : ActiveRow (D.coord 88)
active88 = refl

active89 : ActiveRow (D.coord 89)
active89 = refl

active90 : ActiveRow (D.coord 90)
active90 = refl

active91 : ActiveRow (D.coord 91)
active91 = refl

active92 : ActiveRow (D.coord 92)
active92 = refl

active93 : ActiveRow (D.coord 93)
active93 = refl

active94 : ActiveRow (D.coord 94)
active94 = refl

active95 : ActiveRow (D.coord 95)
active95 = refl

active96 : ActiveRow (D.coord 96)
active96 = refl

active97 : ActiveRow (D.coord 97)
active97 = refl

active98 : ActiveRow (D.coord 98)
active98 = refl

active99 : ActiveRow (D.coord 99)
active99 = refl

active100 : ActiveRow (D.coord 100)
active100 = refl

active101 : ActiveRow (D.coord 101)
active101 = refl

active102 : ActiveRow (D.coord 102)
active102 = refl

active103 : ActiveRow (D.coord 103)
active103 = refl

active104 : ActiveRow (D.coord 104)
active104 = refl

active105 : ActiveRow (D.coord 105)
active105 = refl

active106 : ActiveRow (D.coord 106)
active106 = refl

active107 : ActiveRow (D.coord 107)
active107 = refl

active108 : ActiveRow (D.coord 108)
active108 = refl

active109 : ActiveRow (D.coord 109)
active109 = refl

active110 : ActiveRow (D.coord 110)
active110 = refl

active111 : ActiveRow (D.coord 111)
active111 = refl

active112 : ActiveRow (D.coord 112)
active112 = refl

active113 : ActiveRow (D.coord 113)
active113 = refl

active114 : ActiveRow (D.coord 114)
active114 = refl

active115 : ActiveRow (D.coord 115)
active115 = refl

active116 : ActiveRow (D.coord 116)
active116 = refl

active117 : ActiveRow (D.coord 117)
active117 = refl

active118 : ActiveRow (D.coord 118)
active118 = refl

active119 : ActiveRow (D.coord 119)
active119 = refl

active120 : ActiveRow (D.coord 120)
active120 = refl

active121 : ActiveRow (D.coord 121)
active121 = refl

active122 : ActiveRow (D.coord 122)
active122 = refl

active123 : ActiveRow (D.coord 123)
active123 = refl

active124 : ActiveRow (D.coord 124)
active124 = refl

active125 : ActiveRow (D.coord 125)
active125 = refl

active126 : ActiveRow (D.coord 126)
active126 = refl

active127 : ActiveRow (D.coord 127)
active127 = refl

active128 : ActiveRow (D.coord 128)
active128 = refl

active129 : ActiveRow (D.coord 129)
active129 = refl

active130 : ActiveRow (D.coord 130)
active130 = refl

active131 : ActiveRow (D.coord 131)
active131 = refl

active132 : ActiveRow (D.coord 132)
active132 = refl

active133 : ActiveRow (D.coord 133)
active133 = refl

active134 : ActiveRow (D.coord 134)
active134 = refl

active135 : ActiveRow (D.coord 135)
active135 = refl

active136 : ActiveRow (D.coord 136)
active136 = refl

active137 : ActiveRow (D.coord 137)
active137 = refl

active138 : ActiveRow (D.coord 138)
active138 = refl

active139 : ActiveRow (D.coord 139)
active139 = refl

active140 : ActiveRow (D.coord 140)
active140 = refl

active141 : ActiveRow (D.coord 141)
active141 = refl

active142 : ActiveRow (D.coord 142)
active142 = refl

active143 : ActiveRow (D.coord 143)
active143 = refl

active144 : ActiveRow (D.coord 144)
active144 = refl

active145 : ActiveRow (D.coord 145)
active145 = refl

active146 : ActiveRow (D.coord 146)
active146 = refl

active147 : ActiveRow (D.coord 147)
active147 = refl

active148 : ActiveRow (D.coord 148)
active148 = refl

active149 : ActiveRow (D.coord 149)
active149 = refl

active150 : ActiveRow (D.coord 150)
active150 = refl

active151 : ActiveRow (D.coord 151)
active151 = refl

active152 : ActiveRow (D.coord 152)
active152 = refl

active153 : ActiveRow (D.coord 153)
active153 = refl

active154 : ActiveRow (D.coord 154)
active154 = refl

active155 : ActiveRow (D.coord 155)
active155 = refl

active156 : ActiveRow (D.coord 156)
active156 = refl

active157 : ActiveRow (D.coord 157)
active157 = refl

active158 : ActiveRow (D.coord 158)
active158 = refl

active159 : ActiveRow (D.coord 159)
active159 = refl

active160 : ActiveRow (D.coord 160)
active160 = refl

active161 : ActiveRow (D.coord 161)
active161 = refl

active162 : ActiveRow (D.coord 162)
active162 = refl

active163 : ActiveRow (D.coord 163)
active163 = refl

active164 : ActiveRow (D.coord 164)
active164 = refl

active165 : ActiveRow (D.coord 165)
active165 = refl

active166 : ActiveRow (D.coord 166)
active166 = refl

active167 : ActiveRow (D.coord 167)
active167 = refl

active168 : ActiveRow (D.coord 168)
active168 = refl

active169 : ActiveRow (D.coord 169)
active169 = refl

active170 : ActiveRow (D.coord 170)
active170 = refl

active171 : ActiveRow (D.coord 171)
active171 = refl

active172 : ActiveRow (D.coord 172)
active172 = refl

active173 : ActiveRow (D.coord 173)
active173 = refl

active174 : ActiveRow (D.coord 174)
active174 = refl

active175 : ActiveRow (D.coord 175)
active175 = refl

active176 : ActiveRow (D.coord 176)
active176 = refl

active177 : ActiveRow (D.coord 177)
active177 = refl

active178 : ActiveRow (D.coord 178)
active178 = refl

active179 : ActiveRow (D.coord 179)
active179 = refl

active180 : ActiveRow (D.coord 180)
active180 = refl

active181 : ActiveRow (D.coord 181)
active181 = refl

active182 : ActiveRow (D.coord 182)
active182 = refl

active183 : ActiveRow (D.coord 183)
active183 = refl

active184 : ActiveRow (D.coord 184)
active184 = refl

active185 : ActiveRow (D.coord 185)
active185 = refl

active186 : ActiveRow (D.coord 186)
active186 = refl

active187 : ActiveRow (D.coord 187)
active187 = refl

active188 : ActiveRow (D.coord 188)
active188 = refl

active189 : ActiveRow (D.coord 189)
active189 = refl

active190 : ActiveRow (D.coord 190)
active190 = refl

active191 : ActiveRow (D.coord 191)
active191 = refl

active192 : ActiveRow (D.coord 192)
active192 = refl

active193 : ActiveRow (D.coord 193)
active193 = refl

active194 : ActiveRow (D.coord 194)
active194 = refl

active195 : ActiveRow (D.coord 195)
active195 = refl

active196 : ActiveRow (D.coord 196)
active196 = refl

active197 : ActiveRow (D.coord 197)
active197 = refl

active198 : ActiveRow (D.coord 198)
active198 = refl

active199 : ActiveRow (D.coord 199)
active199 = refl

active200 : ActiveRow (D.coord 200)
active200 = refl

active201 : ActiveRow (D.coord 201)
active201 = refl

active202 : ActiveRow (D.coord 202)
active202 = refl

active203 : ActiveRow (D.coord 203)
active203 = refl

active204 : ActiveRow (D.coord 204)
active204 = refl

active205 : ActiveRow (D.coord 205)
active205 = refl

active206 : ActiveRow (D.coord 206)
active206 = refl

active207 : ActiveRow (D.coord 207)
active207 = refl

active208 : ActiveRow (D.coord 208)
active208 = refl

active209 : ActiveRow (D.coord 209)
active209 = refl

active210 : ActiveRow (D.coord 210)
active210 = refl

active211 : ActiveRow (D.coord 211)
active211 = refl

active212 : ActiveRow (D.coord 212)
active212 = refl

active213 : ActiveRow (D.coord 213)
active213 = refl

active214 : ActiveRow (D.coord 214)
active214 = refl

active215 : ActiveRow (D.coord 215)
active215 = refl

active216 : ActiveRow (D.coord 216)
active216 = refl

active217 : ActiveRow (D.coord 217)
active217 = refl

active218 : ActiveRow (D.coord 218)
active218 = refl

active219 : ActiveRow (D.coord 219)
active219 = refl

active220 : ActiveRow (D.coord 220)
active220 = refl

active221 : ActiveRow (D.coord 221)
active221 = refl

active222 : ActiveRow (D.coord 222)
active222 = refl

active223 : ActiveRow (D.coord 223)
active223 = refl

active224 : ActiveRow (D.coord 224)
active224 = refl

active225 : ActiveRow (D.coord 225)
active225 = refl

active226 : ActiveRow (D.coord 226)
active226 = refl

active227 : ActiveRow (D.coord 227)
active227 = refl

active228 : ActiveRow (D.coord 228)
active228 = refl

active229 : ActiveRow (D.coord 229)
active229 = refl

active230 : ActiveRow (D.coord 230)
active230 = refl

active231 : ActiveRow (D.coord 231)
active231 = refl

active232 : ActiveRow (D.coord 232)
active232 = refl

active233 : ActiveRow (D.coord 233)
active233 = refl

active234 : ActiveRow (D.coord 234)
active234 = refl

active235 : ActiveRow (D.coord 235)
active235 = refl

active236 : ActiveRow (D.coord 236)
active236 = refl

active237 : ActiveRow (D.coord 237)
active237 = refl

active238 : ActiveRow (D.coord 238)
active238 = refl

active239 : ActiveRow (D.coord 239)
active239 = refl

active240 : ActiveRow (D.coord 240)
active240 = refl

active241 : ActiveRow (D.coord 241)
active241 = refl

active242 : ActiveRow (D.coord 242)
active242 = refl

active243 : ActiveRow (D.coord 243)
active243 = refl

active244 : ActiveRow (D.coord 244)
active244 = refl

active245 : ActiveRow (D.coord 245)
active245 = refl

active246 : ActiveRow (D.coord 246)
active246 = refl

active247 : ActiveRow (D.coord 247)
active247 = refl

activeRows : AllP ActiveRow coordinates
activeRows =
  active0 ∷ᵃ
  active1 ∷ᵃ
  active2 ∷ᵃ
  active3 ∷ᵃ
  active4 ∷ᵃ
  active5 ∷ᵃ
  active6 ∷ᵃ
  active7 ∷ᵃ
  active8 ∷ᵃ
  active9 ∷ᵃ
  active10 ∷ᵃ
  active11 ∷ᵃ
  active12 ∷ᵃ
  active13 ∷ᵃ
  active14 ∷ᵃ
  active15 ∷ᵃ
  active16 ∷ᵃ
  active17 ∷ᵃ
  active18 ∷ᵃ
  active19 ∷ᵃ
  active20 ∷ᵃ
  active21 ∷ᵃ
  active22 ∷ᵃ
  active23 ∷ᵃ
  active24 ∷ᵃ
  active25 ∷ᵃ
  active26 ∷ᵃ
  active27 ∷ᵃ
  active28 ∷ᵃ
  active29 ∷ᵃ
  active30 ∷ᵃ
  active31 ∷ᵃ
  active32 ∷ᵃ
  active33 ∷ᵃ
  active34 ∷ᵃ
  active35 ∷ᵃ
  active36 ∷ᵃ
  active37 ∷ᵃ
  active38 ∷ᵃ
  active39 ∷ᵃ
  active40 ∷ᵃ
  active41 ∷ᵃ
  active42 ∷ᵃ
  active43 ∷ᵃ
  active44 ∷ᵃ
  active45 ∷ᵃ
  active46 ∷ᵃ
  active47 ∷ᵃ
  active48 ∷ᵃ
  active49 ∷ᵃ
  active50 ∷ᵃ
  active51 ∷ᵃ
  active52 ∷ᵃ
  active53 ∷ᵃ
  active54 ∷ᵃ
  active55 ∷ᵃ
  active56 ∷ᵃ
  active57 ∷ᵃ
  active58 ∷ᵃ
  active59 ∷ᵃ
  active60 ∷ᵃ
  active61 ∷ᵃ
  active62 ∷ᵃ
  active63 ∷ᵃ
  active64 ∷ᵃ
  active65 ∷ᵃ
  active66 ∷ᵃ
  active67 ∷ᵃ
  active68 ∷ᵃ
  active69 ∷ᵃ
  active70 ∷ᵃ
  active71 ∷ᵃ
  active72 ∷ᵃ
  active73 ∷ᵃ
  active74 ∷ᵃ
  active75 ∷ᵃ
  active76 ∷ᵃ
  active77 ∷ᵃ
  active78 ∷ᵃ
  active79 ∷ᵃ
  active80 ∷ᵃ
  active81 ∷ᵃ
  active82 ∷ᵃ
  active83 ∷ᵃ
  active84 ∷ᵃ
  active85 ∷ᵃ
  active86 ∷ᵃ
  active87 ∷ᵃ
  active88 ∷ᵃ
  active89 ∷ᵃ
  active90 ∷ᵃ
  active91 ∷ᵃ
  active92 ∷ᵃ
  active93 ∷ᵃ
  active94 ∷ᵃ
  active95 ∷ᵃ
  active96 ∷ᵃ
  active97 ∷ᵃ
  active98 ∷ᵃ
  active99 ∷ᵃ
  active100 ∷ᵃ
  active101 ∷ᵃ
  active102 ∷ᵃ
  active103 ∷ᵃ
  active104 ∷ᵃ
  active105 ∷ᵃ
  active106 ∷ᵃ
  active107 ∷ᵃ
  active108 ∷ᵃ
  active109 ∷ᵃ
  active110 ∷ᵃ
  active111 ∷ᵃ
  active112 ∷ᵃ
  active113 ∷ᵃ
  active114 ∷ᵃ
  active115 ∷ᵃ
  active116 ∷ᵃ
  active117 ∷ᵃ
  active118 ∷ᵃ
  active119 ∷ᵃ
  active120 ∷ᵃ
  active121 ∷ᵃ
  active122 ∷ᵃ
  active123 ∷ᵃ
  active124 ∷ᵃ
  active125 ∷ᵃ
  active126 ∷ᵃ
  active127 ∷ᵃ
  active128 ∷ᵃ
  active129 ∷ᵃ
  active130 ∷ᵃ
  active131 ∷ᵃ
  active132 ∷ᵃ
  active133 ∷ᵃ
  active134 ∷ᵃ
  active135 ∷ᵃ
  active136 ∷ᵃ
  active137 ∷ᵃ
  active138 ∷ᵃ
  active139 ∷ᵃ
  active140 ∷ᵃ
  active141 ∷ᵃ
  active142 ∷ᵃ
  active143 ∷ᵃ
  active144 ∷ᵃ
  active145 ∷ᵃ
  active146 ∷ᵃ
  active147 ∷ᵃ
  active148 ∷ᵃ
  active149 ∷ᵃ
  active150 ∷ᵃ
  active151 ∷ᵃ
  active152 ∷ᵃ
  active153 ∷ᵃ
  active154 ∷ᵃ
  active155 ∷ᵃ
  active156 ∷ᵃ
  active157 ∷ᵃ
  active158 ∷ᵃ
  active159 ∷ᵃ
  active160 ∷ᵃ
  active161 ∷ᵃ
  active162 ∷ᵃ
  active163 ∷ᵃ
  active164 ∷ᵃ
  active165 ∷ᵃ
  active166 ∷ᵃ
  active167 ∷ᵃ
  active168 ∷ᵃ
  active169 ∷ᵃ
  active170 ∷ᵃ
  active171 ∷ᵃ
  active172 ∷ᵃ
  active173 ∷ᵃ
  active174 ∷ᵃ
  active175 ∷ᵃ
  active176 ∷ᵃ
  active177 ∷ᵃ
  active178 ∷ᵃ
  active179 ∷ᵃ
  active180 ∷ᵃ
  active181 ∷ᵃ
  active182 ∷ᵃ
  active183 ∷ᵃ
  active184 ∷ᵃ
  active185 ∷ᵃ
  active186 ∷ᵃ
  active187 ∷ᵃ
  active188 ∷ᵃ
  active189 ∷ᵃ
  active190 ∷ᵃ
  active191 ∷ᵃ
  active192 ∷ᵃ
  active193 ∷ᵃ
  active194 ∷ᵃ
  active195 ∷ᵃ
  active196 ∷ᵃ
  active197 ∷ᵃ
  active198 ∷ᵃ
  active199 ∷ᵃ
  active200 ∷ᵃ
  active201 ∷ᵃ
  active202 ∷ᵃ
  active203 ∷ᵃ
  active204 ∷ᵃ
  active205 ∷ᵃ
  active206 ∷ᵃ
  active207 ∷ᵃ
  active208 ∷ᵃ
  active209 ∷ᵃ
  active210 ∷ᵃ
  active211 ∷ᵃ
  active212 ∷ᵃ
  active213 ∷ᵃ
  active214 ∷ᵃ
  active215 ∷ᵃ
  active216 ∷ᵃ
  active217 ∷ᵃ
  active218 ∷ᵃ
  active219 ∷ᵃ
  active220 ∷ᵃ
  active221 ∷ᵃ
  active222 ∷ᵃ
  active223 ∷ᵃ
  active224 ∷ᵃ
  active225 ∷ᵃ
  active226 ∷ᵃ
  active227 ∷ᵃ
  active228 ∷ᵃ
  active229 ∷ᵃ
  active230 ∷ᵃ
  active231 ∷ᵃ
  active232 ∷ᵃ
  active233 ∷ᵃ
  active234 ∷ᵃ
  active235 ∷ᵃ
  active236 ∷ᵃ
  active237 ∷ᵃ
  active238 ∷ᵃ
  active239 ∷ᵃ
  active240 ∷ᵃ
  active241 ∷ᵃ
  active242 ∷ᵃ
  active243 ∷ᵃ
  active244 ∷ᵃ
  active245 ∷ᵃ
  active246 ∷ᵃ
  active247 ∷ᵃ []ᵃ

formula : (i j : Coordinate) → F.basisBracket i j ≡ D.fast i j
formula i j = mapEqAt (F.basisBracket i) (D.fast i)
  (allGet formulaRows (complete i)) (complete j)

activeMember : (i m : Coordinate) → nonEmpty (D.fast i m) ≡ true →
  Member i (D.active m)
activeMember i m h = subst (Member i)
  (sym (allGet activeRows (complete m)))
  (keepMember (λ x → nonEmpty (D.fast x m)) (complete i) h)

scaleSparse : ℤ → Sparse → Sparse
scaleSparse s [] = []
scaleSparse s ((i , c) ∷ xs) = (i , s * c) ∷ scaleSparse s xs

nested : Coordinate → Sparse → Sparse
nested i [] = []
nested i ((m , c) ∷ xs) = scaleSparse c (D.fast i m) ++ nested i xs

jacobi : Coordinate → Coordinate → Coordinate → Sparse
jacobi i j k = nested i (D.fast j k) ++
  (nested j (D.fast k i) ++ nested k (D.fast i j))

isZero : ℤ → Bool
isZero x with Z._≟_ x (+ 0)
... | yes p = true
... | no p = false

isZeroSound : (x : ℤ) → isZero x ≡ true → x ≡ + 0
isZeroSound x h with Z._≟_ x (+ 0)
... | yes p = p
... | no p = ⊥-elim (impossible h)
  where
  impossible : false ≡ true → ⊥
  impossible ()

checkZero : Sparse → Bool
checkZero xs = all (λ t → isZero (coefficient xs (proj₁ t))) xs

-- The checker examines only paths i -> m <- (j,k) with both bracket
-- supports nonempty. Cyclic rotations cover all three nested terms.
checkPath : Coordinate → Bool
checkPath j = all (λ k →
  all (λ t → all (λ i → checkZero (jacobi i j k)) (D.active (proj₁ t)))
    (D.fast j k)) coordinates

PathRow : Coordinate → Set
PathRow j = checkPath j ≡ true

path0 : PathRow (D.coord 0)
path0 = refl

path1 : PathRow (D.coord 1)
path1 = refl

path2 : PathRow (D.coord 2)
path2 = refl

path3 : PathRow (D.coord 3)
path3 = refl

path4 : PathRow (D.coord 4)
path4 = refl

path5 : PathRow (D.coord 5)
path5 = refl

path6 : PathRow (D.coord 6)
path6 = refl

path7 : PathRow (D.coord 7)
path7 = refl

path8 : PathRow (D.coord 8)
path8 = refl

path9 : PathRow (D.coord 9)
path9 = refl

path10 : PathRow (D.coord 10)
path10 = refl

path11 : PathRow (D.coord 11)
path11 = refl

path12 : PathRow (D.coord 12)
path12 = refl

path13 : PathRow (D.coord 13)
path13 = refl

path14 : PathRow (D.coord 14)
path14 = refl

path15 : PathRow (D.coord 15)
path15 = refl

path16 : PathRow (D.coord 16)
path16 = refl

path17 : PathRow (D.coord 17)
path17 = refl

path18 : PathRow (D.coord 18)
path18 = refl

path19 : PathRow (D.coord 19)
path19 = refl

path20 : PathRow (D.coord 20)
path20 = refl

path21 : PathRow (D.coord 21)
path21 = refl

path22 : PathRow (D.coord 22)
path22 = refl

path23 : PathRow (D.coord 23)
path23 = refl

path24 : PathRow (D.coord 24)
path24 = refl

path25 : PathRow (D.coord 25)
path25 = refl

path26 : PathRow (D.coord 26)
path26 = refl

path27 : PathRow (D.coord 27)
path27 = refl

path28 : PathRow (D.coord 28)
path28 = refl

path29 : PathRow (D.coord 29)
path29 = refl

path30 : PathRow (D.coord 30)
path30 = refl

path31 : PathRow (D.coord 31)
path31 = refl

path32 : PathRow (D.coord 32)
path32 = refl

path33 : PathRow (D.coord 33)
path33 = refl

path34 : PathRow (D.coord 34)
path34 = refl

path35 : PathRow (D.coord 35)
path35 = refl

path36 : PathRow (D.coord 36)
path36 = refl

path37 : PathRow (D.coord 37)
path37 = refl

path38 : PathRow (D.coord 38)
path38 = refl

path39 : PathRow (D.coord 39)
path39 = refl

path40 : PathRow (D.coord 40)
path40 = refl

path41 : PathRow (D.coord 41)
path41 = refl

path42 : PathRow (D.coord 42)
path42 = refl

path43 : PathRow (D.coord 43)
path43 = refl

path44 : PathRow (D.coord 44)
path44 = refl

path45 : PathRow (D.coord 45)
path45 = refl

path46 : PathRow (D.coord 46)
path46 = refl

path47 : PathRow (D.coord 47)
path47 = refl

path48 : PathRow (D.coord 48)
path48 = refl

path49 : PathRow (D.coord 49)
path49 = refl

path50 : PathRow (D.coord 50)
path50 = refl

path51 : PathRow (D.coord 51)
path51 = refl

path52 : PathRow (D.coord 52)
path52 = refl

path53 : PathRow (D.coord 53)
path53 = refl

path54 : PathRow (D.coord 54)
path54 = refl

path55 : PathRow (D.coord 55)
path55 = refl

path56 : PathRow (D.coord 56)
path56 = refl

path57 : PathRow (D.coord 57)
path57 = refl

path58 : PathRow (D.coord 58)
path58 = refl

path59 : PathRow (D.coord 59)
path59 = refl

path60 : PathRow (D.coord 60)
path60 = refl

path61 : PathRow (D.coord 61)
path61 = refl

path62 : PathRow (D.coord 62)
path62 = refl

path63 : PathRow (D.coord 63)
path63 = refl

path64 : PathRow (D.coord 64)
path64 = refl

path65 : PathRow (D.coord 65)
path65 = refl

path66 : PathRow (D.coord 66)
path66 = refl

path67 : PathRow (D.coord 67)
path67 = refl

path68 : PathRow (D.coord 68)
path68 = refl

path69 : PathRow (D.coord 69)
path69 = refl

path70 : PathRow (D.coord 70)
path70 = refl

path71 : PathRow (D.coord 71)
path71 = refl

path72 : PathRow (D.coord 72)
path72 = refl

path73 : PathRow (D.coord 73)
path73 = refl

path74 : PathRow (D.coord 74)
path74 = refl

path75 : PathRow (D.coord 75)
path75 = refl

path76 : PathRow (D.coord 76)
path76 = refl

path77 : PathRow (D.coord 77)
path77 = refl

path78 : PathRow (D.coord 78)
path78 = refl

path79 : PathRow (D.coord 79)
path79 = refl

path80 : PathRow (D.coord 80)
path80 = refl

path81 : PathRow (D.coord 81)
path81 = refl

path82 : PathRow (D.coord 82)
path82 = refl

path83 : PathRow (D.coord 83)
path83 = refl

path84 : PathRow (D.coord 84)
path84 = refl

path85 : PathRow (D.coord 85)
path85 = refl

path86 : PathRow (D.coord 86)
path86 = refl

path87 : PathRow (D.coord 87)
path87 = refl

path88 : PathRow (D.coord 88)
path88 = refl

path89 : PathRow (D.coord 89)
path89 = refl

path90 : PathRow (D.coord 90)
path90 = refl

path91 : PathRow (D.coord 91)
path91 = refl

path92 : PathRow (D.coord 92)
path92 = refl

path93 : PathRow (D.coord 93)
path93 = refl

path94 : PathRow (D.coord 94)
path94 = refl

path95 : PathRow (D.coord 95)
path95 = refl

path96 : PathRow (D.coord 96)
path96 = refl

path97 : PathRow (D.coord 97)
path97 = refl

path98 : PathRow (D.coord 98)
path98 = refl

path99 : PathRow (D.coord 99)
path99 = refl

path100 : PathRow (D.coord 100)
path100 = refl

path101 : PathRow (D.coord 101)
path101 = refl

path102 : PathRow (D.coord 102)
path102 = refl

path103 : PathRow (D.coord 103)
path103 = refl

path104 : PathRow (D.coord 104)
path104 = refl

path105 : PathRow (D.coord 105)
path105 = refl

path106 : PathRow (D.coord 106)
path106 = refl

path107 : PathRow (D.coord 107)
path107 = refl

path108 : PathRow (D.coord 108)
path108 = refl

path109 : PathRow (D.coord 109)
path109 = refl

path110 : PathRow (D.coord 110)
path110 = refl

path111 : PathRow (D.coord 111)
path111 = refl

path112 : PathRow (D.coord 112)
path112 = refl

path113 : PathRow (D.coord 113)
path113 = refl

path114 : PathRow (D.coord 114)
path114 = refl

path115 : PathRow (D.coord 115)
path115 = refl

path116 : PathRow (D.coord 116)
path116 = refl

path117 : PathRow (D.coord 117)
path117 = refl

path118 : PathRow (D.coord 118)
path118 = refl

path119 : PathRow (D.coord 119)
path119 = refl

path120 : PathRow (D.coord 120)
path120 = refl

path121 : PathRow (D.coord 121)
path121 = refl

path122 : PathRow (D.coord 122)
path122 = refl

path123 : PathRow (D.coord 123)
path123 = refl

path124 : PathRow (D.coord 124)
path124 = refl

path125 : PathRow (D.coord 125)
path125 = refl

path126 : PathRow (D.coord 126)
path126 = refl

path127 : PathRow (D.coord 127)
path127 = refl

path128 : PathRow (D.coord 128)
path128 = refl

path129 : PathRow (D.coord 129)
path129 = refl

path130 : PathRow (D.coord 130)
path130 = refl

path131 : PathRow (D.coord 131)
path131 = refl

path132 : PathRow (D.coord 132)
path132 = refl

path133 : PathRow (D.coord 133)
path133 = refl

path134 : PathRow (D.coord 134)
path134 = refl

path135 : PathRow (D.coord 135)
path135 = refl

path136 : PathRow (D.coord 136)
path136 = refl

path137 : PathRow (D.coord 137)
path137 = refl

path138 : PathRow (D.coord 138)
path138 = refl

path139 : PathRow (D.coord 139)
path139 = refl

path140 : PathRow (D.coord 140)
path140 = refl

path141 : PathRow (D.coord 141)
path141 = refl

path142 : PathRow (D.coord 142)
path142 = refl

path143 : PathRow (D.coord 143)
path143 = refl

path144 : PathRow (D.coord 144)
path144 = refl

path145 : PathRow (D.coord 145)
path145 = refl

path146 : PathRow (D.coord 146)
path146 = refl

path147 : PathRow (D.coord 147)
path147 = refl

path148 : PathRow (D.coord 148)
path148 = refl

path149 : PathRow (D.coord 149)
path149 = refl

path150 : PathRow (D.coord 150)
path150 = refl

path151 : PathRow (D.coord 151)
path151 = refl

path152 : PathRow (D.coord 152)
path152 = refl

path153 : PathRow (D.coord 153)
path153 = refl

path154 : PathRow (D.coord 154)
path154 = refl

path155 : PathRow (D.coord 155)
path155 = refl

path156 : PathRow (D.coord 156)
path156 = refl

path157 : PathRow (D.coord 157)
path157 = refl

path158 : PathRow (D.coord 158)
path158 = refl

path159 : PathRow (D.coord 159)
path159 = refl

path160 : PathRow (D.coord 160)
path160 = refl

path161 : PathRow (D.coord 161)
path161 = refl

path162 : PathRow (D.coord 162)
path162 = refl

path163 : PathRow (D.coord 163)
path163 = refl

path164 : PathRow (D.coord 164)
path164 = refl

path165 : PathRow (D.coord 165)
path165 = refl

path166 : PathRow (D.coord 166)
path166 = refl

path167 : PathRow (D.coord 167)
path167 = refl

path168 : PathRow (D.coord 168)
path168 = refl

path169 : PathRow (D.coord 169)
path169 = refl

path170 : PathRow (D.coord 170)
path170 = refl

path171 : PathRow (D.coord 171)
path171 = refl

path172 : PathRow (D.coord 172)
path172 = refl

path173 : PathRow (D.coord 173)
path173 = refl

path174 : PathRow (D.coord 174)
path174 = refl

path175 : PathRow (D.coord 175)
path175 = refl

path176 : PathRow (D.coord 176)
path176 = refl

path177 : PathRow (D.coord 177)
path177 = refl

path178 : PathRow (D.coord 178)
path178 = refl

path179 : PathRow (D.coord 179)
path179 = refl

path180 : PathRow (D.coord 180)
path180 = refl

path181 : PathRow (D.coord 181)
path181 = refl

path182 : PathRow (D.coord 182)
path182 = refl

path183 : PathRow (D.coord 183)
path183 = refl

path184 : PathRow (D.coord 184)
path184 = refl

path185 : PathRow (D.coord 185)
path185 = refl

path186 : PathRow (D.coord 186)
path186 = refl

path187 : PathRow (D.coord 187)
path187 = refl

path188 : PathRow (D.coord 188)
path188 = refl

path189 : PathRow (D.coord 189)
path189 = refl

path190 : PathRow (D.coord 190)
path190 = refl

path191 : PathRow (D.coord 191)
path191 = refl

path192 : PathRow (D.coord 192)
path192 = refl

path193 : PathRow (D.coord 193)
path193 = refl

path194 : PathRow (D.coord 194)
path194 = refl

path195 : PathRow (D.coord 195)
path195 = refl

path196 : PathRow (D.coord 196)
path196 = refl

path197 : PathRow (D.coord 197)
path197 = refl

path198 : PathRow (D.coord 198)
path198 = refl

path199 : PathRow (D.coord 199)
path199 = refl

path200 : PathRow (D.coord 200)
path200 = refl

path201 : PathRow (D.coord 201)
path201 = refl

path202 : PathRow (D.coord 202)
path202 = refl

path203 : PathRow (D.coord 203)
path203 = refl

path204 : PathRow (D.coord 204)
path204 = refl

path205 : PathRow (D.coord 205)
path205 = refl

path206 : PathRow (D.coord 206)
path206 = refl

path207 : PathRow (D.coord 207)
path207 = refl

path208 : PathRow (D.coord 208)
path208 = refl

path209 : PathRow (D.coord 209)
path209 = refl

path210 : PathRow (D.coord 210)
path210 = refl

path211 : PathRow (D.coord 211)
path211 = refl

path212 : PathRow (D.coord 212)
path212 = refl

path213 : PathRow (D.coord 213)
path213 = refl

path214 : PathRow (D.coord 214)
path214 = refl

path215 : PathRow (D.coord 215)
path215 = refl

path216 : PathRow (D.coord 216)
path216 = refl

path217 : PathRow (D.coord 217)
path217 = refl

path218 : PathRow (D.coord 218)
path218 = refl

path219 : PathRow (D.coord 219)
path219 = refl

path220 : PathRow (D.coord 220)
path220 = refl

path221 : PathRow (D.coord 221)
path221 = refl

path222 : PathRow (D.coord 222)
path222 = refl

path223 : PathRow (D.coord 223)
path223 = refl

path224 : PathRow (D.coord 224)
path224 = refl

path225 : PathRow (D.coord 225)
path225 = refl

path226 : PathRow (D.coord 226)
path226 = refl

path227 : PathRow (D.coord 227)
path227 = refl

path228 : PathRow (D.coord 228)
path228 = refl

path229 : PathRow (D.coord 229)
path229 = refl

path230 : PathRow (D.coord 230)
path230 = refl

path231 : PathRow (D.coord 231)
path231 = refl

path232 : PathRow (D.coord 232)
path232 = refl

path233 : PathRow (D.coord 233)
path233 = refl

path234 : PathRow (D.coord 234)
path234 = refl

path235 : PathRow (D.coord 235)
path235 = refl

path236 : PathRow (D.coord 236)
path236 = refl

path237 : PathRow (D.coord 237)
path237 = refl

path238 : PathRow (D.coord 238)
path238 = refl

path239 : PathRow (D.coord 239)
path239 = refl

path240 : PathRow (D.coord 240)
path240 = refl

path241 : PathRow (D.coord 241)
path241 = refl

path242 : PathRow (D.coord 242)
path242 = refl

path243 : PathRow (D.coord 243)
path243 = refl

path244 : PathRow (D.coord 244)
path244 = refl

path245 : PathRow (D.coord 245)
path245 = refl

path246 : PathRow (D.coord 246)
path246 = refl

path247 : PathRow (D.coord 247)
path247 = refl

pathRows : AllP PathRow coordinates
pathRows =
  path0 ∷ᵃ
  path1 ∷ᵃ
  path2 ∷ᵃ
  path3 ∷ᵃ
  path4 ∷ᵃ
  path5 ∷ᵃ
  path6 ∷ᵃ
  path7 ∷ᵃ
  path8 ∷ᵃ
  path9 ∷ᵃ
  path10 ∷ᵃ
  path11 ∷ᵃ
  path12 ∷ᵃ
  path13 ∷ᵃ
  path14 ∷ᵃ
  path15 ∷ᵃ
  path16 ∷ᵃ
  path17 ∷ᵃ
  path18 ∷ᵃ
  path19 ∷ᵃ
  path20 ∷ᵃ
  path21 ∷ᵃ
  path22 ∷ᵃ
  path23 ∷ᵃ
  path24 ∷ᵃ
  path25 ∷ᵃ
  path26 ∷ᵃ
  path27 ∷ᵃ
  path28 ∷ᵃ
  path29 ∷ᵃ
  path30 ∷ᵃ
  path31 ∷ᵃ
  path32 ∷ᵃ
  path33 ∷ᵃ
  path34 ∷ᵃ
  path35 ∷ᵃ
  path36 ∷ᵃ
  path37 ∷ᵃ
  path38 ∷ᵃ
  path39 ∷ᵃ
  path40 ∷ᵃ
  path41 ∷ᵃ
  path42 ∷ᵃ
  path43 ∷ᵃ
  path44 ∷ᵃ
  path45 ∷ᵃ
  path46 ∷ᵃ
  path47 ∷ᵃ
  path48 ∷ᵃ
  path49 ∷ᵃ
  path50 ∷ᵃ
  path51 ∷ᵃ
  path52 ∷ᵃ
  path53 ∷ᵃ
  path54 ∷ᵃ
  path55 ∷ᵃ
  path56 ∷ᵃ
  path57 ∷ᵃ
  path58 ∷ᵃ
  path59 ∷ᵃ
  path60 ∷ᵃ
  path61 ∷ᵃ
  path62 ∷ᵃ
  path63 ∷ᵃ
  path64 ∷ᵃ
  path65 ∷ᵃ
  path66 ∷ᵃ
  path67 ∷ᵃ
  path68 ∷ᵃ
  path69 ∷ᵃ
  path70 ∷ᵃ
  path71 ∷ᵃ
  path72 ∷ᵃ
  path73 ∷ᵃ
  path74 ∷ᵃ
  path75 ∷ᵃ
  path76 ∷ᵃ
  path77 ∷ᵃ
  path78 ∷ᵃ
  path79 ∷ᵃ
  path80 ∷ᵃ
  path81 ∷ᵃ
  path82 ∷ᵃ
  path83 ∷ᵃ
  path84 ∷ᵃ
  path85 ∷ᵃ
  path86 ∷ᵃ
  path87 ∷ᵃ
  path88 ∷ᵃ
  path89 ∷ᵃ
  path90 ∷ᵃ
  path91 ∷ᵃ
  path92 ∷ᵃ
  path93 ∷ᵃ
  path94 ∷ᵃ
  path95 ∷ᵃ
  path96 ∷ᵃ
  path97 ∷ᵃ
  path98 ∷ᵃ
  path99 ∷ᵃ
  path100 ∷ᵃ
  path101 ∷ᵃ
  path102 ∷ᵃ
  path103 ∷ᵃ
  path104 ∷ᵃ
  path105 ∷ᵃ
  path106 ∷ᵃ
  path107 ∷ᵃ
  path108 ∷ᵃ
  path109 ∷ᵃ
  path110 ∷ᵃ
  path111 ∷ᵃ
  path112 ∷ᵃ
  path113 ∷ᵃ
  path114 ∷ᵃ
  path115 ∷ᵃ
  path116 ∷ᵃ
  path117 ∷ᵃ
  path118 ∷ᵃ
  path119 ∷ᵃ
  path120 ∷ᵃ
  path121 ∷ᵃ
  path122 ∷ᵃ
  path123 ∷ᵃ
  path124 ∷ᵃ
  path125 ∷ᵃ
  path126 ∷ᵃ
  path127 ∷ᵃ
  path128 ∷ᵃ
  path129 ∷ᵃ
  path130 ∷ᵃ
  path131 ∷ᵃ
  path132 ∷ᵃ
  path133 ∷ᵃ
  path134 ∷ᵃ
  path135 ∷ᵃ
  path136 ∷ᵃ
  path137 ∷ᵃ
  path138 ∷ᵃ
  path139 ∷ᵃ
  path140 ∷ᵃ
  path141 ∷ᵃ
  path142 ∷ᵃ
  path143 ∷ᵃ
  path144 ∷ᵃ
  path145 ∷ᵃ
  path146 ∷ᵃ
  path147 ∷ᵃ
  path148 ∷ᵃ
  path149 ∷ᵃ
  path150 ∷ᵃ
  path151 ∷ᵃ
  path152 ∷ᵃ
  path153 ∷ᵃ
  path154 ∷ᵃ
  path155 ∷ᵃ
  path156 ∷ᵃ
  path157 ∷ᵃ
  path158 ∷ᵃ
  path159 ∷ᵃ
  path160 ∷ᵃ
  path161 ∷ᵃ
  path162 ∷ᵃ
  path163 ∷ᵃ
  path164 ∷ᵃ
  path165 ∷ᵃ
  path166 ∷ᵃ
  path167 ∷ᵃ
  path168 ∷ᵃ
  path169 ∷ᵃ
  path170 ∷ᵃ
  path171 ∷ᵃ
  path172 ∷ᵃ
  path173 ∷ᵃ
  path174 ∷ᵃ
  path175 ∷ᵃ
  path176 ∷ᵃ
  path177 ∷ᵃ
  path178 ∷ᵃ
  path179 ∷ᵃ
  path180 ∷ᵃ
  path181 ∷ᵃ
  path182 ∷ᵃ
  path183 ∷ᵃ
  path184 ∷ᵃ
  path185 ∷ᵃ
  path186 ∷ᵃ
  path187 ∷ᵃ
  path188 ∷ᵃ
  path189 ∷ᵃ
  path190 ∷ᵃ
  path191 ∷ᵃ
  path192 ∷ᵃ
  path193 ∷ᵃ
  path194 ∷ᵃ
  path195 ∷ᵃ
  path196 ∷ᵃ
  path197 ∷ᵃ
  path198 ∷ᵃ
  path199 ∷ᵃ
  path200 ∷ᵃ
  path201 ∷ᵃ
  path202 ∷ᵃ
  path203 ∷ᵃ
  path204 ∷ᵃ
  path205 ∷ᵃ
  path206 ∷ᵃ
  path207 ∷ᵃ
  path208 ∷ᵃ
  path209 ∷ᵃ
  path210 ∷ᵃ
  path211 ∷ᵃ
  path212 ∷ᵃ
  path213 ∷ᵃ
  path214 ∷ᵃ
  path215 ∷ᵃ
  path216 ∷ᵃ
  path217 ∷ᵃ
  path218 ∷ᵃ
  path219 ∷ᵃ
  path220 ∷ᵃ
  path221 ∷ᵃ
  path222 ∷ᵃ
  path223 ∷ᵃ
  path224 ∷ᵃ
  path225 ∷ᵃ
  path226 ∷ᵃ
  path227 ∷ᵃ
  path228 ∷ᵃ
  path229 ∷ᵃ
  path230 ∷ᵃ
  path231 ∷ᵃ
  path232 ∷ᵃ
  path233 ∷ᵃ
  path234 ∷ᵃ
  path235 ∷ᵃ
  path236 ∷ᵃ
  path237 ∷ᵃ
  path238 ∷ᵃ
  path239 ∷ᵃ
  path240 ∷ᵃ
  path241 ∷ᵃ
  path242 ∷ᵃ
  path243 ∷ᵃ
  path244 ∷ᵃ
  path245 ∷ᵃ
  path246 ∷ᵃ
  path247 ∷ᵃ []ᵃ

pathSound : (i j k : Coordinate) (t : Term) →
  Member t (D.fast j k) → nonEmpty (D.fast i (proj₁ t)) ≡ true →
  checkZero (jacobi i j k) ≡ true
pathSound i j k t p h =
  allSound (λ x → checkZero (jacobi x j k))
    (allSound (λ q → all (λ x → checkZero (jacobi x j k)) (D.active (proj₁ q)))
      (allSound (λ y → all (λ q → all (λ x → checkZero (jacobi x j y))
        (D.active (proj₁ q))) (D.fast j y))
        (allGet pathRows (complete j)) (complete k)) p)
    (activeMember i (proj₁ t) h)

natSelf : (n : Nat) → (n == n) ≡ true
natSelf zero = refl
natSelf (suc n) = natSelf n

natEq : (m n : Nat) → (m == n) ≡ true → m ≡ n
natEq zero zero p = refl
natEq zero (suc n) ()
natEq (suc m) zero ()
natEq (suc m) (suc n) p = cong suc (natEq m n p)

select : Bool → ℤ → ℤ
select true c = c
select false c = + 0

contributionSelect : (k : Coordinate) (t : Term) →
  F.contribution k t ≡ select (code k == code (proj₁ t)) (proj₂ t)
contributionSelect k (j , c) with code k == code j
... | true = refl
... | false = refl

sameCode : (xs : Sparse) (k l : Coordinate) → code k ≡ code l →
  coefficient xs k ≡ coefficient xs l
sameCode [] k l p = refl
sameCode (t ∷ xs) k l p = cong₂ _+_
  (trans (contributionSelect k t)
    (trans (cong (λ n → select (n == code (proj₁ t)) (proj₂ t)) p)
      (sym (contributionSelect l t))))
  (sameCode xs k l p)

data Match (k : Coordinate) : Sparse → Set where
  hit : ∀ {j c xs} → code k ≡ code j → Match k ((j , c) ∷ xs)
  skip : ∀ {t xs} → Match k xs → Match k (t ∷ xs)

matchOrZero : (xs : Sparse) (k : Coordinate) →
  Match k xs ⊎ (coefficient xs k ≡ + 0)
matchOrZero [] k = inj₂ refl
matchOrZero ((j , c) ∷ xs) k with code k == code j in e
... | true = inj₁ (hit (natEq (code k) (code j) e))
... | false with matchOrZero xs k
...   | inj₁ h = inj₁ (skip h)
...   | inj₂ h = inj₂ (trans
  (cong₂ _+_ (trans (contributionSelect k (j , c))
    (cong (λ b → select b c) e)) h) refl)

matchSound : (original xs : Sparse) (k : Coordinate) →
  all (λ t → isZero (coefficient original (proj₁ t))) xs ≡ true →
  Match k xs → coefficient original k ≡ + 0
matchSound original ((j , c) ∷ xs) k h (hit p) =
  trans (sameCode original k j p) (isZeroSound (coefficient original j) (andL h))
matchSound original (t ∷ xs) k h (skip p) = matchSound original xs k (andR h) p

checkZeroSound : (xs : Sparse) → checkZero xs ≡ true →
  (k : Coordinate) → coefficient xs k ≡ + 0
checkZeroSound xs h k with matchOrZero xs k
... | inj₁ p = matchSound xs xs k h p
... | inj₂ p = p

-- Coverage: a nested expression is empty, or it has a checked path.
nestedOrPass : (i j k : Coordinate) (xs : Sparse) →
  ((t : Term) → Member t xs → Member t (D.fast j k)) →
  (nested i xs ≡ []) ⊎ (checkZero (jacobi i j k) ≡ true)
nestedOrPass i j k [] include = inj₁ refl
nestedOrPass i j k ((m , c) ∷ xs) include with nonEmpty (D.fast i m) in e
... | true = inj₂ (pathSound i j k (m , c) (include (m , c) here) e)
... | false with nestedOrPass i j k xs (λ t p → include t (there p))
...   | inj₁ p = inj₁ (trans
  (cong (λ ys → scaleSparse c ys ++ nested i xs) (emptySound (D.fast i m) e)) p)
...   | inj₂ p = inj₂ p

coeffAppend : (xs ys : Sparse) (k : Coordinate) →
  coefficient (xs ++ ys) k ≡ coefficient xs k + coefficient ys k
coeffAppend [] ys k = sym (Z.+-identityˡ (coefficient ys k))
coeffAppend (x ∷ xs) ys k = trans
  (cong (F.contribution k x +_) (coeffAppend xs ys k))
  (sym (Z.+-assoc (F.contribution k x) (coefficient xs k) (coefficient ys k)))

cyclic : (a b c : ℤ) → a + (b + c) ≡ b + (c + a)
cyclic a b c = trans (sym (Z.+-assoc a b c))
  (trans (cong (_+ c) (Z.+-comm a b))
    (trans (Z.+-assoc b a c) (cong (b +_) (Z.+-comm a c))))

jacobiCoeff : (i j k l : Coordinate) → coefficient (jacobi i j k) l ≡
  coefficient (nested i (D.fast j k)) l +
    (coefficient (nested j (D.fast k i)) l + coefficient (nested k (D.fast i j)) l)
jacobiCoeff i j k l = trans (coeffAppend (nested i (D.fast j k)) _ l)
  (cong (coefficient (nested i (D.fast j k)) l +_)
    (coeffAppend (nested j (D.fast k i)) (nested k (D.fast i j)) l))

rotateCoeff : (i j k l : Coordinate) →
  coefficient (jacobi i j k) l ≡ coefficient (jacobi j k i) l
rotateCoeff i j k l = trans (jacobiCoeff i j k l)
  (trans (cyclic _ _ _) (sym (jacobiCoeff j k i l)))

jacobiZero : (i j k l : Coordinate) → coefficient (jacobi i j k) l ≡ + 0
jacobiZero i j k l with nestedOrPass i j k (D.fast j k) (λ t p → p)
  | nestedOrPass j k i (D.fast k i) (λ t p → p)
  | nestedOrPass k i j (D.fast i j) (λ t p → p)
... | inj₂ p | q | r = checkZeroSound (jacobi i j k) p l
... | inj₁ p | inj₂ q | r = trans (rotateCoeff i j k l) (checkZeroSound (jacobi j k i) q l)
... | inj₁ p | inj₁ q | inj₂ r = trans (rotateCoeff i j k l)
  (trans (rotateCoeff j k i l) (checkZeroSound (jacobi k i j) r l))
... | inj₁ p | inj₁ q | inj₁ r =
  trans (jacobiCoeff i j k l) (cong₂ _+_ (cong (λ xs → coefficient xs l) p)
    (cong₂ _+_ (cong (λ xs → coefficient xs l) q) (cong (λ xs → coefficient xs l) r)))

-- A finite inventory with unique codes supplies exact delta summation.
apart : Coordinate → Coordinate → Bool
apart x y = not (code y == code x) and not (code x == code y)

unique : List Coordinate → Bool
unique [] = true
unique (x ∷ xs) = all (apart x) xs and unique xs

inventoryUnique : unique coordinates ≡ true
inventoryUnique = refl

sumAbsent : (xs : List Coordinate) (j : Coordinate) (c : ℤ) (g : Coordinate → ℤ) →
  all (apart j) xs ≡ true →
  sum xs (λ m → F.contribution m (j , c) * g m) ≡ + 0
sumAbsent [] j c g p = refl
sumAbsent (x ∷ xs) j c g p =
  trans (cong₂ _+_
    (trans (cong (_* g x) (trans (contributionSelect x (j , c))
      (cong (λ b → select b c) (notFalse (andL (andL p)))))) (Z.*-zeroˡ (g x)))
    (sumAbsent xs j c g (andR p))) refl

sumDelta : (xs : List Coordinate) (j : Coordinate) (c : ℤ) (g : Coordinate → ℤ) →
  Member j xs → unique xs ≡ true →
  sum xs (λ m → F.contribution m (j , c) * g m) ≡ c * g j
sumDelta (j ∷ xs) .j c g here u =
  trans (cong₂ _+_
    (cong (_* g j) (trans (contributionSelect j (j , c))
      (cong (λ b → select b c) (natSelf (code j)))))
    (sumAbsent xs j c g (andL u))) (Z.+-identityʳ (c * g j))
sumDelta (x ∷ xs) j c g (there p) u =
  trans (cong₂ _+_
    (trans (cong (_* g x) (trans (contributionSelect x (j , c))
      (cong (λ b → select b c) (notFalse (andR (allSound (apart x) (andL u) p)))))) (Z.*-zeroˡ (g x)))
    (sumDelta xs j c g p (andR u))) (Z.+-identityˡ (c * g j))

weighted : Sparse → (Coordinate → ℤ) → ℤ
weighted [] g = + 0
weighted ((m , c) ∷ xs) g = c * g m + weighted xs g

weightedSum : (xs : Sparse) (g : Coordinate → ℤ) →
  sum coordinates (λ m → coefficient xs m * g m) ≡ weighted xs g
weightedSum [] g = trans (F.sumCong coordinates _ _ (λ m → Z.*-zeroˡ (g m)))
  (F.sumZero coordinates)
weightedSum ((j , c) ∷ xs) g =
  trans (F.sumCong coordinates _ _ (λ m →
    F.rightDistribute (F.contribution m (j , c)) (coefficient xs m) (g m)))
    (trans (F.sumAdd coordinates _ _)
      (cong₂ _+_ (sumDelta coordinates j c g (complete j) inventoryUnique)
        (weightedSum xs g)))

contribScale : (s : ℤ) (k j : Coordinate) (c : ℤ) →
  F.contribution k (j , s * c) ≡ s * F.contribution k (j , c)
contribScale s k j c with code k == code j
... | true = refl
... | false = sym (Z.*-zeroʳ s)

coeffScale : (s : ℤ) (xs : Sparse) (k : Coordinate) →
  coefficient (scaleSparse s xs) k ≡ s * coefficient xs k
coeffScale s [] k = sym (Z.*-zeroʳ s)
coeffScale s ((j , c) ∷ xs) k = trans
  (cong₂ _+_ (contribScale s k j c) (coeffScale s xs k))
  (sym (Z.*-distribˡ-+ s (F.contribution k (j , c)) (coefficient xs k)))

coeffNested : (i : Coordinate) (xs : Sparse) (l : Coordinate) →
  coefficient (nested i xs) l ≡ weighted xs (λ m → coefficient (D.fast i m) l)
coeffNested i [] l = refl
coeffNested i ((m , c) ∷ xs) l =
  trans (coeffAppend (scaleSparse c (D.fast i m)) (nested i xs) l)
    (cong₂ _+_ (coeffScale c (D.fast i m) l) (coeffNested i xs l))

fastC : (i j l : Coordinate) → coefficient (D.fast i j) l ≡ F.C i j l
fastC i j l = cong (λ xs → coefficient xs l) (sym (formula i j))

nestedTensorExact : (i j k l : Coordinate) →
  coefficient (nested i (D.fast j k)) l ≡ F.nestedTensor i j k l
nestedTensorExact i j k l = trans (coeffNested i (D.fast j k) l)
  (trans (sym (weightedSum (D.fast j k) (λ m → coefficient (D.fast i m) l)))
    (F.sumCong coordinates _ _ (λ m → cong₂ _*_ (fastC j k m) (fastC i m l))))

-- Concrete inhabitant: no assumed tensor law remains in the source.
tensorLaw : F.TensorJacobiLaw
tensorLaw i j k l = trans (F.tensorSplit i j k l)
  (trans (cong₂ _+_ (sym (nestedTensorExact i j k l))
    (cong₂ _+_ (sym (nestedTensorExact j k i l)) (sym (nestedTensorExact k i j l))))
    (trans (sym (jacobiCoeff i j k l)) (jacobiZero i j k l)))

arbitraryJacobi : (f g h : F.Module) (l : Coordinate) →
  F.bracket f (F.bracket g h) l +
    (F.bracket g (F.bracket h f) l + F.bracket h (F.bracket f g) l) ≡ + 0
arbitraryJacobi = F.jacobiFromTensor tensorLaw

-- Skew is checked on the SAME sparse basis, not a second bracket.
SkewRow : Coordinate → Set
SkewRow i = all (λ j → checkZero (D.fast i j ++ D.fast j i)) coordinates ≡ true

skew0 : SkewRow (D.coord 0)
skew0 = refl

skew1 : SkewRow (D.coord 1)
skew1 = refl

skew2 : SkewRow (D.coord 2)
skew2 = refl

skew3 : SkewRow (D.coord 3)
skew3 = refl

skew4 : SkewRow (D.coord 4)
skew4 = refl

skew5 : SkewRow (D.coord 5)
skew5 = refl

skew6 : SkewRow (D.coord 6)
skew6 = refl

skew7 : SkewRow (D.coord 7)
skew7 = refl

skew8 : SkewRow (D.coord 8)
skew8 = refl

skew9 : SkewRow (D.coord 9)
skew9 = refl

skew10 : SkewRow (D.coord 10)
skew10 = refl

skew11 : SkewRow (D.coord 11)
skew11 = refl

skew12 : SkewRow (D.coord 12)
skew12 = refl

skew13 : SkewRow (D.coord 13)
skew13 = refl

skew14 : SkewRow (D.coord 14)
skew14 = refl

skew15 : SkewRow (D.coord 15)
skew15 = refl

skew16 : SkewRow (D.coord 16)
skew16 = refl

skew17 : SkewRow (D.coord 17)
skew17 = refl

skew18 : SkewRow (D.coord 18)
skew18 = refl

skew19 : SkewRow (D.coord 19)
skew19 = refl

skew20 : SkewRow (D.coord 20)
skew20 = refl

skew21 : SkewRow (D.coord 21)
skew21 = refl

skew22 : SkewRow (D.coord 22)
skew22 = refl

skew23 : SkewRow (D.coord 23)
skew23 = refl

skew24 : SkewRow (D.coord 24)
skew24 = refl

skew25 : SkewRow (D.coord 25)
skew25 = refl

skew26 : SkewRow (D.coord 26)
skew26 = refl

skew27 : SkewRow (D.coord 27)
skew27 = refl

skew28 : SkewRow (D.coord 28)
skew28 = refl

skew29 : SkewRow (D.coord 29)
skew29 = refl

skew30 : SkewRow (D.coord 30)
skew30 = refl

skew31 : SkewRow (D.coord 31)
skew31 = refl

skew32 : SkewRow (D.coord 32)
skew32 = refl

skew33 : SkewRow (D.coord 33)
skew33 = refl

skew34 : SkewRow (D.coord 34)
skew34 = refl

skew35 : SkewRow (D.coord 35)
skew35 = refl

skew36 : SkewRow (D.coord 36)
skew36 = refl

skew37 : SkewRow (D.coord 37)
skew37 = refl

skew38 : SkewRow (D.coord 38)
skew38 = refl

skew39 : SkewRow (D.coord 39)
skew39 = refl

skew40 : SkewRow (D.coord 40)
skew40 = refl

skew41 : SkewRow (D.coord 41)
skew41 = refl

skew42 : SkewRow (D.coord 42)
skew42 = refl

skew43 : SkewRow (D.coord 43)
skew43 = refl

skew44 : SkewRow (D.coord 44)
skew44 = refl

skew45 : SkewRow (D.coord 45)
skew45 = refl

skew46 : SkewRow (D.coord 46)
skew46 = refl

skew47 : SkewRow (D.coord 47)
skew47 = refl

skew48 : SkewRow (D.coord 48)
skew48 = refl

skew49 : SkewRow (D.coord 49)
skew49 = refl

skew50 : SkewRow (D.coord 50)
skew50 = refl

skew51 : SkewRow (D.coord 51)
skew51 = refl

skew52 : SkewRow (D.coord 52)
skew52 = refl

skew53 : SkewRow (D.coord 53)
skew53 = refl

skew54 : SkewRow (D.coord 54)
skew54 = refl

skew55 : SkewRow (D.coord 55)
skew55 = refl

skew56 : SkewRow (D.coord 56)
skew56 = refl

skew57 : SkewRow (D.coord 57)
skew57 = refl

skew58 : SkewRow (D.coord 58)
skew58 = refl

skew59 : SkewRow (D.coord 59)
skew59 = refl

skew60 : SkewRow (D.coord 60)
skew60 = refl

skew61 : SkewRow (D.coord 61)
skew61 = refl

skew62 : SkewRow (D.coord 62)
skew62 = refl

skew63 : SkewRow (D.coord 63)
skew63 = refl

skew64 : SkewRow (D.coord 64)
skew64 = refl

skew65 : SkewRow (D.coord 65)
skew65 = refl

skew66 : SkewRow (D.coord 66)
skew66 = refl

skew67 : SkewRow (D.coord 67)
skew67 = refl

skew68 : SkewRow (D.coord 68)
skew68 = refl

skew69 : SkewRow (D.coord 69)
skew69 = refl

skew70 : SkewRow (D.coord 70)
skew70 = refl

skew71 : SkewRow (D.coord 71)
skew71 = refl

skew72 : SkewRow (D.coord 72)
skew72 = refl

skew73 : SkewRow (D.coord 73)
skew73 = refl

skew74 : SkewRow (D.coord 74)
skew74 = refl

skew75 : SkewRow (D.coord 75)
skew75 = refl

skew76 : SkewRow (D.coord 76)
skew76 = refl

skew77 : SkewRow (D.coord 77)
skew77 = refl

skew78 : SkewRow (D.coord 78)
skew78 = refl

skew79 : SkewRow (D.coord 79)
skew79 = refl

skew80 : SkewRow (D.coord 80)
skew80 = refl

skew81 : SkewRow (D.coord 81)
skew81 = refl

skew82 : SkewRow (D.coord 82)
skew82 = refl

skew83 : SkewRow (D.coord 83)
skew83 = refl

skew84 : SkewRow (D.coord 84)
skew84 = refl

skew85 : SkewRow (D.coord 85)
skew85 = refl

skew86 : SkewRow (D.coord 86)
skew86 = refl

skew87 : SkewRow (D.coord 87)
skew87 = refl

skew88 : SkewRow (D.coord 88)
skew88 = refl

skew89 : SkewRow (D.coord 89)
skew89 = refl

skew90 : SkewRow (D.coord 90)
skew90 = refl

skew91 : SkewRow (D.coord 91)
skew91 = refl

skew92 : SkewRow (D.coord 92)
skew92 = refl

skew93 : SkewRow (D.coord 93)
skew93 = refl

skew94 : SkewRow (D.coord 94)
skew94 = refl

skew95 : SkewRow (D.coord 95)
skew95 = refl

skew96 : SkewRow (D.coord 96)
skew96 = refl

skew97 : SkewRow (D.coord 97)
skew97 = refl

skew98 : SkewRow (D.coord 98)
skew98 = refl

skew99 : SkewRow (D.coord 99)
skew99 = refl

skew100 : SkewRow (D.coord 100)
skew100 = refl

skew101 : SkewRow (D.coord 101)
skew101 = refl

skew102 : SkewRow (D.coord 102)
skew102 = refl

skew103 : SkewRow (D.coord 103)
skew103 = refl

skew104 : SkewRow (D.coord 104)
skew104 = refl

skew105 : SkewRow (D.coord 105)
skew105 = refl

skew106 : SkewRow (D.coord 106)
skew106 = refl

skew107 : SkewRow (D.coord 107)
skew107 = refl

skew108 : SkewRow (D.coord 108)
skew108 = refl

skew109 : SkewRow (D.coord 109)
skew109 = refl

skew110 : SkewRow (D.coord 110)
skew110 = refl

skew111 : SkewRow (D.coord 111)
skew111 = refl

skew112 : SkewRow (D.coord 112)
skew112 = refl

skew113 : SkewRow (D.coord 113)
skew113 = refl

skew114 : SkewRow (D.coord 114)
skew114 = refl

skew115 : SkewRow (D.coord 115)
skew115 = refl

skew116 : SkewRow (D.coord 116)
skew116 = refl

skew117 : SkewRow (D.coord 117)
skew117 = refl

skew118 : SkewRow (D.coord 118)
skew118 = refl

skew119 : SkewRow (D.coord 119)
skew119 = refl

skew120 : SkewRow (D.coord 120)
skew120 = refl

skew121 : SkewRow (D.coord 121)
skew121 = refl

skew122 : SkewRow (D.coord 122)
skew122 = refl

skew123 : SkewRow (D.coord 123)
skew123 = refl

skew124 : SkewRow (D.coord 124)
skew124 = refl

skew125 : SkewRow (D.coord 125)
skew125 = refl

skew126 : SkewRow (D.coord 126)
skew126 = refl

skew127 : SkewRow (D.coord 127)
skew127 = refl

skew128 : SkewRow (D.coord 128)
skew128 = refl

skew129 : SkewRow (D.coord 129)
skew129 = refl

skew130 : SkewRow (D.coord 130)
skew130 = refl

skew131 : SkewRow (D.coord 131)
skew131 = refl

skew132 : SkewRow (D.coord 132)
skew132 = refl

skew133 : SkewRow (D.coord 133)
skew133 = refl

skew134 : SkewRow (D.coord 134)
skew134 = refl

skew135 : SkewRow (D.coord 135)
skew135 = refl

skew136 : SkewRow (D.coord 136)
skew136 = refl

skew137 : SkewRow (D.coord 137)
skew137 = refl

skew138 : SkewRow (D.coord 138)
skew138 = refl

skew139 : SkewRow (D.coord 139)
skew139 = refl

skew140 : SkewRow (D.coord 140)
skew140 = refl

skew141 : SkewRow (D.coord 141)
skew141 = refl

skew142 : SkewRow (D.coord 142)
skew142 = refl

skew143 : SkewRow (D.coord 143)
skew143 = refl

skew144 : SkewRow (D.coord 144)
skew144 = refl

skew145 : SkewRow (D.coord 145)
skew145 = refl

skew146 : SkewRow (D.coord 146)
skew146 = refl

skew147 : SkewRow (D.coord 147)
skew147 = refl

skew148 : SkewRow (D.coord 148)
skew148 = refl

skew149 : SkewRow (D.coord 149)
skew149 = refl

skew150 : SkewRow (D.coord 150)
skew150 = refl

skew151 : SkewRow (D.coord 151)
skew151 = refl

skew152 : SkewRow (D.coord 152)
skew152 = refl

skew153 : SkewRow (D.coord 153)
skew153 = refl

skew154 : SkewRow (D.coord 154)
skew154 = refl

skew155 : SkewRow (D.coord 155)
skew155 = refl

skew156 : SkewRow (D.coord 156)
skew156 = refl

skew157 : SkewRow (D.coord 157)
skew157 = refl

skew158 : SkewRow (D.coord 158)
skew158 = refl

skew159 : SkewRow (D.coord 159)
skew159 = refl

skew160 : SkewRow (D.coord 160)
skew160 = refl

skew161 : SkewRow (D.coord 161)
skew161 = refl

skew162 : SkewRow (D.coord 162)
skew162 = refl

skew163 : SkewRow (D.coord 163)
skew163 = refl

skew164 : SkewRow (D.coord 164)
skew164 = refl

skew165 : SkewRow (D.coord 165)
skew165 = refl

skew166 : SkewRow (D.coord 166)
skew166 = refl

skew167 : SkewRow (D.coord 167)
skew167 = refl

skew168 : SkewRow (D.coord 168)
skew168 = refl

skew169 : SkewRow (D.coord 169)
skew169 = refl

skew170 : SkewRow (D.coord 170)
skew170 = refl

skew171 : SkewRow (D.coord 171)
skew171 = refl

skew172 : SkewRow (D.coord 172)
skew172 = refl

skew173 : SkewRow (D.coord 173)
skew173 = refl

skew174 : SkewRow (D.coord 174)
skew174 = refl

skew175 : SkewRow (D.coord 175)
skew175 = refl

skew176 : SkewRow (D.coord 176)
skew176 = refl

skew177 : SkewRow (D.coord 177)
skew177 = refl

skew178 : SkewRow (D.coord 178)
skew178 = refl

skew179 : SkewRow (D.coord 179)
skew179 = refl

skew180 : SkewRow (D.coord 180)
skew180 = refl

skew181 : SkewRow (D.coord 181)
skew181 = refl

skew182 : SkewRow (D.coord 182)
skew182 = refl

skew183 : SkewRow (D.coord 183)
skew183 = refl

skew184 : SkewRow (D.coord 184)
skew184 = refl

skew185 : SkewRow (D.coord 185)
skew185 = refl

skew186 : SkewRow (D.coord 186)
skew186 = refl

skew187 : SkewRow (D.coord 187)
skew187 = refl

skew188 : SkewRow (D.coord 188)
skew188 = refl

skew189 : SkewRow (D.coord 189)
skew189 = refl

skew190 : SkewRow (D.coord 190)
skew190 = refl

skew191 : SkewRow (D.coord 191)
skew191 = refl

skew192 : SkewRow (D.coord 192)
skew192 = refl

skew193 : SkewRow (D.coord 193)
skew193 = refl

skew194 : SkewRow (D.coord 194)
skew194 = refl

skew195 : SkewRow (D.coord 195)
skew195 = refl

skew196 : SkewRow (D.coord 196)
skew196 = refl

skew197 : SkewRow (D.coord 197)
skew197 = refl

skew198 : SkewRow (D.coord 198)
skew198 = refl

skew199 : SkewRow (D.coord 199)
skew199 = refl

skew200 : SkewRow (D.coord 200)
skew200 = refl

skew201 : SkewRow (D.coord 201)
skew201 = refl

skew202 : SkewRow (D.coord 202)
skew202 = refl

skew203 : SkewRow (D.coord 203)
skew203 = refl

skew204 : SkewRow (D.coord 204)
skew204 = refl

skew205 : SkewRow (D.coord 205)
skew205 = refl

skew206 : SkewRow (D.coord 206)
skew206 = refl

skew207 : SkewRow (D.coord 207)
skew207 = refl

skew208 : SkewRow (D.coord 208)
skew208 = refl

skew209 : SkewRow (D.coord 209)
skew209 = refl

skew210 : SkewRow (D.coord 210)
skew210 = refl

skew211 : SkewRow (D.coord 211)
skew211 = refl

skew212 : SkewRow (D.coord 212)
skew212 = refl

skew213 : SkewRow (D.coord 213)
skew213 = refl

skew214 : SkewRow (D.coord 214)
skew214 = refl

skew215 : SkewRow (D.coord 215)
skew215 = refl

skew216 : SkewRow (D.coord 216)
skew216 = refl

skew217 : SkewRow (D.coord 217)
skew217 = refl

skew218 : SkewRow (D.coord 218)
skew218 = refl

skew219 : SkewRow (D.coord 219)
skew219 = refl

skew220 : SkewRow (D.coord 220)
skew220 = refl

skew221 : SkewRow (D.coord 221)
skew221 = refl

skew222 : SkewRow (D.coord 222)
skew222 = refl

skew223 : SkewRow (D.coord 223)
skew223 = refl

skew224 : SkewRow (D.coord 224)
skew224 = refl

skew225 : SkewRow (D.coord 225)
skew225 = refl

skew226 : SkewRow (D.coord 226)
skew226 = refl

skew227 : SkewRow (D.coord 227)
skew227 = refl

skew228 : SkewRow (D.coord 228)
skew228 = refl

skew229 : SkewRow (D.coord 229)
skew229 = refl

skew230 : SkewRow (D.coord 230)
skew230 = refl

skew231 : SkewRow (D.coord 231)
skew231 = refl

skew232 : SkewRow (D.coord 232)
skew232 = refl

skew233 : SkewRow (D.coord 233)
skew233 = refl

skew234 : SkewRow (D.coord 234)
skew234 = refl

skew235 : SkewRow (D.coord 235)
skew235 = refl

skew236 : SkewRow (D.coord 236)
skew236 = refl

skew237 : SkewRow (D.coord 237)
skew237 = refl

skew238 : SkewRow (D.coord 238)
skew238 = refl

skew239 : SkewRow (D.coord 239)
skew239 = refl

skew240 : SkewRow (D.coord 240)
skew240 = refl

skew241 : SkewRow (D.coord 241)
skew241 = refl

skew242 : SkewRow (D.coord 242)
skew242 = refl

skew243 : SkewRow (D.coord 243)
skew243 = refl

skew244 : SkewRow (D.coord 244)
skew244 = refl

skew245 : SkewRow (D.coord 245)
skew245 = refl

skew246 : SkewRow (D.coord 246)
skew246 = refl

skew247 : SkewRow (D.coord 247)
skew247 = refl

skewRows : AllP SkewRow coordinates
skewRows =
  skew0 ∷ᵃ
  skew1 ∷ᵃ
  skew2 ∷ᵃ
  skew3 ∷ᵃ
  skew4 ∷ᵃ
  skew5 ∷ᵃ
  skew6 ∷ᵃ
  skew7 ∷ᵃ
  skew8 ∷ᵃ
  skew9 ∷ᵃ
  skew10 ∷ᵃ
  skew11 ∷ᵃ
  skew12 ∷ᵃ
  skew13 ∷ᵃ
  skew14 ∷ᵃ
  skew15 ∷ᵃ
  skew16 ∷ᵃ
  skew17 ∷ᵃ
  skew18 ∷ᵃ
  skew19 ∷ᵃ
  skew20 ∷ᵃ
  skew21 ∷ᵃ
  skew22 ∷ᵃ
  skew23 ∷ᵃ
  skew24 ∷ᵃ
  skew25 ∷ᵃ
  skew26 ∷ᵃ
  skew27 ∷ᵃ
  skew28 ∷ᵃ
  skew29 ∷ᵃ
  skew30 ∷ᵃ
  skew31 ∷ᵃ
  skew32 ∷ᵃ
  skew33 ∷ᵃ
  skew34 ∷ᵃ
  skew35 ∷ᵃ
  skew36 ∷ᵃ
  skew37 ∷ᵃ
  skew38 ∷ᵃ
  skew39 ∷ᵃ
  skew40 ∷ᵃ
  skew41 ∷ᵃ
  skew42 ∷ᵃ
  skew43 ∷ᵃ
  skew44 ∷ᵃ
  skew45 ∷ᵃ
  skew46 ∷ᵃ
  skew47 ∷ᵃ
  skew48 ∷ᵃ
  skew49 ∷ᵃ
  skew50 ∷ᵃ
  skew51 ∷ᵃ
  skew52 ∷ᵃ
  skew53 ∷ᵃ
  skew54 ∷ᵃ
  skew55 ∷ᵃ
  skew56 ∷ᵃ
  skew57 ∷ᵃ
  skew58 ∷ᵃ
  skew59 ∷ᵃ
  skew60 ∷ᵃ
  skew61 ∷ᵃ
  skew62 ∷ᵃ
  skew63 ∷ᵃ
  skew64 ∷ᵃ
  skew65 ∷ᵃ
  skew66 ∷ᵃ
  skew67 ∷ᵃ
  skew68 ∷ᵃ
  skew69 ∷ᵃ
  skew70 ∷ᵃ
  skew71 ∷ᵃ
  skew72 ∷ᵃ
  skew73 ∷ᵃ
  skew74 ∷ᵃ
  skew75 ∷ᵃ
  skew76 ∷ᵃ
  skew77 ∷ᵃ
  skew78 ∷ᵃ
  skew79 ∷ᵃ
  skew80 ∷ᵃ
  skew81 ∷ᵃ
  skew82 ∷ᵃ
  skew83 ∷ᵃ
  skew84 ∷ᵃ
  skew85 ∷ᵃ
  skew86 ∷ᵃ
  skew87 ∷ᵃ
  skew88 ∷ᵃ
  skew89 ∷ᵃ
  skew90 ∷ᵃ
  skew91 ∷ᵃ
  skew92 ∷ᵃ
  skew93 ∷ᵃ
  skew94 ∷ᵃ
  skew95 ∷ᵃ
  skew96 ∷ᵃ
  skew97 ∷ᵃ
  skew98 ∷ᵃ
  skew99 ∷ᵃ
  skew100 ∷ᵃ
  skew101 ∷ᵃ
  skew102 ∷ᵃ
  skew103 ∷ᵃ
  skew104 ∷ᵃ
  skew105 ∷ᵃ
  skew106 ∷ᵃ
  skew107 ∷ᵃ
  skew108 ∷ᵃ
  skew109 ∷ᵃ
  skew110 ∷ᵃ
  skew111 ∷ᵃ
  skew112 ∷ᵃ
  skew113 ∷ᵃ
  skew114 ∷ᵃ
  skew115 ∷ᵃ
  skew116 ∷ᵃ
  skew117 ∷ᵃ
  skew118 ∷ᵃ
  skew119 ∷ᵃ
  skew120 ∷ᵃ
  skew121 ∷ᵃ
  skew122 ∷ᵃ
  skew123 ∷ᵃ
  skew124 ∷ᵃ
  skew125 ∷ᵃ
  skew126 ∷ᵃ
  skew127 ∷ᵃ
  skew128 ∷ᵃ
  skew129 ∷ᵃ
  skew130 ∷ᵃ
  skew131 ∷ᵃ
  skew132 ∷ᵃ
  skew133 ∷ᵃ
  skew134 ∷ᵃ
  skew135 ∷ᵃ
  skew136 ∷ᵃ
  skew137 ∷ᵃ
  skew138 ∷ᵃ
  skew139 ∷ᵃ
  skew140 ∷ᵃ
  skew141 ∷ᵃ
  skew142 ∷ᵃ
  skew143 ∷ᵃ
  skew144 ∷ᵃ
  skew145 ∷ᵃ
  skew146 ∷ᵃ
  skew147 ∷ᵃ
  skew148 ∷ᵃ
  skew149 ∷ᵃ
  skew150 ∷ᵃ
  skew151 ∷ᵃ
  skew152 ∷ᵃ
  skew153 ∷ᵃ
  skew154 ∷ᵃ
  skew155 ∷ᵃ
  skew156 ∷ᵃ
  skew157 ∷ᵃ
  skew158 ∷ᵃ
  skew159 ∷ᵃ
  skew160 ∷ᵃ
  skew161 ∷ᵃ
  skew162 ∷ᵃ
  skew163 ∷ᵃ
  skew164 ∷ᵃ
  skew165 ∷ᵃ
  skew166 ∷ᵃ
  skew167 ∷ᵃ
  skew168 ∷ᵃ
  skew169 ∷ᵃ
  skew170 ∷ᵃ
  skew171 ∷ᵃ
  skew172 ∷ᵃ
  skew173 ∷ᵃ
  skew174 ∷ᵃ
  skew175 ∷ᵃ
  skew176 ∷ᵃ
  skew177 ∷ᵃ
  skew178 ∷ᵃ
  skew179 ∷ᵃ
  skew180 ∷ᵃ
  skew181 ∷ᵃ
  skew182 ∷ᵃ
  skew183 ∷ᵃ
  skew184 ∷ᵃ
  skew185 ∷ᵃ
  skew186 ∷ᵃ
  skew187 ∷ᵃ
  skew188 ∷ᵃ
  skew189 ∷ᵃ
  skew190 ∷ᵃ
  skew191 ∷ᵃ
  skew192 ∷ᵃ
  skew193 ∷ᵃ
  skew194 ∷ᵃ
  skew195 ∷ᵃ
  skew196 ∷ᵃ
  skew197 ∷ᵃ
  skew198 ∷ᵃ
  skew199 ∷ᵃ
  skew200 ∷ᵃ
  skew201 ∷ᵃ
  skew202 ∷ᵃ
  skew203 ∷ᵃ
  skew204 ∷ᵃ
  skew205 ∷ᵃ
  skew206 ∷ᵃ
  skew207 ∷ᵃ
  skew208 ∷ᵃ
  skew209 ∷ᵃ
  skew210 ∷ᵃ
  skew211 ∷ᵃ
  skew212 ∷ᵃ
  skew213 ∷ᵃ
  skew214 ∷ᵃ
  skew215 ∷ᵃ
  skew216 ∷ᵃ
  skew217 ∷ᵃ
  skew218 ∷ᵃ
  skew219 ∷ᵃ
  skew220 ∷ᵃ
  skew221 ∷ᵃ
  skew222 ∷ᵃ
  skew223 ∷ᵃ
  skew224 ∷ᵃ
  skew225 ∷ᵃ
  skew226 ∷ᵃ
  skew227 ∷ᵃ
  skew228 ∷ᵃ
  skew229 ∷ᵃ
  skew230 ∷ᵃ
  skew231 ∷ᵃ
  skew232 ∷ᵃ
  skew233 ∷ᵃ
  skew234 ∷ᵃ
  skew235 ∷ᵃ
  skew236 ∷ᵃ
  skew237 ∷ᵃ
  skew238 ∷ᵃ
  skew239 ∷ᵃ
  skew240 ∷ᵃ
  skew241 ∷ᵃ
  skew242 ∷ᵃ
  skew243 ∷ᵃ
  skew244 ∷ᵃ
  skew245 ∷ᵃ
  skew246 ∷ᵃ
  skew247 ∷ᵃ []ᵃ

tensorSkew : (i j l : Coordinate) → F.C i j l + F.C j i l ≡ + 0
tensorSkew i j l =
  trans (cong₂ _+_ (sym (fastC i j l)) (sym (fastC j i l)))
    (trans (sym (coeffAppend (D.fast i j) (D.fast j i) l))
      (checkZeroSound (D.fast i j ++ D.fast j i)
        (allSound (λ x → checkZero (D.fast i x ++ D.fast x i))
          (allGet skewRows (complete i)) (complete j)) l))

expandBracket : (f g : F.Module) (l : Coordinate) →
  F.bracket f g l ≡ sum coordinates (λ i →
    sum coordinates (λ j → f i * (g j * F.C i j l)))
expandBracket f g l = F.sumCong coordinates _ _ (λ i →
  sym (F.sumScale coordinates (f i) (λ j → g j * F.C i j l)))

expandReverse : (f g : F.Module) (l : Coordinate) →
  F.bracket g f l ≡ sum coordinates (λ i →
    sum coordinates (λ j → f i * (g j * F.C j i l)))
expandReverse f g l = trans (expandBracket g f l)
  (trans (F.sumSwap coordinates coordinates (λ j i → g j * (f i * F.C j i l)))
    (F.sumCong coordinates _ _ (λ i →
      F.sumCong coordinates _ _ (λ j → F.mulSwap (g j) (f i) (F.C j i l)))))

pairZero : (f g : F.Module) (i j l : Coordinate) →
  f i * (g j * F.C i j l) + f i * (g j * F.C j i l) ≡ + 0
pairZero f g i j l =
  trans (sym (Z.*-distribˡ-+ (f i) (g j * F.C i j l) (g j * F.C j i l)))
    (trans (cong (f i *_) (sym (Z.*-distribˡ-+ (g j) (F.C i j l) (F.C j i l))))
      (trans (cong (λ z → f i * (g j * z)) (tensorSkew i j l))
        (trans (cong (f i *_) (Z.*-zeroʳ (g j))) (Z.*-zeroʳ (f i)))))

arbitrarySkew : (f g : F.Module) (l : Coordinate) →
  F.bracket f g l + F.bracket g f l ≡ + 0
arbitrarySkew f g l =
  trans (cong₂ _+_ (expandBracket f g l) (expandReverse f g l))
    (trans (sym (F.sumAdd coordinates _ _))
      (trans (F.sumCong coordinates _ _ (λ i →
        trans (sym (F.sumAdd coordinates _ _))
          (trans (F.sumCong coordinates _ _ (λ j → pairZero f g i j l))
            (F.sumZero coordinates))))
        (F.sumZero coordinates)))

-- Integer coefficients have no additive 2-torsion.
doubleZero : (x : ℤ) → x + x ≡ + 0 → x ≡ + 0
doubleZero (+ zero) p = refl
doubleZero (+ (suc n)) ()
doubleZero (-[1+ n ]) ()

arbitraryAlternating : (f : F.Module) (l : Coordinate) →
  F.bracket f f l ≡ + 0
arbitraryAlternating f l = doubleZero (F.bracket f f l) (arbitrarySkew f f l)

-- Pointwise native laws: use the actual 243+5 basis reindexing.
nativeJacobi : (f g h : F.NativeModule) (x : Native.BasisLabel) →
  F.nativeBracket f (F.nativeBracket g h) x +
    (F.nativeBracket g (F.nativeBracket h f) x +
      F.nativeBracket h (F.nativeBracket f g) x) ≡ + 0
nativeJacobi f g h x =
  trans (cong₂ _+_ (nativeNested f g h x)
    (cong₂ _+_ (nativeNested g h f x) (nativeNested h f g x)))
    (arbitraryJacobi (F.toModule f) (F.toModule g) (F.toModule h) (B.basisForward x))
  where
  nativeNested : (u v w : F.NativeModule) (y : Native.BasisLabel) →
    F.nativeBracket u (F.nativeBracket v w) y ≡
      F.bracket (F.toModule u) (F.bracket (F.toModule v) (F.toModule w)) (B.basisForward y)
  nativeNested u v w y = F.sumCong coordinates _ _ (λ i →
    cong (F.toModule u i *_) (F.sumCong coordinates _ _ (λ j →
      cong (_* F.C i j (B.basisForward y))
        (F.nativeRight (F.bracket (F.toModule v) (F.toModule w)) j))))

nativeAlternating : (f : F.NativeModule) (x : Native.BasisLabel) →
  F.nativeBracket f f x ≡ + 0
nativeAlternating f x = arbitraryAlternating (F.toModule f) (B.basisForward x)

module DASHI.Cognition.Teleodynamics.T5E8OriginalWeylActionExact where

-- Johl Brown / DASHI: native coefficient action and exact scaled Lie law.
-- Reuse PR #1098's original full Weyl source, the classical Tits lift and
-- the existing sparse Jacobi receiver. No claim to classical authorship.
-- Source-written; no Agda acceptance implied.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)
open import Data.Integer using (ℤ; +_; -_; _+_; _*_; ∣_∣)
import Data.Integer.Properties as Z
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Maybe.Base using (just; nothing)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
import DASHI.Cognition.Teleodynamics.T5Antipodal5E8FreeModuleExact as F
import DASHI.Cognition.Teleodynamics.T5Antipodal5E8IndexedBasisExact as B
import DASHI.Cognition.Teleodynamics.T5Antipodal5E8NativePhaseCubeExact as Native
import DASHI.Cognition.Teleodynamics.T5E8SparseJacobiTableExact as D
import DASHI.Cognition.Teleodynamics.T5E8SparseJacobiCertificateExact as J
import DASHI.Reasoning.E8StructuredFullWeylReceiptExact as Original

open F using (Coordinate; Sparse; Module; coordinates; sum; coefficient)
open J using (AllP; []ᵃ; _∷ᵃ_; allGet; complete; checkZero; checkZeroSound;
  scaleSparse; weighted; weightedSum; coeffAppend; coeffScale)
import DASHI.Cognition.Teleodynamics.T5E8OriginalWeylActionDataExact as A

-- Exactly the eight original Dynkin generators, not arbitrary Nat actors.
data Simple : Set where
  s0 s1 s2 s3 s4 s5 s6 s7 : Simple

actorCode : Simple → Nat
actorCode s0 = 0
actorCode s1 = 1
actorCode s2 = 2
actorCode s3 = 3
actorCode s4 = 4
actorCode s5 = 5
actorCode s6 = 6
actorCode s7 = 7

column : Simple → Coordinate → Sparse
column a = A.column (actorCode a)

Matrix : Set
Matrix = Coordinate → Coordinate → ℤ

matrix : Simple → Matrix
matrix a i k = coefficient (column a i) k

linear : Matrix → Module → Module
linear M f k = sum coordinates (λ i → f i * M i k)

action3 : Simple → Module → Module
action3 a = linear (matrix a)

nativeAction3 : Simple → F.NativeModule → F.NativeModule
nativeAction3 a f = F.fromModule (action3 a (F.toModule f))

-- Finite sparse operations use the exact same table certified in J.
actSparse : Simple → Sparse → Sparse
actSparse a [] = []
actSparse a ((i , c) ∷ xs) =
  scaleSparse c (column a i) ++ actSparse a xs

brSparse : Sparse → Sparse → Sparse
brSparse [] ys = []
brSparse ((i , c) ∷ xs) ys =
  scaleSparse c (J.nested i ys) ++ brSparse xs ys

minusSparse : Sparse → Sparse
minusSparse = scaleSparse (- (+ 1))

difference : Sparse → Sparse → Sparse
difference xs ys = xs ++ minusSparse ys

pairLeft : Simple → Coordinate → Coordinate → Sparse
pairLeft a i j = scaleSparse (+ 3) (actSparse a (D.fast i j))

pairRight : Simple → Coordinate → Coordinate → Sparse
pairRight a i j = brSparse (column a i) (column a j)

PairRow : Simple → Coordinate → Set
PairRow a i =
  J.all (λ j → checkZero (difference (pairLeft a i j) (pairRight a i j)))
    coordinates ≡ true

-- Closed row proofs of all ordered basis pairs.  No imported receipt.
pair0r0 : PairRow s0 (D.coord 0)
pair0r0 = refl

pair0r1 : PairRow s0 (D.coord 1)
pair0r1 = refl

pair0r2 : PairRow s0 (D.coord 2)
pair0r2 = refl

pair0r3 : PairRow s0 (D.coord 3)
pair0r3 = refl

pair0r4 : PairRow s0 (D.coord 4)
pair0r4 = refl

pair0r5 : PairRow s0 (D.coord 5)
pair0r5 = refl

pair0r6 : PairRow s0 (D.coord 6)
pair0r6 = refl

pair0r7 : PairRow s0 (D.coord 7)
pair0r7 = refl

pair0r8 : PairRow s0 (D.coord 8)
pair0r8 = refl

pair0r9 : PairRow s0 (D.coord 9)
pair0r9 = refl

pair0r10 : PairRow s0 (D.coord 10)
pair0r10 = refl

pair0r11 : PairRow s0 (D.coord 11)
pair0r11 = refl

pair0r12 : PairRow s0 (D.coord 12)
pair0r12 = refl

pair0r13 : PairRow s0 (D.coord 13)
pair0r13 = refl

pair0r14 : PairRow s0 (D.coord 14)
pair0r14 = refl

pair0r15 : PairRow s0 (D.coord 15)
pair0r15 = refl

pair0r16 : PairRow s0 (D.coord 16)
pair0r16 = refl

pair0r17 : PairRow s0 (D.coord 17)
pair0r17 = refl

pair0r18 : PairRow s0 (D.coord 18)
pair0r18 = refl

pair0r19 : PairRow s0 (D.coord 19)
pair0r19 = refl

pair0r20 : PairRow s0 (D.coord 20)
pair0r20 = refl

pair0r21 : PairRow s0 (D.coord 21)
pair0r21 = refl

pair0r22 : PairRow s0 (D.coord 22)
pair0r22 = refl

pair0r23 : PairRow s0 (D.coord 23)
pair0r23 = refl

pair0r24 : PairRow s0 (D.coord 24)
pair0r24 = refl

pair0r25 : PairRow s0 (D.coord 25)
pair0r25 = refl

pair0r26 : PairRow s0 (D.coord 26)
pair0r26 = refl

pair0r27 : PairRow s0 (D.coord 27)
pair0r27 = refl

pair0r28 : PairRow s0 (D.coord 28)
pair0r28 = refl

pair0r29 : PairRow s0 (D.coord 29)
pair0r29 = refl

pair0r30 : PairRow s0 (D.coord 30)
pair0r30 = refl

pair0r31 : PairRow s0 (D.coord 31)
pair0r31 = refl

pair0r32 : PairRow s0 (D.coord 32)
pair0r32 = refl

pair0r33 : PairRow s0 (D.coord 33)
pair0r33 = refl

pair0r34 : PairRow s0 (D.coord 34)
pair0r34 = refl

pair0r35 : PairRow s0 (D.coord 35)
pair0r35 = refl

pair0r36 : PairRow s0 (D.coord 36)
pair0r36 = refl

pair0r37 : PairRow s0 (D.coord 37)
pair0r37 = refl

pair0r38 : PairRow s0 (D.coord 38)
pair0r38 = refl

pair0r39 : PairRow s0 (D.coord 39)
pair0r39 = refl

pair0r40 : PairRow s0 (D.coord 40)
pair0r40 = refl

pair0r41 : PairRow s0 (D.coord 41)
pair0r41 = refl

pair0r42 : PairRow s0 (D.coord 42)
pair0r42 = refl

pair0r43 : PairRow s0 (D.coord 43)
pair0r43 = refl

pair0r44 : PairRow s0 (D.coord 44)
pair0r44 = refl

pair0r45 : PairRow s0 (D.coord 45)
pair0r45 = refl

pair0r46 : PairRow s0 (D.coord 46)
pair0r46 = refl

pair0r47 : PairRow s0 (D.coord 47)
pair0r47 = refl

pair0r48 : PairRow s0 (D.coord 48)
pair0r48 = refl

pair0r49 : PairRow s0 (D.coord 49)
pair0r49 = refl

pair0r50 : PairRow s0 (D.coord 50)
pair0r50 = refl

pair0r51 : PairRow s0 (D.coord 51)
pair0r51 = refl

pair0r52 : PairRow s0 (D.coord 52)
pair0r52 = refl

pair0r53 : PairRow s0 (D.coord 53)
pair0r53 = refl

pair0r54 : PairRow s0 (D.coord 54)
pair0r54 = refl

pair0r55 : PairRow s0 (D.coord 55)
pair0r55 = refl

pair0r56 : PairRow s0 (D.coord 56)
pair0r56 = refl

pair0r57 : PairRow s0 (D.coord 57)
pair0r57 = refl

pair0r58 : PairRow s0 (D.coord 58)
pair0r58 = refl

pair0r59 : PairRow s0 (D.coord 59)
pair0r59 = refl

pair0r60 : PairRow s0 (D.coord 60)
pair0r60 = refl

pair0r61 : PairRow s0 (D.coord 61)
pair0r61 = refl

pair0r62 : PairRow s0 (D.coord 62)
pair0r62 = refl

pair0r63 : PairRow s0 (D.coord 63)
pair0r63 = refl

pair0r64 : PairRow s0 (D.coord 64)
pair0r64 = refl

pair0r65 : PairRow s0 (D.coord 65)
pair0r65 = refl

pair0r66 : PairRow s0 (D.coord 66)
pair0r66 = refl

pair0r67 : PairRow s0 (D.coord 67)
pair0r67 = refl

pair0r68 : PairRow s0 (D.coord 68)
pair0r68 = refl

pair0r69 : PairRow s0 (D.coord 69)
pair0r69 = refl

pair0r70 : PairRow s0 (D.coord 70)
pair0r70 = refl

pair0r71 : PairRow s0 (D.coord 71)
pair0r71 = refl

pair0r72 : PairRow s0 (D.coord 72)
pair0r72 = refl

pair0r73 : PairRow s0 (D.coord 73)
pair0r73 = refl

pair0r74 : PairRow s0 (D.coord 74)
pair0r74 = refl

pair0r75 : PairRow s0 (D.coord 75)
pair0r75 = refl

pair0r76 : PairRow s0 (D.coord 76)
pair0r76 = refl

pair0r77 : PairRow s0 (D.coord 77)
pair0r77 = refl

pair0r78 : PairRow s0 (D.coord 78)
pair0r78 = refl

pair0r79 : PairRow s0 (D.coord 79)
pair0r79 = refl

pair0r80 : PairRow s0 (D.coord 80)
pair0r80 = refl

pair0r81 : PairRow s0 (D.coord 81)
pair0r81 = refl

pair0r82 : PairRow s0 (D.coord 82)
pair0r82 = refl

pair0r83 : PairRow s0 (D.coord 83)
pair0r83 = refl

pair0r84 : PairRow s0 (D.coord 84)
pair0r84 = refl

pair0r85 : PairRow s0 (D.coord 85)
pair0r85 = refl

pair0r86 : PairRow s0 (D.coord 86)
pair0r86 = refl

pair0r87 : PairRow s0 (D.coord 87)
pair0r87 = refl

pair0r88 : PairRow s0 (D.coord 88)
pair0r88 = refl

pair0r89 : PairRow s0 (D.coord 89)
pair0r89 = refl

pair0r90 : PairRow s0 (D.coord 90)
pair0r90 = refl

pair0r91 : PairRow s0 (D.coord 91)
pair0r91 = refl

pair0r92 : PairRow s0 (D.coord 92)
pair0r92 = refl

pair0r93 : PairRow s0 (D.coord 93)
pair0r93 = refl

pair0r94 : PairRow s0 (D.coord 94)
pair0r94 = refl

pair0r95 : PairRow s0 (D.coord 95)
pair0r95 = refl

pair0r96 : PairRow s0 (D.coord 96)
pair0r96 = refl

pair0r97 : PairRow s0 (D.coord 97)
pair0r97 = refl

pair0r98 : PairRow s0 (D.coord 98)
pair0r98 = refl

pair0r99 : PairRow s0 (D.coord 99)
pair0r99 = refl

pair0r100 : PairRow s0 (D.coord 100)
pair0r100 = refl

pair0r101 : PairRow s0 (D.coord 101)
pair0r101 = refl

pair0r102 : PairRow s0 (D.coord 102)
pair0r102 = refl

pair0r103 : PairRow s0 (D.coord 103)
pair0r103 = refl

pair0r104 : PairRow s0 (D.coord 104)
pair0r104 = refl

pair0r105 : PairRow s0 (D.coord 105)
pair0r105 = refl

pair0r106 : PairRow s0 (D.coord 106)
pair0r106 = refl

pair0r107 : PairRow s0 (D.coord 107)
pair0r107 = refl

pair0r108 : PairRow s0 (D.coord 108)
pair0r108 = refl

pair0r109 : PairRow s0 (D.coord 109)
pair0r109 = refl

pair0r110 : PairRow s0 (D.coord 110)
pair0r110 = refl

pair0r111 : PairRow s0 (D.coord 111)
pair0r111 = refl

pair0r112 : PairRow s0 (D.coord 112)
pair0r112 = refl

pair0r113 : PairRow s0 (D.coord 113)
pair0r113 = refl

pair0r114 : PairRow s0 (D.coord 114)
pair0r114 = refl

pair0r115 : PairRow s0 (D.coord 115)
pair0r115 = refl

pair0r116 : PairRow s0 (D.coord 116)
pair0r116 = refl

pair0r117 : PairRow s0 (D.coord 117)
pair0r117 = refl

pair0r118 : PairRow s0 (D.coord 118)
pair0r118 = refl

pair0r119 : PairRow s0 (D.coord 119)
pair0r119 = refl

pair0r120 : PairRow s0 (D.coord 120)
pair0r120 = refl

pair0r121 : PairRow s0 (D.coord 121)
pair0r121 = refl

pair0r122 : PairRow s0 (D.coord 122)
pair0r122 = refl

pair0r123 : PairRow s0 (D.coord 123)
pair0r123 = refl

pair0r124 : PairRow s0 (D.coord 124)
pair0r124 = refl

pair0r125 : PairRow s0 (D.coord 125)
pair0r125 = refl

pair0r126 : PairRow s0 (D.coord 126)
pair0r126 = refl

pair0r127 : PairRow s0 (D.coord 127)
pair0r127 = refl

pair0r128 : PairRow s0 (D.coord 128)
pair0r128 = refl

pair0r129 : PairRow s0 (D.coord 129)
pair0r129 = refl

pair0r130 : PairRow s0 (D.coord 130)
pair0r130 = refl

pair0r131 : PairRow s0 (D.coord 131)
pair0r131 = refl

pair0r132 : PairRow s0 (D.coord 132)
pair0r132 = refl

pair0r133 : PairRow s0 (D.coord 133)
pair0r133 = refl

pair0r134 : PairRow s0 (D.coord 134)
pair0r134 = refl

pair0r135 : PairRow s0 (D.coord 135)
pair0r135 = refl

pair0r136 : PairRow s0 (D.coord 136)
pair0r136 = refl

pair0r137 : PairRow s0 (D.coord 137)
pair0r137 = refl

pair0r138 : PairRow s0 (D.coord 138)
pair0r138 = refl

pair0r139 : PairRow s0 (D.coord 139)
pair0r139 = refl

pair0r140 : PairRow s0 (D.coord 140)
pair0r140 = refl

pair0r141 : PairRow s0 (D.coord 141)
pair0r141 = refl

pair0r142 : PairRow s0 (D.coord 142)
pair0r142 = refl

pair0r143 : PairRow s0 (D.coord 143)
pair0r143 = refl

pair0r144 : PairRow s0 (D.coord 144)
pair0r144 = refl

pair0r145 : PairRow s0 (D.coord 145)
pair0r145 = refl

pair0r146 : PairRow s0 (D.coord 146)
pair0r146 = refl

pair0r147 : PairRow s0 (D.coord 147)
pair0r147 = refl

pair0r148 : PairRow s0 (D.coord 148)
pair0r148 = refl

pair0r149 : PairRow s0 (D.coord 149)
pair0r149 = refl

pair0r150 : PairRow s0 (D.coord 150)
pair0r150 = refl

pair0r151 : PairRow s0 (D.coord 151)
pair0r151 = refl

pair0r152 : PairRow s0 (D.coord 152)
pair0r152 = refl

pair0r153 : PairRow s0 (D.coord 153)
pair0r153 = refl

pair0r154 : PairRow s0 (D.coord 154)
pair0r154 = refl

pair0r155 : PairRow s0 (D.coord 155)
pair0r155 = refl

pair0r156 : PairRow s0 (D.coord 156)
pair0r156 = refl

pair0r157 : PairRow s0 (D.coord 157)
pair0r157 = refl

pair0r158 : PairRow s0 (D.coord 158)
pair0r158 = refl

pair0r159 : PairRow s0 (D.coord 159)
pair0r159 = refl

pair0r160 : PairRow s0 (D.coord 160)
pair0r160 = refl

pair0r161 : PairRow s0 (D.coord 161)
pair0r161 = refl

pair0r162 : PairRow s0 (D.coord 162)
pair0r162 = refl

pair0r163 : PairRow s0 (D.coord 163)
pair0r163 = refl

pair0r164 : PairRow s0 (D.coord 164)
pair0r164 = refl

pair0r165 : PairRow s0 (D.coord 165)
pair0r165 = refl

pair0r166 : PairRow s0 (D.coord 166)
pair0r166 = refl

pair0r167 : PairRow s0 (D.coord 167)
pair0r167 = refl

pair0r168 : PairRow s0 (D.coord 168)
pair0r168 = refl

pair0r169 : PairRow s0 (D.coord 169)
pair0r169 = refl

pair0r170 : PairRow s0 (D.coord 170)
pair0r170 = refl

pair0r171 : PairRow s0 (D.coord 171)
pair0r171 = refl

pair0r172 : PairRow s0 (D.coord 172)
pair0r172 = refl

pair0r173 : PairRow s0 (D.coord 173)
pair0r173 = refl

pair0r174 : PairRow s0 (D.coord 174)
pair0r174 = refl

pair0r175 : PairRow s0 (D.coord 175)
pair0r175 = refl

pair0r176 : PairRow s0 (D.coord 176)
pair0r176 = refl

pair0r177 : PairRow s0 (D.coord 177)
pair0r177 = refl

pair0r178 : PairRow s0 (D.coord 178)
pair0r178 = refl

pair0r179 : PairRow s0 (D.coord 179)
pair0r179 = refl

pair0r180 : PairRow s0 (D.coord 180)
pair0r180 = refl

pair0r181 : PairRow s0 (D.coord 181)
pair0r181 = refl

pair0r182 : PairRow s0 (D.coord 182)
pair0r182 = refl

pair0r183 : PairRow s0 (D.coord 183)
pair0r183 = refl

pair0r184 : PairRow s0 (D.coord 184)
pair0r184 = refl

pair0r185 : PairRow s0 (D.coord 185)
pair0r185 = refl

pair0r186 : PairRow s0 (D.coord 186)
pair0r186 = refl

pair0r187 : PairRow s0 (D.coord 187)
pair0r187 = refl

pair0r188 : PairRow s0 (D.coord 188)
pair0r188 = refl

pair0r189 : PairRow s0 (D.coord 189)
pair0r189 = refl

pair0r190 : PairRow s0 (D.coord 190)
pair0r190 = refl

pair0r191 : PairRow s0 (D.coord 191)
pair0r191 = refl

pair0r192 : PairRow s0 (D.coord 192)
pair0r192 = refl

pair0r193 : PairRow s0 (D.coord 193)
pair0r193 = refl

pair0r194 : PairRow s0 (D.coord 194)
pair0r194 = refl

pair0r195 : PairRow s0 (D.coord 195)
pair0r195 = refl

pair0r196 : PairRow s0 (D.coord 196)
pair0r196 = refl

pair0r197 : PairRow s0 (D.coord 197)
pair0r197 = refl

pair0r198 : PairRow s0 (D.coord 198)
pair0r198 = refl

pair0r199 : PairRow s0 (D.coord 199)
pair0r199 = refl

pair0r200 : PairRow s0 (D.coord 200)
pair0r200 = refl

pair0r201 : PairRow s0 (D.coord 201)
pair0r201 = refl

pair0r202 : PairRow s0 (D.coord 202)
pair0r202 = refl

pair0r203 : PairRow s0 (D.coord 203)
pair0r203 = refl

pair0r204 : PairRow s0 (D.coord 204)
pair0r204 = refl

pair0r205 : PairRow s0 (D.coord 205)
pair0r205 = refl

pair0r206 : PairRow s0 (D.coord 206)
pair0r206 = refl

pair0r207 : PairRow s0 (D.coord 207)
pair0r207 = refl

pair0r208 : PairRow s0 (D.coord 208)
pair0r208 = refl

pair0r209 : PairRow s0 (D.coord 209)
pair0r209 = refl

pair0r210 : PairRow s0 (D.coord 210)
pair0r210 = refl

pair0r211 : PairRow s0 (D.coord 211)
pair0r211 = refl

pair0r212 : PairRow s0 (D.coord 212)
pair0r212 = refl

pair0r213 : PairRow s0 (D.coord 213)
pair0r213 = refl

pair0r214 : PairRow s0 (D.coord 214)
pair0r214 = refl

pair0r215 : PairRow s0 (D.coord 215)
pair0r215 = refl

pair0r216 : PairRow s0 (D.coord 216)
pair0r216 = refl

pair0r217 : PairRow s0 (D.coord 217)
pair0r217 = refl

pair0r218 : PairRow s0 (D.coord 218)
pair0r218 = refl

pair0r219 : PairRow s0 (D.coord 219)
pair0r219 = refl

pair0r220 : PairRow s0 (D.coord 220)
pair0r220 = refl

pair0r221 : PairRow s0 (D.coord 221)
pair0r221 = refl

pair0r222 : PairRow s0 (D.coord 222)
pair0r222 = refl

pair0r223 : PairRow s0 (D.coord 223)
pair0r223 = refl

pair0r224 : PairRow s0 (D.coord 224)
pair0r224 = refl

pair0r225 : PairRow s0 (D.coord 225)
pair0r225 = refl

pair0r226 : PairRow s0 (D.coord 226)
pair0r226 = refl

pair0r227 : PairRow s0 (D.coord 227)
pair0r227 = refl

pair0r228 : PairRow s0 (D.coord 228)
pair0r228 = refl

pair0r229 : PairRow s0 (D.coord 229)
pair0r229 = refl

pair0r230 : PairRow s0 (D.coord 230)
pair0r230 = refl

pair0r231 : PairRow s0 (D.coord 231)
pair0r231 = refl

pair0r232 : PairRow s0 (D.coord 232)
pair0r232 = refl

pair0r233 : PairRow s0 (D.coord 233)
pair0r233 = refl

pair0r234 : PairRow s0 (D.coord 234)
pair0r234 = refl

pair0r235 : PairRow s0 (D.coord 235)
pair0r235 = refl

pair0r236 : PairRow s0 (D.coord 236)
pair0r236 = refl

pair0r237 : PairRow s0 (D.coord 237)
pair0r237 = refl

pair0r238 : PairRow s0 (D.coord 238)
pair0r238 = refl

pair0r239 : PairRow s0 (D.coord 239)
pair0r239 = refl

pair0r240 : PairRow s0 (D.coord 240)
pair0r240 = refl

pair0r241 : PairRow s0 (D.coord 241)
pair0r241 = refl

pair0r242 : PairRow s0 (D.coord 242)
pair0r242 = refl

pair0r243 : PairRow s0 (D.coord 243)
pair0r243 = refl

pair0r244 : PairRow s0 (D.coord 244)
pair0r244 = refl

pair0r245 : PairRow s0 (D.coord 245)
pair0r245 = refl

pair0r246 : PairRow s0 (D.coord 246)
pair0r246 = refl

pair0r247 : PairRow s0 (D.coord 247)
pair0r247 = refl

rows0 : AllP (PairRow s0) coordinates
rows0 =
  pair0r0 ∷ᵃ
  pair0r1 ∷ᵃ
  pair0r2 ∷ᵃ
  pair0r3 ∷ᵃ
  pair0r4 ∷ᵃ
  pair0r5 ∷ᵃ
  pair0r6 ∷ᵃ
  pair0r7 ∷ᵃ
  pair0r8 ∷ᵃ
  pair0r9 ∷ᵃ
  pair0r10 ∷ᵃ
  pair0r11 ∷ᵃ
  pair0r12 ∷ᵃ
  pair0r13 ∷ᵃ
  pair0r14 ∷ᵃ
  pair0r15 ∷ᵃ
  pair0r16 ∷ᵃ
  pair0r17 ∷ᵃ
  pair0r18 ∷ᵃ
  pair0r19 ∷ᵃ
  pair0r20 ∷ᵃ
  pair0r21 ∷ᵃ
  pair0r22 ∷ᵃ
  pair0r23 ∷ᵃ
  pair0r24 ∷ᵃ
  pair0r25 ∷ᵃ
  pair0r26 ∷ᵃ
  pair0r27 ∷ᵃ
  pair0r28 ∷ᵃ
  pair0r29 ∷ᵃ
  pair0r30 ∷ᵃ
  pair0r31 ∷ᵃ
  pair0r32 ∷ᵃ
  pair0r33 ∷ᵃ
  pair0r34 ∷ᵃ
  pair0r35 ∷ᵃ
  pair0r36 ∷ᵃ
  pair0r37 ∷ᵃ
  pair0r38 ∷ᵃ
  pair0r39 ∷ᵃ
  pair0r40 ∷ᵃ
  pair0r41 ∷ᵃ
  pair0r42 ∷ᵃ
  pair0r43 ∷ᵃ
  pair0r44 ∷ᵃ
  pair0r45 ∷ᵃ
  pair0r46 ∷ᵃ
  pair0r47 ∷ᵃ
  pair0r48 ∷ᵃ
  pair0r49 ∷ᵃ
  pair0r50 ∷ᵃ
  pair0r51 ∷ᵃ
  pair0r52 ∷ᵃ
  pair0r53 ∷ᵃ
  pair0r54 ∷ᵃ
  pair0r55 ∷ᵃ
  pair0r56 ∷ᵃ
  pair0r57 ∷ᵃ
  pair0r58 ∷ᵃ
  pair0r59 ∷ᵃ
  pair0r60 ∷ᵃ
  pair0r61 ∷ᵃ
  pair0r62 ∷ᵃ
  pair0r63 ∷ᵃ
  pair0r64 ∷ᵃ
  pair0r65 ∷ᵃ
  pair0r66 ∷ᵃ
  pair0r67 ∷ᵃ
  pair0r68 ∷ᵃ
  pair0r69 ∷ᵃ
  pair0r70 ∷ᵃ
  pair0r71 ∷ᵃ
  pair0r72 ∷ᵃ
  pair0r73 ∷ᵃ
  pair0r74 ∷ᵃ
  pair0r75 ∷ᵃ
  pair0r76 ∷ᵃ
  pair0r77 ∷ᵃ
  pair0r78 ∷ᵃ
  pair0r79 ∷ᵃ
  pair0r80 ∷ᵃ
  pair0r81 ∷ᵃ
  pair0r82 ∷ᵃ
  pair0r83 ∷ᵃ
  pair0r84 ∷ᵃ
  pair0r85 ∷ᵃ
  pair0r86 ∷ᵃ
  pair0r87 ∷ᵃ
  pair0r88 ∷ᵃ
  pair0r89 ∷ᵃ
  pair0r90 ∷ᵃ
  pair0r91 ∷ᵃ
  pair0r92 ∷ᵃ
  pair0r93 ∷ᵃ
  pair0r94 ∷ᵃ
  pair0r95 ∷ᵃ
  pair0r96 ∷ᵃ
  pair0r97 ∷ᵃ
  pair0r98 ∷ᵃ
  pair0r99 ∷ᵃ
  pair0r100 ∷ᵃ
  pair0r101 ∷ᵃ
  pair0r102 ∷ᵃ
  pair0r103 ∷ᵃ
  pair0r104 ∷ᵃ
  pair0r105 ∷ᵃ
  pair0r106 ∷ᵃ
  pair0r107 ∷ᵃ
  pair0r108 ∷ᵃ
  pair0r109 ∷ᵃ
  pair0r110 ∷ᵃ
  pair0r111 ∷ᵃ
  pair0r112 ∷ᵃ
  pair0r113 ∷ᵃ
  pair0r114 ∷ᵃ
  pair0r115 ∷ᵃ
  pair0r116 ∷ᵃ
  pair0r117 ∷ᵃ
  pair0r118 ∷ᵃ
  pair0r119 ∷ᵃ
  pair0r120 ∷ᵃ
  pair0r121 ∷ᵃ
  pair0r122 ∷ᵃ
  pair0r123 ∷ᵃ
  pair0r124 ∷ᵃ
  pair0r125 ∷ᵃ
  pair0r126 ∷ᵃ
  pair0r127 ∷ᵃ
  pair0r128 ∷ᵃ
  pair0r129 ∷ᵃ
  pair0r130 ∷ᵃ
  pair0r131 ∷ᵃ
  pair0r132 ∷ᵃ
  pair0r133 ∷ᵃ
  pair0r134 ∷ᵃ
  pair0r135 ∷ᵃ
  pair0r136 ∷ᵃ
  pair0r137 ∷ᵃ
  pair0r138 ∷ᵃ
  pair0r139 ∷ᵃ
  pair0r140 ∷ᵃ
  pair0r141 ∷ᵃ
  pair0r142 ∷ᵃ
  pair0r143 ∷ᵃ
  pair0r144 ∷ᵃ
  pair0r145 ∷ᵃ
  pair0r146 ∷ᵃ
  pair0r147 ∷ᵃ
  pair0r148 ∷ᵃ
  pair0r149 ∷ᵃ
  pair0r150 ∷ᵃ
  pair0r151 ∷ᵃ
  pair0r152 ∷ᵃ
  pair0r153 ∷ᵃ
  pair0r154 ∷ᵃ
  pair0r155 ∷ᵃ
  pair0r156 ∷ᵃ
  pair0r157 ∷ᵃ
  pair0r158 ∷ᵃ
  pair0r159 ∷ᵃ
  pair0r160 ∷ᵃ
  pair0r161 ∷ᵃ
  pair0r162 ∷ᵃ
  pair0r163 ∷ᵃ
  pair0r164 ∷ᵃ
  pair0r165 ∷ᵃ
  pair0r166 ∷ᵃ
  pair0r167 ∷ᵃ
  pair0r168 ∷ᵃ
  pair0r169 ∷ᵃ
  pair0r170 ∷ᵃ
  pair0r171 ∷ᵃ
  pair0r172 ∷ᵃ
  pair0r173 ∷ᵃ
  pair0r174 ∷ᵃ
  pair0r175 ∷ᵃ
  pair0r176 ∷ᵃ
  pair0r177 ∷ᵃ
  pair0r178 ∷ᵃ
  pair0r179 ∷ᵃ
  pair0r180 ∷ᵃ
  pair0r181 ∷ᵃ
  pair0r182 ∷ᵃ
  pair0r183 ∷ᵃ
  pair0r184 ∷ᵃ
  pair0r185 ∷ᵃ
  pair0r186 ∷ᵃ
  pair0r187 ∷ᵃ
  pair0r188 ∷ᵃ
  pair0r189 ∷ᵃ
  pair0r190 ∷ᵃ
  pair0r191 ∷ᵃ
  pair0r192 ∷ᵃ
  pair0r193 ∷ᵃ
  pair0r194 ∷ᵃ
  pair0r195 ∷ᵃ
  pair0r196 ∷ᵃ
  pair0r197 ∷ᵃ
  pair0r198 ∷ᵃ
  pair0r199 ∷ᵃ
  pair0r200 ∷ᵃ
  pair0r201 ∷ᵃ
  pair0r202 ∷ᵃ
  pair0r203 ∷ᵃ
  pair0r204 ∷ᵃ
  pair0r205 ∷ᵃ
  pair0r206 ∷ᵃ
  pair0r207 ∷ᵃ
  pair0r208 ∷ᵃ
  pair0r209 ∷ᵃ
  pair0r210 ∷ᵃ
  pair0r211 ∷ᵃ
  pair0r212 ∷ᵃ
  pair0r213 ∷ᵃ
  pair0r214 ∷ᵃ
  pair0r215 ∷ᵃ
  pair0r216 ∷ᵃ
  pair0r217 ∷ᵃ
  pair0r218 ∷ᵃ
  pair0r219 ∷ᵃ
  pair0r220 ∷ᵃ
  pair0r221 ∷ᵃ
  pair0r222 ∷ᵃ
  pair0r223 ∷ᵃ
  pair0r224 ∷ᵃ
  pair0r225 ∷ᵃ
  pair0r226 ∷ᵃ
  pair0r227 ∷ᵃ
  pair0r228 ∷ᵃ
  pair0r229 ∷ᵃ
  pair0r230 ∷ᵃ
  pair0r231 ∷ᵃ
  pair0r232 ∷ᵃ
  pair0r233 ∷ᵃ
  pair0r234 ∷ᵃ
  pair0r235 ∷ᵃ
  pair0r236 ∷ᵃ
  pair0r237 ∷ᵃ
  pair0r238 ∷ᵃ
  pair0r239 ∷ᵃ
  pair0r240 ∷ᵃ
  pair0r241 ∷ᵃ
  pair0r242 ∷ᵃ
  pair0r243 ∷ᵃ
  pair0r244 ∷ᵃ
  pair0r245 ∷ᵃ
  pair0r246 ∷ᵃ
  pair0r247 ∷ᵃ []ᵃ

pair1r0 : PairRow s1 (D.coord 0)
pair1r0 = refl

pair1r1 : PairRow s1 (D.coord 1)
pair1r1 = refl

pair1r2 : PairRow s1 (D.coord 2)
pair1r2 = refl

pair1r3 : PairRow s1 (D.coord 3)
pair1r3 = refl

pair1r4 : PairRow s1 (D.coord 4)
pair1r4 = refl

pair1r5 : PairRow s1 (D.coord 5)
pair1r5 = refl

pair1r6 : PairRow s1 (D.coord 6)
pair1r6 = refl

pair1r7 : PairRow s1 (D.coord 7)
pair1r7 = refl

pair1r8 : PairRow s1 (D.coord 8)
pair1r8 = refl

pair1r9 : PairRow s1 (D.coord 9)
pair1r9 = refl

pair1r10 : PairRow s1 (D.coord 10)
pair1r10 = refl

pair1r11 : PairRow s1 (D.coord 11)
pair1r11 = refl

pair1r12 : PairRow s1 (D.coord 12)
pair1r12 = refl

pair1r13 : PairRow s1 (D.coord 13)
pair1r13 = refl

pair1r14 : PairRow s1 (D.coord 14)
pair1r14 = refl

pair1r15 : PairRow s1 (D.coord 15)
pair1r15 = refl

pair1r16 : PairRow s1 (D.coord 16)
pair1r16 = refl

pair1r17 : PairRow s1 (D.coord 17)
pair1r17 = refl

pair1r18 : PairRow s1 (D.coord 18)
pair1r18 = refl

pair1r19 : PairRow s1 (D.coord 19)
pair1r19 = refl

pair1r20 : PairRow s1 (D.coord 20)
pair1r20 = refl

pair1r21 : PairRow s1 (D.coord 21)
pair1r21 = refl

pair1r22 : PairRow s1 (D.coord 22)
pair1r22 = refl

pair1r23 : PairRow s1 (D.coord 23)
pair1r23 = refl

pair1r24 : PairRow s1 (D.coord 24)
pair1r24 = refl

pair1r25 : PairRow s1 (D.coord 25)
pair1r25 = refl

pair1r26 : PairRow s1 (D.coord 26)
pair1r26 = refl

pair1r27 : PairRow s1 (D.coord 27)
pair1r27 = refl

pair1r28 : PairRow s1 (D.coord 28)
pair1r28 = refl

pair1r29 : PairRow s1 (D.coord 29)
pair1r29 = refl

pair1r30 : PairRow s1 (D.coord 30)
pair1r30 = refl

pair1r31 : PairRow s1 (D.coord 31)
pair1r31 = refl

pair1r32 : PairRow s1 (D.coord 32)
pair1r32 = refl

pair1r33 : PairRow s1 (D.coord 33)
pair1r33 = refl

pair1r34 : PairRow s1 (D.coord 34)
pair1r34 = refl

pair1r35 : PairRow s1 (D.coord 35)
pair1r35 = refl

pair1r36 : PairRow s1 (D.coord 36)
pair1r36 = refl

pair1r37 : PairRow s1 (D.coord 37)
pair1r37 = refl

pair1r38 : PairRow s1 (D.coord 38)
pair1r38 = refl

pair1r39 : PairRow s1 (D.coord 39)
pair1r39 = refl

pair1r40 : PairRow s1 (D.coord 40)
pair1r40 = refl

pair1r41 : PairRow s1 (D.coord 41)
pair1r41 = refl

pair1r42 : PairRow s1 (D.coord 42)
pair1r42 = refl

pair1r43 : PairRow s1 (D.coord 43)
pair1r43 = refl

pair1r44 : PairRow s1 (D.coord 44)
pair1r44 = refl

pair1r45 : PairRow s1 (D.coord 45)
pair1r45 = refl

pair1r46 : PairRow s1 (D.coord 46)
pair1r46 = refl

pair1r47 : PairRow s1 (D.coord 47)
pair1r47 = refl

pair1r48 : PairRow s1 (D.coord 48)
pair1r48 = refl

pair1r49 : PairRow s1 (D.coord 49)
pair1r49 = refl

pair1r50 : PairRow s1 (D.coord 50)
pair1r50 = refl

pair1r51 : PairRow s1 (D.coord 51)
pair1r51 = refl

pair1r52 : PairRow s1 (D.coord 52)
pair1r52 = refl

pair1r53 : PairRow s1 (D.coord 53)
pair1r53 = refl

pair1r54 : PairRow s1 (D.coord 54)
pair1r54 = refl

pair1r55 : PairRow s1 (D.coord 55)
pair1r55 = refl

pair1r56 : PairRow s1 (D.coord 56)
pair1r56 = refl

pair1r57 : PairRow s1 (D.coord 57)
pair1r57 = refl

pair1r58 : PairRow s1 (D.coord 58)
pair1r58 = refl

pair1r59 : PairRow s1 (D.coord 59)
pair1r59 = refl

pair1r60 : PairRow s1 (D.coord 60)
pair1r60 = refl

pair1r61 : PairRow s1 (D.coord 61)
pair1r61 = refl

pair1r62 : PairRow s1 (D.coord 62)
pair1r62 = refl

pair1r63 : PairRow s1 (D.coord 63)
pair1r63 = refl

pair1r64 : PairRow s1 (D.coord 64)
pair1r64 = refl

pair1r65 : PairRow s1 (D.coord 65)
pair1r65 = refl

pair1r66 : PairRow s1 (D.coord 66)
pair1r66 = refl

pair1r67 : PairRow s1 (D.coord 67)
pair1r67 = refl

pair1r68 : PairRow s1 (D.coord 68)
pair1r68 = refl

pair1r69 : PairRow s1 (D.coord 69)
pair1r69 = refl

pair1r70 : PairRow s1 (D.coord 70)
pair1r70 = refl

pair1r71 : PairRow s1 (D.coord 71)
pair1r71 = refl

pair1r72 : PairRow s1 (D.coord 72)
pair1r72 = refl

pair1r73 : PairRow s1 (D.coord 73)
pair1r73 = refl

pair1r74 : PairRow s1 (D.coord 74)
pair1r74 = refl

pair1r75 : PairRow s1 (D.coord 75)
pair1r75 = refl

pair1r76 : PairRow s1 (D.coord 76)
pair1r76 = refl

pair1r77 : PairRow s1 (D.coord 77)
pair1r77 = refl

pair1r78 : PairRow s1 (D.coord 78)
pair1r78 = refl

pair1r79 : PairRow s1 (D.coord 79)
pair1r79 = refl

pair1r80 : PairRow s1 (D.coord 80)
pair1r80 = refl

pair1r81 : PairRow s1 (D.coord 81)
pair1r81 = refl

pair1r82 : PairRow s1 (D.coord 82)
pair1r82 = refl

pair1r83 : PairRow s1 (D.coord 83)
pair1r83 = refl

pair1r84 : PairRow s1 (D.coord 84)
pair1r84 = refl

pair1r85 : PairRow s1 (D.coord 85)
pair1r85 = refl

pair1r86 : PairRow s1 (D.coord 86)
pair1r86 = refl

pair1r87 : PairRow s1 (D.coord 87)
pair1r87 = refl

pair1r88 : PairRow s1 (D.coord 88)
pair1r88 = refl

pair1r89 : PairRow s1 (D.coord 89)
pair1r89 = refl

pair1r90 : PairRow s1 (D.coord 90)
pair1r90 = refl

pair1r91 : PairRow s1 (D.coord 91)
pair1r91 = refl

pair1r92 : PairRow s1 (D.coord 92)
pair1r92 = refl

pair1r93 : PairRow s1 (D.coord 93)
pair1r93 = refl

pair1r94 : PairRow s1 (D.coord 94)
pair1r94 = refl

pair1r95 : PairRow s1 (D.coord 95)
pair1r95 = refl

pair1r96 : PairRow s1 (D.coord 96)
pair1r96 = refl

pair1r97 : PairRow s1 (D.coord 97)
pair1r97 = refl

pair1r98 : PairRow s1 (D.coord 98)
pair1r98 = refl

pair1r99 : PairRow s1 (D.coord 99)
pair1r99 = refl

pair1r100 : PairRow s1 (D.coord 100)
pair1r100 = refl

pair1r101 : PairRow s1 (D.coord 101)
pair1r101 = refl

pair1r102 : PairRow s1 (D.coord 102)
pair1r102 = refl

pair1r103 : PairRow s1 (D.coord 103)
pair1r103 = refl

pair1r104 : PairRow s1 (D.coord 104)
pair1r104 = refl

pair1r105 : PairRow s1 (D.coord 105)
pair1r105 = refl

pair1r106 : PairRow s1 (D.coord 106)
pair1r106 = refl

pair1r107 : PairRow s1 (D.coord 107)
pair1r107 = refl

pair1r108 : PairRow s1 (D.coord 108)
pair1r108 = refl

pair1r109 : PairRow s1 (D.coord 109)
pair1r109 = refl

pair1r110 : PairRow s1 (D.coord 110)
pair1r110 = refl

pair1r111 : PairRow s1 (D.coord 111)
pair1r111 = refl

pair1r112 : PairRow s1 (D.coord 112)
pair1r112 = refl

pair1r113 : PairRow s1 (D.coord 113)
pair1r113 = refl

pair1r114 : PairRow s1 (D.coord 114)
pair1r114 = refl

pair1r115 : PairRow s1 (D.coord 115)
pair1r115 = refl

pair1r116 : PairRow s1 (D.coord 116)
pair1r116 = refl

pair1r117 : PairRow s1 (D.coord 117)
pair1r117 = refl

pair1r118 : PairRow s1 (D.coord 118)
pair1r118 = refl

pair1r119 : PairRow s1 (D.coord 119)
pair1r119 = refl

pair1r120 : PairRow s1 (D.coord 120)
pair1r120 = refl

pair1r121 : PairRow s1 (D.coord 121)
pair1r121 = refl

pair1r122 : PairRow s1 (D.coord 122)
pair1r122 = refl

pair1r123 : PairRow s1 (D.coord 123)
pair1r123 = refl

pair1r124 : PairRow s1 (D.coord 124)
pair1r124 = refl

pair1r125 : PairRow s1 (D.coord 125)
pair1r125 = refl

pair1r126 : PairRow s1 (D.coord 126)
pair1r126 = refl

pair1r127 : PairRow s1 (D.coord 127)
pair1r127 = refl

pair1r128 : PairRow s1 (D.coord 128)
pair1r128 = refl

pair1r129 : PairRow s1 (D.coord 129)
pair1r129 = refl

pair1r130 : PairRow s1 (D.coord 130)
pair1r130 = refl

pair1r131 : PairRow s1 (D.coord 131)
pair1r131 = refl

pair1r132 : PairRow s1 (D.coord 132)
pair1r132 = refl

pair1r133 : PairRow s1 (D.coord 133)
pair1r133 = refl

pair1r134 : PairRow s1 (D.coord 134)
pair1r134 = refl

pair1r135 : PairRow s1 (D.coord 135)
pair1r135 = refl

pair1r136 : PairRow s1 (D.coord 136)
pair1r136 = refl

pair1r137 : PairRow s1 (D.coord 137)
pair1r137 = refl

pair1r138 : PairRow s1 (D.coord 138)
pair1r138 = refl

pair1r139 : PairRow s1 (D.coord 139)
pair1r139 = refl

pair1r140 : PairRow s1 (D.coord 140)
pair1r140 = refl

pair1r141 : PairRow s1 (D.coord 141)
pair1r141 = refl

pair1r142 : PairRow s1 (D.coord 142)
pair1r142 = refl

pair1r143 : PairRow s1 (D.coord 143)
pair1r143 = refl

pair1r144 : PairRow s1 (D.coord 144)
pair1r144 = refl

pair1r145 : PairRow s1 (D.coord 145)
pair1r145 = refl

pair1r146 : PairRow s1 (D.coord 146)
pair1r146 = refl

pair1r147 : PairRow s1 (D.coord 147)
pair1r147 = refl

pair1r148 : PairRow s1 (D.coord 148)
pair1r148 = refl

pair1r149 : PairRow s1 (D.coord 149)
pair1r149 = refl

pair1r150 : PairRow s1 (D.coord 150)
pair1r150 = refl

pair1r151 : PairRow s1 (D.coord 151)
pair1r151 = refl

pair1r152 : PairRow s1 (D.coord 152)
pair1r152 = refl

pair1r153 : PairRow s1 (D.coord 153)
pair1r153 = refl

pair1r154 : PairRow s1 (D.coord 154)
pair1r154 = refl

pair1r155 : PairRow s1 (D.coord 155)
pair1r155 = refl

pair1r156 : PairRow s1 (D.coord 156)
pair1r156 = refl

pair1r157 : PairRow s1 (D.coord 157)
pair1r157 = refl

pair1r158 : PairRow s1 (D.coord 158)
pair1r158 = refl

pair1r159 : PairRow s1 (D.coord 159)
pair1r159 = refl

pair1r160 : PairRow s1 (D.coord 160)
pair1r160 = refl

pair1r161 : PairRow s1 (D.coord 161)
pair1r161 = refl

pair1r162 : PairRow s1 (D.coord 162)
pair1r162 = refl

pair1r163 : PairRow s1 (D.coord 163)
pair1r163 = refl

pair1r164 : PairRow s1 (D.coord 164)
pair1r164 = refl

pair1r165 : PairRow s1 (D.coord 165)
pair1r165 = refl

pair1r166 : PairRow s1 (D.coord 166)
pair1r166 = refl

pair1r167 : PairRow s1 (D.coord 167)
pair1r167 = refl

pair1r168 : PairRow s1 (D.coord 168)
pair1r168 = refl

pair1r169 : PairRow s1 (D.coord 169)
pair1r169 = refl

pair1r170 : PairRow s1 (D.coord 170)
pair1r170 = refl

pair1r171 : PairRow s1 (D.coord 171)
pair1r171 = refl

pair1r172 : PairRow s1 (D.coord 172)
pair1r172 = refl

pair1r173 : PairRow s1 (D.coord 173)
pair1r173 = refl

pair1r174 : PairRow s1 (D.coord 174)
pair1r174 = refl

pair1r175 : PairRow s1 (D.coord 175)
pair1r175 = refl

pair1r176 : PairRow s1 (D.coord 176)
pair1r176 = refl

pair1r177 : PairRow s1 (D.coord 177)
pair1r177 = refl

pair1r178 : PairRow s1 (D.coord 178)
pair1r178 = refl

pair1r179 : PairRow s1 (D.coord 179)
pair1r179 = refl

pair1r180 : PairRow s1 (D.coord 180)
pair1r180 = refl

pair1r181 : PairRow s1 (D.coord 181)
pair1r181 = refl

pair1r182 : PairRow s1 (D.coord 182)
pair1r182 = refl

pair1r183 : PairRow s1 (D.coord 183)
pair1r183 = refl

pair1r184 : PairRow s1 (D.coord 184)
pair1r184 = refl

pair1r185 : PairRow s1 (D.coord 185)
pair1r185 = refl

pair1r186 : PairRow s1 (D.coord 186)
pair1r186 = refl

pair1r187 : PairRow s1 (D.coord 187)
pair1r187 = refl

pair1r188 : PairRow s1 (D.coord 188)
pair1r188 = refl

pair1r189 : PairRow s1 (D.coord 189)
pair1r189 = refl

pair1r190 : PairRow s1 (D.coord 190)
pair1r190 = refl

pair1r191 : PairRow s1 (D.coord 191)
pair1r191 = refl

pair1r192 : PairRow s1 (D.coord 192)
pair1r192 = refl

pair1r193 : PairRow s1 (D.coord 193)
pair1r193 = refl

pair1r194 : PairRow s1 (D.coord 194)
pair1r194 = refl

pair1r195 : PairRow s1 (D.coord 195)
pair1r195 = refl

pair1r196 : PairRow s1 (D.coord 196)
pair1r196 = refl

pair1r197 : PairRow s1 (D.coord 197)
pair1r197 = refl

pair1r198 : PairRow s1 (D.coord 198)
pair1r198 = refl

pair1r199 : PairRow s1 (D.coord 199)
pair1r199 = refl

pair1r200 : PairRow s1 (D.coord 200)
pair1r200 = refl

pair1r201 : PairRow s1 (D.coord 201)
pair1r201 = refl

pair1r202 : PairRow s1 (D.coord 202)
pair1r202 = refl

pair1r203 : PairRow s1 (D.coord 203)
pair1r203 = refl

pair1r204 : PairRow s1 (D.coord 204)
pair1r204 = refl

pair1r205 : PairRow s1 (D.coord 205)
pair1r205 = refl

pair1r206 : PairRow s1 (D.coord 206)
pair1r206 = refl

pair1r207 : PairRow s1 (D.coord 207)
pair1r207 = refl

pair1r208 : PairRow s1 (D.coord 208)
pair1r208 = refl

pair1r209 : PairRow s1 (D.coord 209)
pair1r209 = refl

pair1r210 : PairRow s1 (D.coord 210)
pair1r210 = refl

pair1r211 : PairRow s1 (D.coord 211)
pair1r211 = refl

pair1r212 : PairRow s1 (D.coord 212)
pair1r212 = refl

pair1r213 : PairRow s1 (D.coord 213)
pair1r213 = refl

pair1r214 : PairRow s1 (D.coord 214)
pair1r214 = refl

pair1r215 : PairRow s1 (D.coord 215)
pair1r215 = refl

pair1r216 : PairRow s1 (D.coord 216)
pair1r216 = refl

pair1r217 : PairRow s1 (D.coord 217)
pair1r217 = refl

pair1r218 : PairRow s1 (D.coord 218)
pair1r218 = refl

pair1r219 : PairRow s1 (D.coord 219)
pair1r219 = refl

pair1r220 : PairRow s1 (D.coord 220)
pair1r220 = refl

pair1r221 : PairRow s1 (D.coord 221)
pair1r221 = refl

pair1r222 : PairRow s1 (D.coord 222)
pair1r222 = refl

pair1r223 : PairRow s1 (D.coord 223)
pair1r223 = refl

pair1r224 : PairRow s1 (D.coord 224)
pair1r224 = refl

pair1r225 : PairRow s1 (D.coord 225)
pair1r225 = refl

pair1r226 : PairRow s1 (D.coord 226)
pair1r226 = refl

pair1r227 : PairRow s1 (D.coord 227)
pair1r227 = refl

pair1r228 : PairRow s1 (D.coord 228)
pair1r228 = refl

pair1r229 : PairRow s1 (D.coord 229)
pair1r229 = refl

pair1r230 : PairRow s1 (D.coord 230)
pair1r230 = refl

pair1r231 : PairRow s1 (D.coord 231)
pair1r231 = refl

pair1r232 : PairRow s1 (D.coord 232)
pair1r232 = refl

pair1r233 : PairRow s1 (D.coord 233)
pair1r233 = refl

pair1r234 : PairRow s1 (D.coord 234)
pair1r234 = refl

pair1r235 : PairRow s1 (D.coord 235)
pair1r235 = refl

pair1r236 : PairRow s1 (D.coord 236)
pair1r236 = refl

pair1r237 : PairRow s1 (D.coord 237)
pair1r237 = refl

pair1r238 : PairRow s1 (D.coord 238)
pair1r238 = refl

pair1r239 : PairRow s1 (D.coord 239)
pair1r239 = refl

pair1r240 : PairRow s1 (D.coord 240)
pair1r240 = refl

pair1r241 : PairRow s1 (D.coord 241)
pair1r241 = refl

pair1r242 : PairRow s1 (D.coord 242)
pair1r242 = refl

pair1r243 : PairRow s1 (D.coord 243)
pair1r243 = refl

pair1r244 : PairRow s1 (D.coord 244)
pair1r244 = refl

pair1r245 : PairRow s1 (D.coord 245)
pair1r245 = refl

pair1r246 : PairRow s1 (D.coord 246)
pair1r246 = refl

pair1r247 : PairRow s1 (D.coord 247)
pair1r247 = refl

rows1 : AllP (PairRow s1) coordinates
rows1 =
  pair1r0 ∷ᵃ
  pair1r1 ∷ᵃ
  pair1r2 ∷ᵃ
  pair1r3 ∷ᵃ
  pair1r4 ∷ᵃ
  pair1r5 ∷ᵃ
  pair1r6 ∷ᵃ
  pair1r7 ∷ᵃ
  pair1r8 ∷ᵃ
  pair1r9 ∷ᵃ
  pair1r10 ∷ᵃ
  pair1r11 ∷ᵃ
  pair1r12 ∷ᵃ
  pair1r13 ∷ᵃ
  pair1r14 ∷ᵃ
  pair1r15 ∷ᵃ
  pair1r16 ∷ᵃ
  pair1r17 ∷ᵃ
  pair1r18 ∷ᵃ
  pair1r19 ∷ᵃ
  pair1r20 ∷ᵃ
  pair1r21 ∷ᵃ
  pair1r22 ∷ᵃ
  pair1r23 ∷ᵃ
  pair1r24 ∷ᵃ
  pair1r25 ∷ᵃ
  pair1r26 ∷ᵃ
  pair1r27 ∷ᵃ
  pair1r28 ∷ᵃ
  pair1r29 ∷ᵃ
  pair1r30 ∷ᵃ
  pair1r31 ∷ᵃ
  pair1r32 ∷ᵃ
  pair1r33 ∷ᵃ
  pair1r34 ∷ᵃ
  pair1r35 ∷ᵃ
  pair1r36 ∷ᵃ
  pair1r37 ∷ᵃ
  pair1r38 ∷ᵃ
  pair1r39 ∷ᵃ
  pair1r40 ∷ᵃ
  pair1r41 ∷ᵃ
  pair1r42 ∷ᵃ
  pair1r43 ∷ᵃ
  pair1r44 ∷ᵃ
  pair1r45 ∷ᵃ
  pair1r46 ∷ᵃ
  pair1r47 ∷ᵃ
  pair1r48 ∷ᵃ
  pair1r49 ∷ᵃ
  pair1r50 ∷ᵃ
  pair1r51 ∷ᵃ
  pair1r52 ∷ᵃ
  pair1r53 ∷ᵃ
  pair1r54 ∷ᵃ
  pair1r55 ∷ᵃ
  pair1r56 ∷ᵃ
  pair1r57 ∷ᵃ
  pair1r58 ∷ᵃ
  pair1r59 ∷ᵃ
  pair1r60 ∷ᵃ
  pair1r61 ∷ᵃ
  pair1r62 ∷ᵃ
  pair1r63 ∷ᵃ
  pair1r64 ∷ᵃ
  pair1r65 ∷ᵃ
  pair1r66 ∷ᵃ
  pair1r67 ∷ᵃ
  pair1r68 ∷ᵃ
  pair1r69 ∷ᵃ
  pair1r70 ∷ᵃ
  pair1r71 ∷ᵃ
  pair1r72 ∷ᵃ
  pair1r73 ∷ᵃ
  pair1r74 ∷ᵃ
  pair1r75 ∷ᵃ
  pair1r76 ∷ᵃ
  pair1r77 ∷ᵃ
  pair1r78 ∷ᵃ
  pair1r79 ∷ᵃ
  pair1r80 ∷ᵃ
  pair1r81 ∷ᵃ
  pair1r82 ∷ᵃ
  pair1r83 ∷ᵃ
  pair1r84 ∷ᵃ
  pair1r85 ∷ᵃ
  pair1r86 ∷ᵃ
  pair1r87 ∷ᵃ
  pair1r88 ∷ᵃ
  pair1r89 ∷ᵃ
  pair1r90 ∷ᵃ
  pair1r91 ∷ᵃ
  pair1r92 ∷ᵃ
  pair1r93 ∷ᵃ
  pair1r94 ∷ᵃ
  pair1r95 ∷ᵃ
  pair1r96 ∷ᵃ
  pair1r97 ∷ᵃ
  pair1r98 ∷ᵃ
  pair1r99 ∷ᵃ
  pair1r100 ∷ᵃ
  pair1r101 ∷ᵃ
  pair1r102 ∷ᵃ
  pair1r103 ∷ᵃ
  pair1r104 ∷ᵃ
  pair1r105 ∷ᵃ
  pair1r106 ∷ᵃ
  pair1r107 ∷ᵃ
  pair1r108 ∷ᵃ
  pair1r109 ∷ᵃ
  pair1r110 ∷ᵃ
  pair1r111 ∷ᵃ
  pair1r112 ∷ᵃ
  pair1r113 ∷ᵃ
  pair1r114 ∷ᵃ
  pair1r115 ∷ᵃ
  pair1r116 ∷ᵃ
  pair1r117 ∷ᵃ
  pair1r118 ∷ᵃ
  pair1r119 ∷ᵃ
  pair1r120 ∷ᵃ
  pair1r121 ∷ᵃ
  pair1r122 ∷ᵃ
  pair1r123 ∷ᵃ
  pair1r124 ∷ᵃ
  pair1r125 ∷ᵃ
  pair1r126 ∷ᵃ
  pair1r127 ∷ᵃ
  pair1r128 ∷ᵃ
  pair1r129 ∷ᵃ
  pair1r130 ∷ᵃ
  pair1r131 ∷ᵃ
  pair1r132 ∷ᵃ
  pair1r133 ∷ᵃ
  pair1r134 ∷ᵃ
  pair1r135 ∷ᵃ
  pair1r136 ∷ᵃ
  pair1r137 ∷ᵃ
  pair1r138 ∷ᵃ
  pair1r139 ∷ᵃ
  pair1r140 ∷ᵃ
  pair1r141 ∷ᵃ
  pair1r142 ∷ᵃ
  pair1r143 ∷ᵃ
  pair1r144 ∷ᵃ
  pair1r145 ∷ᵃ
  pair1r146 ∷ᵃ
  pair1r147 ∷ᵃ
  pair1r148 ∷ᵃ
  pair1r149 ∷ᵃ
  pair1r150 ∷ᵃ
  pair1r151 ∷ᵃ
  pair1r152 ∷ᵃ
  pair1r153 ∷ᵃ
  pair1r154 ∷ᵃ
  pair1r155 ∷ᵃ
  pair1r156 ∷ᵃ
  pair1r157 ∷ᵃ
  pair1r158 ∷ᵃ
  pair1r159 ∷ᵃ
  pair1r160 ∷ᵃ
  pair1r161 ∷ᵃ
  pair1r162 ∷ᵃ
  pair1r163 ∷ᵃ
  pair1r164 ∷ᵃ
  pair1r165 ∷ᵃ
  pair1r166 ∷ᵃ
  pair1r167 ∷ᵃ
  pair1r168 ∷ᵃ
  pair1r169 ∷ᵃ
  pair1r170 ∷ᵃ
  pair1r171 ∷ᵃ
  pair1r172 ∷ᵃ
  pair1r173 ∷ᵃ
  pair1r174 ∷ᵃ
  pair1r175 ∷ᵃ
  pair1r176 ∷ᵃ
  pair1r177 ∷ᵃ
  pair1r178 ∷ᵃ
  pair1r179 ∷ᵃ
  pair1r180 ∷ᵃ
  pair1r181 ∷ᵃ
  pair1r182 ∷ᵃ
  pair1r183 ∷ᵃ
  pair1r184 ∷ᵃ
  pair1r185 ∷ᵃ
  pair1r186 ∷ᵃ
  pair1r187 ∷ᵃ
  pair1r188 ∷ᵃ
  pair1r189 ∷ᵃ
  pair1r190 ∷ᵃ
  pair1r191 ∷ᵃ
  pair1r192 ∷ᵃ
  pair1r193 ∷ᵃ
  pair1r194 ∷ᵃ
  pair1r195 ∷ᵃ
  pair1r196 ∷ᵃ
  pair1r197 ∷ᵃ
  pair1r198 ∷ᵃ
  pair1r199 ∷ᵃ
  pair1r200 ∷ᵃ
  pair1r201 ∷ᵃ
  pair1r202 ∷ᵃ
  pair1r203 ∷ᵃ
  pair1r204 ∷ᵃ
  pair1r205 ∷ᵃ
  pair1r206 ∷ᵃ
  pair1r207 ∷ᵃ
  pair1r208 ∷ᵃ
  pair1r209 ∷ᵃ
  pair1r210 ∷ᵃ
  pair1r211 ∷ᵃ
  pair1r212 ∷ᵃ
  pair1r213 ∷ᵃ
  pair1r214 ∷ᵃ
  pair1r215 ∷ᵃ
  pair1r216 ∷ᵃ
  pair1r217 ∷ᵃ
  pair1r218 ∷ᵃ
  pair1r219 ∷ᵃ
  pair1r220 ∷ᵃ
  pair1r221 ∷ᵃ
  pair1r222 ∷ᵃ
  pair1r223 ∷ᵃ
  pair1r224 ∷ᵃ
  pair1r225 ∷ᵃ
  pair1r226 ∷ᵃ
  pair1r227 ∷ᵃ
  pair1r228 ∷ᵃ
  pair1r229 ∷ᵃ
  pair1r230 ∷ᵃ
  pair1r231 ∷ᵃ
  pair1r232 ∷ᵃ
  pair1r233 ∷ᵃ
  pair1r234 ∷ᵃ
  pair1r235 ∷ᵃ
  pair1r236 ∷ᵃ
  pair1r237 ∷ᵃ
  pair1r238 ∷ᵃ
  pair1r239 ∷ᵃ
  pair1r240 ∷ᵃ
  pair1r241 ∷ᵃ
  pair1r242 ∷ᵃ
  pair1r243 ∷ᵃ
  pair1r244 ∷ᵃ
  pair1r245 ∷ᵃ
  pair1r246 ∷ᵃ
  pair1r247 ∷ᵃ []ᵃ

pair2r0 : PairRow s2 (D.coord 0)
pair2r0 = refl

pair2r1 : PairRow s2 (D.coord 1)
pair2r1 = refl

pair2r2 : PairRow s2 (D.coord 2)
pair2r2 = refl

pair2r3 : PairRow s2 (D.coord 3)
pair2r3 = refl

pair2r4 : PairRow s2 (D.coord 4)
pair2r4 = refl

pair2r5 : PairRow s2 (D.coord 5)
pair2r5 = refl

pair2r6 : PairRow s2 (D.coord 6)
pair2r6 = refl

pair2r7 : PairRow s2 (D.coord 7)
pair2r7 = refl

pair2r8 : PairRow s2 (D.coord 8)
pair2r8 = refl

pair2r9 : PairRow s2 (D.coord 9)
pair2r9 = refl

pair2r10 : PairRow s2 (D.coord 10)
pair2r10 = refl

pair2r11 : PairRow s2 (D.coord 11)
pair2r11 = refl

pair2r12 : PairRow s2 (D.coord 12)
pair2r12 = refl

pair2r13 : PairRow s2 (D.coord 13)
pair2r13 = refl

pair2r14 : PairRow s2 (D.coord 14)
pair2r14 = refl

pair2r15 : PairRow s2 (D.coord 15)
pair2r15 = refl

pair2r16 : PairRow s2 (D.coord 16)
pair2r16 = refl

pair2r17 : PairRow s2 (D.coord 17)
pair2r17 = refl

pair2r18 : PairRow s2 (D.coord 18)
pair2r18 = refl

pair2r19 : PairRow s2 (D.coord 19)
pair2r19 = refl

pair2r20 : PairRow s2 (D.coord 20)
pair2r20 = refl

pair2r21 : PairRow s2 (D.coord 21)
pair2r21 = refl

pair2r22 : PairRow s2 (D.coord 22)
pair2r22 = refl

pair2r23 : PairRow s2 (D.coord 23)
pair2r23 = refl

pair2r24 : PairRow s2 (D.coord 24)
pair2r24 = refl

pair2r25 : PairRow s2 (D.coord 25)
pair2r25 = refl

pair2r26 : PairRow s2 (D.coord 26)
pair2r26 = refl

pair2r27 : PairRow s2 (D.coord 27)
pair2r27 = refl

pair2r28 : PairRow s2 (D.coord 28)
pair2r28 = refl

pair2r29 : PairRow s2 (D.coord 29)
pair2r29 = refl

pair2r30 : PairRow s2 (D.coord 30)
pair2r30 = refl

pair2r31 : PairRow s2 (D.coord 31)
pair2r31 = refl

pair2r32 : PairRow s2 (D.coord 32)
pair2r32 = refl

pair2r33 : PairRow s2 (D.coord 33)
pair2r33 = refl

pair2r34 : PairRow s2 (D.coord 34)
pair2r34 = refl

pair2r35 : PairRow s2 (D.coord 35)
pair2r35 = refl

pair2r36 : PairRow s2 (D.coord 36)
pair2r36 = refl

pair2r37 : PairRow s2 (D.coord 37)
pair2r37 = refl

pair2r38 : PairRow s2 (D.coord 38)
pair2r38 = refl

pair2r39 : PairRow s2 (D.coord 39)
pair2r39 = refl

pair2r40 : PairRow s2 (D.coord 40)
pair2r40 = refl

pair2r41 : PairRow s2 (D.coord 41)
pair2r41 = refl

pair2r42 : PairRow s2 (D.coord 42)
pair2r42 = refl

pair2r43 : PairRow s2 (D.coord 43)
pair2r43 = refl

pair2r44 : PairRow s2 (D.coord 44)
pair2r44 = refl

pair2r45 : PairRow s2 (D.coord 45)
pair2r45 = refl

pair2r46 : PairRow s2 (D.coord 46)
pair2r46 = refl

pair2r47 : PairRow s2 (D.coord 47)
pair2r47 = refl

pair2r48 : PairRow s2 (D.coord 48)
pair2r48 = refl

pair2r49 : PairRow s2 (D.coord 49)
pair2r49 = refl

pair2r50 : PairRow s2 (D.coord 50)
pair2r50 = refl

pair2r51 : PairRow s2 (D.coord 51)
pair2r51 = refl

pair2r52 : PairRow s2 (D.coord 52)
pair2r52 = refl

pair2r53 : PairRow s2 (D.coord 53)
pair2r53 = refl

pair2r54 : PairRow s2 (D.coord 54)
pair2r54 = refl

pair2r55 : PairRow s2 (D.coord 55)
pair2r55 = refl

pair2r56 : PairRow s2 (D.coord 56)
pair2r56 = refl

pair2r57 : PairRow s2 (D.coord 57)
pair2r57 = refl

pair2r58 : PairRow s2 (D.coord 58)
pair2r58 = refl

pair2r59 : PairRow s2 (D.coord 59)
pair2r59 = refl

pair2r60 : PairRow s2 (D.coord 60)
pair2r60 = refl

pair2r61 : PairRow s2 (D.coord 61)
pair2r61 = refl

pair2r62 : PairRow s2 (D.coord 62)
pair2r62 = refl

pair2r63 : PairRow s2 (D.coord 63)
pair2r63 = refl

pair2r64 : PairRow s2 (D.coord 64)
pair2r64 = refl

pair2r65 : PairRow s2 (D.coord 65)
pair2r65 = refl

pair2r66 : PairRow s2 (D.coord 66)
pair2r66 = refl

pair2r67 : PairRow s2 (D.coord 67)
pair2r67 = refl

pair2r68 : PairRow s2 (D.coord 68)
pair2r68 = refl

pair2r69 : PairRow s2 (D.coord 69)
pair2r69 = refl

pair2r70 : PairRow s2 (D.coord 70)
pair2r70 = refl

pair2r71 : PairRow s2 (D.coord 71)
pair2r71 = refl

pair2r72 : PairRow s2 (D.coord 72)
pair2r72 = refl

pair2r73 : PairRow s2 (D.coord 73)
pair2r73 = refl

pair2r74 : PairRow s2 (D.coord 74)
pair2r74 = refl

pair2r75 : PairRow s2 (D.coord 75)
pair2r75 = refl

pair2r76 : PairRow s2 (D.coord 76)
pair2r76 = refl

pair2r77 : PairRow s2 (D.coord 77)
pair2r77 = refl

pair2r78 : PairRow s2 (D.coord 78)
pair2r78 = refl

pair2r79 : PairRow s2 (D.coord 79)
pair2r79 = refl

pair2r80 : PairRow s2 (D.coord 80)
pair2r80 = refl

pair2r81 : PairRow s2 (D.coord 81)
pair2r81 = refl

pair2r82 : PairRow s2 (D.coord 82)
pair2r82 = refl

pair2r83 : PairRow s2 (D.coord 83)
pair2r83 = refl

pair2r84 : PairRow s2 (D.coord 84)
pair2r84 = refl

pair2r85 : PairRow s2 (D.coord 85)
pair2r85 = refl

pair2r86 : PairRow s2 (D.coord 86)
pair2r86 = refl

pair2r87 : PairRow s2 (D.coord 87)
pair2r87 = refl

pair2r88 : PairRow s2 (D.coord 88)
pair2r88 = refl

pair2r89 : PairRow s2 (D.coord 89)
pair2r89 = refl

pair2r90 : PairRow s2 (D.coord 90)
pair2r90 = refl

pair2r91 : PairRow s2 (D.coord 91)
pair2r91 = refl

pair2r92 : PairRow s2 (D.coord 92)
pair2r92 = refl

pair2r93 : PairRow s2 (D.coord 93)
pair2r93 = refl

pair2r94 : PairRow s2 (D.coord 94)
pair2r94 = refl

pair2r95 : PairRow s2 (D.coord 95)
pair2r95 = refl

pair2r96 : PairRow s2 (D.coord 96)
pair2r96 = refl

pair2r97 : PairRow s2 (D.coord 97)
pair2r97 = refl

pair2r98 : PairRow s2 (D.coord 98)
pair2r98 = refl

pair2r99 : PairRow s2 (D.coord 99)
pair2r99 = refl

pair2r100 : PairRow s2 (D.coord 100)
pair2r100 = refl

pair2r101 : PairRow s2 (D.coord 101)
pair2r101 = refl

pair2r102 : PairRow s2 (D.coord 102)
pair2r102 = refl

pair2r103 : PairRow s2 (D.coord 103)
pair2r103 = refl

pair2r104 : PairRow s2 (D.coord 104)
pair2r104 = refl

pair2r105 : PairRow s2 (D.coord 105)
pair2r105 = refl

pair2r106 : PairRow s2 (D.coord 106)
pair2r106 = refl

pair2r107 : PairRow s2 (D.coord 107)
pair2r107 = refl

pair2r108 : PairRow s2 (D.coord 108)
pair2r108 = refl

pair2r109 : PairRow s2 (D.coord 109)
pair2r109 = refl

pair2r110 : PairRow s2 (D.coord 110)
pair2r110 = refl

pair2r111 : PairRow s2 (D.coord 111)
pair2r111 = refl

pair2r112 : PairRow s2 (D.coord 112)
pair2r112 = refl

pair2r113 : PairRow s2 (D.coord 113)
pair2r113 = refl

pair2r114 : PairRow s2 (D.coord 114)
pair2r114 = refl

pair2r115 : PairRow s2 (D.coord 115)
pair2r115 = refl

pair2r116 : PairRow s2 (D.coord 116)
pair2r116 = refl

pair2r117 : PairRow s2 (D.coord 117)
pair2r117 = refl

pair2r118 : PairRow s2 (D.coord 118)
pair2r118 = refl

pair2r119 : PairRow s2 (D.coord 119)
pair2r119 = refl

pair2r120 : PairRow s2 (D.coord 120)
pair2r120 = refl

pair2r121 : PairRow s2 (D.coord 121)
pair2r121 = refl

pair2r122 : PairRow s2 (D.coord 122)
pair2r122 = refl

pair2r123 : PairRow s2 (D.coord 123)
pair2r123 = refl

pair2r124 : PairRow s2 (D.coord 124)
pair2r124 = refl

pair2r125 : PairRow s2 (D.coord 125)
pair2r125 = refl

pair2r126 : PairRow s2 (D.coord 126)
pair2r126 = refl

pair2r127 : PairRow s2 (D.coord 127)
pair2r127 = refl

pair2r128 : PairRow s2 (D.coord 128)
pair2r128 = refl

pair2r129 : PairRow s2 (D.coord 129)
pair2r129 = refl

pair2r130 : PairRow s2 (D.coord 130)
pair2r130 = refl

pair2r131 : PairRow s2 (D.coord 131)
pair2r131 = refl

pair2r132 : PairRow s2 (D.coord 132)
pair2r132 = refl

pair2r133 : PairRow s2 (D.coord 133)
pair2r133 = refl

pair2r134 : PairRow s2 (D.coord 134)
pair2r134 = refl

pair2r135 : PairRow s2 (D.coord 135)
pair2r135 = refl

pair2r136 : PairRow s2 (D.coord 136)
pair2r136 = refl

pair2r137 : PairRow s2 (D.coord 137)
pair2r137 = refl

pair2r138 : PairRow s2 (D.coord 138)
pair2r138 = refl

pair2r139 : PairRow s2 (D.coord 139)
pair2r139 = refl

pair2r140 : PairRow s2 (D.coord 140)
pair2r140 = refl

pair2r141 : PairRow s2 (D.coord 141)
pair2r141 = refl

pair2r142 : PairRow s2 (D.coord 142)
pair2r142 = refl

pair2r143 : PairRow s2 (D.coord 143)
pair2r143 = refl

pair2r144 : PairRow s2 (D.coord 144)
pair2r144 = refl

pair2r145 : PairRow s2 (D.coord 145)
pair2r145 = refl

pair2r146 : PairRow s2 (D.coord 146)
pair2r146 = refl

pair2r147 : PairRow s2 (D.coord 147)
pair2r147 = refl

pair2r148 : PairRow s2 (D.coord 148)
pair2r148 = refl

pair2r149 : PairRow s2 (D.coord 149)
pair2r149 = refl

pair2r150 : PairRow s2 (D.coord 150)
pair2r150 = refl

pair2r151 : PairRow s2 (D.coord 151)
pair2r151 = refl

pair2r152 : PairRow s2 (D.coord 152)
pair2r152 = refl

pair2r153 : PairRow s2 (D.coord 153)
pair2r153 = refl

pair2r154 : PairRow s2 (D.coord 154)
pair2r154 = refl

pair2r155 : PairRow s2 (D.coord 155)
pair2r155 = refl

pair2r156 : PairRow s2 (D.coord 156)
pair2r156 = refl

pair2r157 : PairRow s2 (D.coord 157)
pair2r157 = refl

pair2r158 : PairRow s2 (D.coord 158)
pair2r158 = refl

pair2r159 : PairRow s2 (D.coord 159)
pair2r159 = refl

pair2r160 : PairRow s2 (D.coord 160)
pair2r160 = refl

pair2r161 : PairRow s2 (D.coord 161)
pair2r161 = refl

pair2r162 : PairRow s2 (D.coord 162)
pair2r162 = refl

pair2r163 : PairRow s2 (D.coord 163)
pair2r163 = refl

pair2r164 : PairRow s2 (D.coord 164)
pair2r164 = refl

pair2r165 : PairRow s2 (D.coord 165)
pair2r165 = refl

pair2r166 : PairRow s2 (D.coord 166)
pair2r166 = refl

pair2r167 : PairRow s2 (D.coord 167)
pair2r167 = refl

pair2r168 : PairRow s2 (D.coord 168)
pair2r168 = refl

pair2r169 : PairRow s2 (D.coord 169)
pair2r169 = refl

pair2r170 : PairRow s2 (D.coord 170)
pair2r170 = refl

pair2r171 : PairRow s2 (D.coord 171)
pair2r171 = refl

pair2r172 : PairRow s2 (D.coord 172)
pair2r172 = refl

pair2r173 : PairRow s2 (D.coord 173)
pair2r173 = refl

pair2r174 : PairRow s2 (D.coord 174)
pair2r174 = refl

pair2r175 : PairRow s2 (D.coord 175)
pair2r175 = refl

pair2r176 : PairRow s2 (D.coord 176)
pair2r176 = refl

pair2r177 : PairRow s2 (D.coord 177)
pair2r177 = refl

pair2r178 : PairRow s2 (D.coord 178)
pair2r178 = refl

pair2r179 : PairRow s2 (D.coord 179)
pair2r179 = refl

pair2r180 : PairRow s2 (D.coord 180)
pair2r180 = refl

pair2r181 : PairRow s2 (D.coord 181)
pair2r181 = refl

pair2r182 : PairRow s2 (D.coord 182)
pair2r182 = refl

pair2r183 : PairRow s2 (D.coord 183)
pair2r183 = refl

pair2r184 : PairRow s2 (D.coord 184)
pair2r184 = refl

pair2r185 : PairRow s2 (D.coord 185)
pair2r185 = refl

pair2r186 : PairRow s2 (D.coord 186)
pair2r186 = refl

pair2r187 : PairRow s2 (D.coord 187)
pair2r187 = refl

pair2r188 : PairRow s2 (D.coord 188)
pair2r188 = refl

pair2r189 : PairRow s2 (D.coord 189)
pair2r189 = refl

pair2r190 : PairRow s2 (D.coord 190)
pair2r190 = refl

pair2r191 : PairRow s2 (D.coord 191)
pair2r191 = refl

pair2r192 : PairRow s2 (D.coord 192)
pair2r192 = refl

pair2r193 : PairRow s2 (D.coord 193)
pair2r193 = refl

pair2r194 : PairRow s2 (D.coord 194)
pair2r194 = refl

pair2r195 : PairRow s2 (D.coord 195)
pair2r195 = refl

pair2r196 : PairRow s2 (D.coord 196)
pair2r196 = refl

pair2r197 : PairRow s2 (D.coord 197)
pair2r197 = refl

pair2r198 : PairRow s2 (D.coord 198)
pair2r198 = refl

pair2r199 : PairRow s2 (D.coord 199)
pair2r199 = refl

pair2r200 : PairRow s2 (D.coord 200)
pair2r200 = refl

pair2r201 : PairRow s2 (D.coord 201)
pair2r201 = refl

pair2r202 : PairRow s2 (D.coord 202)
pair2r202 = refl

pair2r203 : PairRow s2 (D.coord 203)
pair2r203 = refl

pair2r204 : PairRow s2 (D.coord 204)
pair2r204 = refl

pair2r205 : PairRow s2 (D.coord 205)
pair2r205 = refl

pair2r206 : PairRow s2 (D.coord 206)
pair2r206 = refl

pair2r207 : PairRow s2 (D.coord 207)
pair2r207 = refl

pair2r208 : PairRow s2 (D.coord 208)
pair2r208 = refl

pair2r209 : PairRow s2 (D.coord 209)
pair2r209 = refl

pair2r210 : PairRow s2 (D.coord 210)
pair2r210 = refl

pair2r211 : PairRow s2 (D.coord 211)
pair2r211 = refl

pair2r212 : PairRow s2 (D.coord 212)
pair2r212 = refl

pair2r213 : PairRow s2 (D.coord 213)
pair2r213 = refl

pair2r214 : PairRow s2 (D.coord 214)
pair2r214 = refl

pair2r215 : PairRow s2 (D.coord 215)
pair2r215 = refl

pair2r216 : PairRow s2 (D.coord 216)
pair2r216 = refl

pair2r217 : PairRow s2 (D.coord 217)
pair2r217 = refl

pair2r218 : PairRow s2 (D.coord 218)
pair2r218 = refl

pair2r219 : PairRow s2 (D.coord 219)
pair2r219 = refl

pair2r220 : PairRow s2 (D.coord 220)
pair2r220 = refl

pair2r221 : PairRow s2 (D.coord 221)
pair2r221 = refl

pair2r222 : PairRow s2 (D.coord 222)
pair2r222 = refl

pair2r223 : PairRow s2 (D.coord 223)
pair2r223 = refl

pair2r224 : PairRow s2 (D.coord 224)
pair2r224 = refl

pair2r225 : PairRow s2 (D.coord 225)
pair2r225 = refl

pair2r226 : PairRow s2 (D.coord 226)
pair2r226 = refl

pair2r227 : PairRow s2 (D.coord 227)
pair2r227 = refl

pair2r228 : PairRow s2 (D.coord 228)
pair2r228 = refl

pair2r229 : PairRow s2 (D.coord 229)
pair2r229 = refl

pair2r230 : PairRow s2 (D.coord 230)
pair2r230 = refl

pair2r231 : PairRow s2 (D.coord 231)
pair2r231 = refl

pair2r232 : PairRow s2 (D.coord 232)
pair2r232 = refl

pair2r233 : PairRow s2 (D.coord 233)
pair2r233 = refl

pair2r234 : PairRow s2 (D.coord 234)
pair2r234 = refl

pair2r235 : PairRow s2 (D.coord 235)
pair2r235 = refl

pair2r236 : PairRow s2 (D.coord 236)
pair2r236 = refl

pair2r237 : PairRow s2 (D.coord 237)
pair2r237 = refl

pair2r238 : PairRow s2 (D.coord 238)
pair2r238 = refl

pair2r239 : PairRow s2 (D.coord 239)
pair2r239 = refl

pair2r240 : PairRow s2 (D.coord 240)
pair2r240 = refl

pair2r241 : PairRow s2 (D.coord 241)
pair2r241 = refl

pair2r242 : PairRow s2 (D.coord 242)
pair2r242 = refl

pair2r243 : PairRow s2 (D.coord 243)
pair2r243 = refl

pair2r244 : PairRow s2 (D.coord 244)
pair2r244 = refl

pair2r245 : PairRow s2 (D.coord 245)
pair2r245 = refl

pair2r246 : PairRow s2 (D.coord 246)
pair2r246 = refl

pair2r247 : PairRow s2 (D.coord 247)
pair2r247 = refl

rows2 : AllP (PairRow s2) coordinates
rows2 =
  pair2r0 ∷ᵃ
  pair2r1 ∷ᵃ
  pair2r2 ∷ᵃ
  pair2r3 ∷ᵃ
  pair2r4 ∷ᵃ
  pair2r5 ∷ᵃ
  pair2r6 ∷ᵃ
  pair2r7 ∷ᵃ
  pair2r8 ∷ᵃ
  pair2r9 ∷ᵃ
  pair2r10 ∷ᵃ
  pair2r11 ∷ᵃ
  pair2r12 ∷ᵃ
  pair2r13 ∷ᵃ
  pair2r14 ∷ᵃ
  pair2r15 ∷ᵃ
  pair2r16 ∷ᵃ
  pair2r17 ∷ᵃ
  pair2r18 ∷ᵃ
  pair2r19 ∷ᵃ
  pair2r20 ∷ᵃ
  pair2r21 ∷ᵃ
  pair2r22 ∷ᵃ
  pair2r23 ∷ᵃ
  pair2r24 ∷ᵃ
  pair2r25 ∷ᵃ
  pair2r26 ∷ᵃ
  pair2r27 ∷ᵃ
  pair2r28 ∷ᵃ
  pair2r29 ∷ᵃ
  pair2r30 ∷ᵃ
  pair2r31 ∷ᵃ
  pair2r32 ∷ᵃ
  pair2r33 ∷ᵃ
  pair2r34 ∷ᵃ
  pair2r35 ∷ᵃ
  pair2r36 ∷ᵃ
  pair2r37 ∷ᵃ
  pair2r38 ∷ᵃ
  pair2r39 ∷ᵃ
  pair2r40 ∷ᵃ
  pair2r41 ∷ᵃ
  pair2r42 ∷ᵃ
  pair2r43 ∷ᵃ
  pair2r44 ∷ᵃ
  pair2r45 ∷ᵃ
  pair2r46 ∷ᵃ
  pair2r47 ∷ᵃ
  pair2r48 ∷ᵃ
  pair2r49 ∷ᵃ
  pair2r50 ∷ᵃ
  pair2r51 ∷ᵃ
  pair2r52 ∷ᵃ
  pair2r53 ∷ᵃ
  pair2r54 ∷ᵃ
  pair2r55 ∷ᵃ
  pair2r56 ∷ᵃ
  pair2r57 ∷ᵃ
  pair2r58 ∷ᵃ
  pair2r59 ∷ᵃ
  pair2r60 ∷ᵃ
  pair2r61 ∷ᵃ
  pair2r62 ∷ᵃ
  pair2r63 ∷ᵃ
  pair2r64 ∷ᵃ
  pair2r65 ∷ᵃ
  pair2r66 ∷ᵃ
  pair2r67 ∷ᵃ
  pair2r68 ∷ᵃ
  pair2r69 ∷ᵃ
  pair2r70 ∷ᵃ
  pair2r71 ∷ᵃ
  pair2r72 ∷ᵃ
  pair2r73 ∷ᵃ
  pair2r74 ∷ᵃ
  pair2r75 ∷ᵃ
  pair2r76 ∷ᵃ
  pair2r77 ∷ᵃ
  pair2r78 ∷ᵃ
  pair2r79 ∷ᵃ
  pair2r80 ∷ᵃ
  pair2r81 ∷ᵃ
  pair2r82 ∷ᵃ
  pair2r83 ∷ᵃ
  pair2r84 ∷ᵃ
  pair2r85 ∷ᵃ
  pair2r86 ∷ᵃ
  pair2r87 ∷ᵃ
  pair2r88 ∷ᵃ
  pair2r89 ∷ᵃ
  pair2r90 ∷ᵃ
  pair2r91 ∷ᵃ
  pair2r92 ∷ᵃ
  pair2r93 ∷ᵃ
  pair2r94 ∷ᵃ
  pair2r95 ∷ᵃ
  pair2r96 ∷ᵃ
  pair2r97 ∷ᵃ
  pair2r98 ∷ᵃ
  pair2r99 ∷ᵃ
  pair2r100 ∷ᵃ
  pair2r101 ∷ᵃ
  pair2r102 ∷ᵃ
  pair2r103 ∷ᵃ
  pair2r104 ∷ᵃ
  pair2r105 ∷ᵃ
  pair2r106 ∷ᵃ
  pair2r107 ∷ᵃ
  pair2r108 ∷ᵃ
  pair2r109 ∷ᵃ
  pair2r110 ∷ᵃ
  pair2r111 ∷ᵃ
  pair2r112 ∷ᵃ
  pair2r113 ∷ᵃ
  pair2r114 ∷ᵃ
  pair2r115 ∷ᵃ
  pair2r116 ∷ᵃ
  pair2r117 ∷ᵃ
  pair2r118 ∷ᵃ
  pair2r119 ∷ᵃ
  pair2r120 ∷ᵃ
  pair2r121 ∷ᵃ
  pair2r122 ∷ᵃ
  pair2r123 ∷ᵃ
  pair2r124 ∷ᵃ
  pair2r125 ∷ᵃ
  pair2r126 ∷ᵃ
  pair2r127 ∷ᵃ
  pair2r128 ∷ᵃ
  pair2r129 ∷ᵃ
  pair2r130 ∷ᵃ
  pair2r131 ∷ᵃ
  pair2r132 ∷ᵃ
  pair2r133 ∷ᵃ
  pair2r134 ∷ᵃ
  pair2r135 ∷ᵃ
  pair2r136 ∷ᵃ
  pair2r137 ∷ᵃ
  pair2r138 ∷ᵃ
  pair2r139 ∷ᵃ
  pair2r140 ∷ᵃ
  pair2r141 ∷ᵃ
  pair2r142 ∷ᵃ
  pair2r143 ∷ᵃ
  pair2r144 ∷ᵃ
  pair2r145 ∷ᵃ
  pair2r146 ∷ᵃ
  pair2r147 ∷ᵃ
  pair2r148 ∷ᵃ
  pair2r149 ∷ᵃ
  pair2r150 ∷ᵃ
  pair2r151 ∷ᵃ
  pair2r152 ∷ᵃ
  pair2r153 ∷ᵃ
  pair2r154 ∷ᵃ
  pair2r155 ∷ᵃ
  pair2r156 ∷ᵃ
  pair2r157 ∷ᵃ
  pair2r158 ∷ᵃ
  pair2r159 ∷ᵃ
  pair2r160 ∷ᵃ
  pair2r161 ∷ᵃ
  pair2r162 ∷ᵃ
  pair2r163 ∷ᵃ
  pair2r164 ∷ᵃ
  pair2r165 ∷ᵃ
  pair2r166 ∷ᵃ
  pair2r167 ∷ᵃ
  pair2r168 ∷ᵃ
  pair2r169 ∷ᵃ
  pair2r170 ∷ᵃ
  pair2r171 ∷ᵃ
  pair2r172 ∷ᵃ
  pair2r173 ∷ᵃ
  pair2r174 ∷ᵃ
  pair2r175 ∷ᵃ
  pair2r176 ∷ᵃ
  pair2r177 ∷ᵃ
  pair2r178 ∷ᵃ
  pair2r179 ∷ᵃ
  pair2r180 ∷ᵃ
  pair2r181 ∷ᵃ
  pair2r182 ∷ᵃ
  pair2r183 ∷ᵃ
  pair2r184 ∷ᵃ
  pair2r185 ∷ᵃ
  pair2r186 ∷ᵃ
  pair2r187 ∷ᵃ
  pair2r188 ∷ᵃ
  pair2r189 ∷ᵃ
  pair2r190 ∷ᵃ
  pair2r191 ∷ᵃ
  pair2r192 ∷ᵃ
  pair2r193 ∷ᵃ
  pair2r194 ∷ᵃ
  pair2r195 ∷ᵃ
  pair2r196 ∷ᵃ
  pair2r197 ∷ᵃ
  pair2r198 ∷ᵃ
  pair2r199 ∷ᵃ
  pair2r200 ∷ᵃ
  pair2r201 ∷ᵃ
  pair2r202 ∷ᵃ
  pair2r203 ∷ᵃ
  pair2r204 ∷ᵃ
  pair2r205 ∷ᵃ
  pair2r206 ∷ᵃ
  pair2r207 ∷ᵃ
  pair2r208 ∷ᵃ
  pair2r209 ∷ᵃ
  pair2r210 ∷ᵃ
  pair2r211 ∷ᵃ
  pair2r212 ∷ᵃ
  pair2r213 ∷ᵃ
  pair2r214 ∷ᵃ
  pair2r215 ∷ᵃ
  pair2r216 ∷ᵃ
  pair2r217 ∷ᵃ
  pair2r218 ∷ᵃ
  pair2r219 ∷ᵃ
  pair2r220 ∷ᵃ
  pair2r221 ∷ᵃ
  pair2r222 ∷ᵃ
  pair2r223 ∷ᵃ
  pair2r224 ∷ᵃ
  pair2r225 ∷ᵃ
  pair2r226 ∷ᵃ
  pair2r227 ∷ᵃ
  pair2r228 ∷ᵃ
  pair2r229 ∷ᵃ
  pair2r230 ∷ᵃ
  pair2r231 ∷ᵃ
  pair2r232 ∷ᵃ
  pair2r233 ∷ᵃ
  pair2r234 ∷ᵃ
  pair2r235 ∷ᵃ
  pair2r236 ∷ᵃ
  pair2r237 ∷ᵃ
  pair2r238 ∷ᵃ
  pair2r239 ∷ᵃ
  pair2r240 ∷ᵃ
  pair2r241 ∷ᵃ
  pair2r242 ∷ᵃ
  pair2r243 ∷ᵃ
  pair2r244 ∷ᵃ
  pair2r245 ∷ᵃ
  pair2r246 ∷ᵃ
  pair2r247 ∷ᵃ []ᵃ

pair3r0 : PairRow s3 (D.coord 0)
pair3r0 = refl

pair3r1 : PairRow s3 (D.coord 1)
pair3r1 = refl

pair3r2 : PairRow s3 (D.coord 2)
pair3r2 = refl

pair3r3 : PairRow s3 (D.coord 3)
pair3r3 = refl

pair3r4 : PairRow s3 (D.coord 4)
pair3r4 = refl

pair3r5 : PairRow s3 (D.coord 5)
pair3r5 = refl

pair3r6 : PairRow s3 (D.coord 6)
pair3r6 = refl

pair3r7 : PairRow s3 (D.coord 7)
pair3r7 = refl

pair3r8 : PairRow s3 (D.coord 8)
pair3r8 = refl

pair3r9 : PairRow s3 (D.coord 9)
pair3r9 = refl

pair3r10 : PairRow s3 (D.coord 10)
pair3r10 = refl

pair3r11 : PairRow s3 (D.coord 11)
pair3r11 = refl

pair3r12 : PairRow s3 (D.coord 12)
pair3r12 = refl

pair3r13 : PairRow s3 (D.coord 13)
pair3r13 = refl

pair3r14 : PairRow s3 (D.coord 14)
pair3r14 = refl

pair3r15 : PairRow s3 (D.coord 15)
pair3r15 = refl

pair3r16 : PairRow s3 (D.coord 16)
pair3r16 = refl

pair3r17 : PairRow s3 (D.coord 17)
pair3r17 = refl

pair3r18 : PairRow s3 (D.coord 18)
pair3r18 = refl

pair3r19 : PairRow s3 (D.coord 19)
pair3r19 = refl

pair3r20 : PairRow s3 (D.coord 20)
pair3r20 = refl

pair3r21 : PairRow s3 (D.coord 21)
pair3r21 = refl

pair3r22 : PairRow s3 (D.coord 22)
pair3r22 = refl

pair3r23 : PairRow s3 (D.coord 23)
pair3r23 = refl

pair3r24 : PairRow s3 (D.coord 24)
pair3r24 = refl

pair3r25 : PairRow s3 (D.coord 25)
pair3r25 = refl

pair3r26 : PairRow s3 (D.coord 26)
pair3r26 = refl

pair3r27 : PairRow s3 (D.coord 27)
pair3r27 = refl

pair3r28 : PairRow s3 (D.coord 28)
pair3r28 = refl

pair3r29 : PairRow s3 (D.coord 29)
pair3r29 = refl

pair3r30 : PairRow s3 (D.coord 30)
pair3r30 = refl

pair3r31 : PairRow s3 (D.coord 31)
pair3r31 = refl

pair3r32 : PairRow s3 (D.coord 32)
pair3r32 = refl

pair3r33 : PairRow s3 (D.coord 33)
pair3r33 = refl

pair3r34 : PairRow s3 (D.coord 34)
pair3r34 = refl

pair3r35 : PairRow s3 (D.coord 35)
pair3r35 = refl

pair3r36 : PairRow s3 (D.coord 36)
pair3r36 = refl

pair3r37 : PairRow s3 (D.coord 37)
pair3r37 = refl

pair3r38 : PairRow s3 (D.coord 38)
pair3r38 = refl

pair3r39 : PairRow s3 (D.coord 39)
pair3r39 = refl

pair3r40 : PairRow s3 (D.coord 40)
pair3r40 = refl

pair3r41 : PairRow s3 (D.coord 41)
pair3r41 = refl

pair3r42 : PairRow s3 (D.coord 42)
pair3r42 = refl

pair3r43 : PairRow s3 (D.coord 43)
pair3r43 = refl

pair3r44 : PairRow s3 (D.coord 44)
pair3r44 = refl

pair3r45 : PairRow s3 (D.coord 45)
pair3r45 = refl

pair3r46 : PairRow s3 (D.coord 46)
pair3r46 = refl

pair3r47 : PairRow s3 (D.coord 47)
pair3r47 = refl

pair3r48 : PairRow s3 (D.coord 48)
pair3r48 = refl

pair3r49 : PairRow s3 (D.coord 49)
pair3r49 = refl

pair3r50 : PairRow s3 (D.coord 50)
pair3r50 = refl

pair3r51 : PairRow s3 (D.coord 51)
pair3r51 = refl

pair3r52 : PairRow s3 (D.coord 52)
pair3r52 = refl

pair3r53 : PairRow s3 (D.coord 53)
pair3r53 = refl

pair3r54 : PairRow s3 (D.coord 54)
pair3r54 = refl

pair3r55 : PairRow s3 (D.coord 55)
pair3r55 = refl

pair3r56 : PairRow s3 (D.coord 56)
pair3r56 = refl

pair3r57 : PairRow s3 (D.coord 57)
pair3r57 = refl

pair3r58 : PairRow s3 (D.coord 58)
pair3r58 = refl

pair3r59 : PairRow s3 (D.coord 59)
pair3r59 = refl

pair3r60 : PairRow s3 (D.coord 60)
pair3r60 = refl

pair3r61 : PairRow s3 (D.coord 61)
pair3r61 = refl

pair3r62 : PairRow s3 (D.coord 62)
pair3r62 = refl

pair3r63 : PairRow s3 (D.coord 63)
pair3r63 = refl

pair3r64 : PairRow s3 (D.coord 64)
pair3r64 = refl

pair3r65 : PairRow s3 (D.coord 65)
pair3r65 = refl

pair3r66 : PairRow s3 (D.coord 66)
pair3r66 = refl

pair3r67 : PairRow s3 (D.coord 67)
pair3r67 = refl

pair3r68 : PairRow s3 (D.coord 68)
pair3r68 = refl

pair3r69 : PairRow s3 (D.coord 69)
pair3r69 = refl

pair3r70 : PairRow s3 (D.coord 70)
pair3r70 = refl

pair3r71 : PairRow s3 (D.coord 71)
pair3r71 = refl

pair3r72 : PairRow s3 (D.coord 72)
pair3r72 = refl

pair3r73 : PairRow s3 (D.coord 73)
pair3r73 = refl

pair3r74 : PairRow s3 (D.coord 74)
pair3r74 = refl

pair3r75 : PairRow s3 (D.coord 75)
pair3r75 = refl

pair3r76 : PairRow s3 (D.coord 76)
pair3r76 = refl

pair3r77 : PairRow s3 (D.coord 77)
pair3r77 = refl

pair3r78 : PairRow s3 (D.coord 78)
pair3r78 = refl

pair3r79 : PairRow s3 (D.coord 79)
pair3r79 = refl

pair3r80 : PairRow s3 (D.coord 80)
pair3r80 = refl

pair3r81 : PairRow s3 (D.coord 81)
pair3r81 = refl

pair3r82 : PairRow s3 (D.coord 82)
pair3r82 = refl

pair3r83 : PairRow s3 (D.coord 83)
pair3r83 = refl

pair3r84 : PairRow s3 (D.coord 84)
pair3r84 = refl

pair3r85 : PairRow s3 (D.coord 85)
pair3r85 = refl

pair3r86 : PairRow s3 (D.coord 86)
pair3r86 = refl

pair3r87 : PairRow s3 (D.coord 87)
pair3r87 = refl

pair3r88 : PairRow s3 (D.coord 88)
pair3r88 = refl

pair3r89 : PairRow s3 (D.coord 89)
pair3r89 = refl

pair3r90 : PairRow s3 (D.coord 90)
pair3r90 = refl

pair3r91 : PairRow s3 (D.coord 91)
pair3r91 = refl

pair3r92 : PairRow s3 (D.coord 92)
pair3r92 = refl

pair3r93 : PairRow s3 (D.coord 93)
pair3r93 = refl

pair3r94 : PairRow s3 (D.coord 94)
pair3r94 = refl

pair3r95 : PairRow s3 (D.coord 95)
pair3r95 = refl

pair3r96 : PairRow s3 (D.coord 96)
pair3r96 = refl

pair3r97 : PairRow s3 (D.coord 97)
pair3r97 = refl

pair3r98 : PairRow s3 (D.coord 98)
pair3r98 = refl

pair3r99 : PairRow s3 (D.coord 99)
pair3r99 = refl

pair3r100 : PairRow s3 (D.coord 100)
pair3r100 = refl

pair3r101 : PairRow s3 (D.coord 101)
pair3r101 = refl

pair3r102 : PairRow s3 (D.coord 102)
pair3r102 = refl

pair3r103 : PairRow s3 (D.coord 103)
pair3r103 = refl

pair3r104 : PairRow s3 (D.coord 104)
pair3r104 = refl

pair3r105 : PairRow s3 (D.coord 105)
pair3r105 = refl

pair3r106 : PairRow s3 (D.coord 106)
pair3r106 = refl

pair3r107 : PairRow s3 (D.coord 107)
pair3r107 = refl

pair3r108 : PairRow s3 (D.coord 108)
pair3r108 = refl

pair3r109 : PairRow s3 (D.coord 109)
pair3r109 = refl

pair3r110 : PairRow s3 (D.coord 110)
pair3r110 = refl

pair3r111 : PairRow s3 (D.coord 111)
pair3r111 = refl

pair3r112 : PairRow s3 (D.coord 112)
pair3r112 = refl

pair3r113 : PairRow s3 (D.coord 113)
pair3r113 = refl

pair3r114 : PairRow s3 (D.coord 114)
pair3r114 = refl

pair3r115 : PairRow s3 (D.coord 115)
pair3r115 = refl

pair3r116 : PairRow s3 (D.coord 116)
pair3r116 = refl

pair3r117 : PairRow s3 (D.coord 117)
pair3r117 = refl

pair3r118 : PairRow s3 (D.coord 118)
pair3r118 = refl

pair3r119 : PairRow s3 (D.coord 119)
pair3r119 = refl

pair3r120 : PairRow s3 (D.coord 120)
pair3r120 = refl

pair3r121 : PairRow s3 (D.coord 121)
pair3r121 = refl

pair3r122 : PairRow s3 (D.coord 122)
pair3r122 = refl

pair3r123 : PairRow s3 (D.coord 123)
pair3r123 = refl

pair3r124 : PairRow s3 (D.coord 124)
pair3r124 = refl

pair3r125 : PairRow s3 (D.coord 125)
pair3r125 = refl

pair3r126 : PairRow s3 (D.coord 126)
pair3r126 = refl

pair3r127 : PairRow s3 (D.coord 127)
pair3r127 = refl

pair3r128 : PairRow s3 (D.coord 128)
pair3r128 = refl

pair3r129 : PairRow s3 (D.coord 129)
pair3r129 = refl

pair3r130 : PairRow s3 (D.coord 130)
pair3r130 = refl

pair3r131 : PairRow s3 (D.coord 131)
pair3r131 = refl

pair3r132 : PairRow s3 (D.coord 132)
pair3r132 = refl

pair3r133 : PairRow s3 (D.coord 133)
pair3r133 = refl

pair3r134 : PairRow s3 (D.coord 134)
pair3r134 = refl

pair3r135 : PairRow s3 (D.coord 135)
pair3r135 = refl

pair3r136 : PairRow s3 (D.coord 136)
pair3r136 = refl

pair3r137 : PairRow s3 (D.coord 137)
pair3r137 = refl

pair3r138 : PairRow s3 (D.coord 138)
pair3r138 = refl

pair3r139 : PairRow s3 (D.coord 139)
pair3r139 = refl

pair3r140 : PairRow s3 (D.coord 140)
pair3r140 = refl

pair3r141 : PairRow s3 (D.coord 141)
pair3r141 = refl

pair3r142 : PairRow s3 (D.coord 142)
pair3r142 = refl

pair3r143 : PairRow s3 (D.coord 143)
pair3r143 = refl

pair3r144 : PairRow s3 (D.coord 144)
pair3r144 = refl

pair3r145 : PairRow s3 (D.coord 145)
pair3r145 = refl

pair3r146 : PairRow s3 (D.coord 146)
pair3r146 = refl

pair3r147 : PairRow s3 (D.coord 147)
pair3r147 = refl

pair3r148 : PairRow s3 (D.coord 148)
pair3r148 = refl

pair3r149 : PairRow s3 (D.coord 149)
pair3r149 = refl

pair3r150 : PairRow s3 (D.coord 150)
pair3r150 = refl

pair3r151 : PairRow s3 (D.coord 151)
pair3r151 = refl

pair3r152 : PairRow s3 (D.coord 152)
pair3r152 = refl

pair3r153 : PairRow s3 (D.coord 153)
pair3r153 = refl

pair3r154 : PairRow s3 (D.coord 154)
pair3r154 = refl

pair3r155 : PairRow s3 (D.coord 155)
pair3r155 = refl

pair3r156 : PairRow s3 (D.coord 156)
pair3r156 = refl

pair3r157 : PairRow s3 (D.coord 157)
pair3r157 = refl

pair3r158 : PairRow s3 (D.coord 158)
pair3r158 = refl

pair3r159 : PairRow s3 (D.coord 159)
pair3r159 = refl

pair3r160 : PairRow s3 (D.coord 160)
pair3r160 = refl

pair3r161 : PairRow s3 (D.coord 161)
pair3r161 = refl

pair3r162 : PairRow s3 (D.coord 162)
pair3r162 = refl

pair3r163 : PairRow s3 (D.coord 163)
pair3r163 = refl

pair3r164 : PairRow s3 (D.coord 164)
pair3r164 = refl

pair3r165 : PairRow s3 (D.coord 165)
pair3r165 = refl

pair3r166 : PairRow s3 (D.coord 166)
pair3r166 = refl

pair3r167 : PairRow s3 (D.coord 167)
pair3r167 = refl

pair3r168 : PairRow s3 (D.coord 168)
pair3r168 = refl

pair3r169 : PairRow s3 (D.coord 169)
pair3r169 = refl

pair3r170 : PairRow s3 (D.coord 170)
pair3r170 = refl

pair3r171 : PairRow s3 (D.coord 171)
pair3r171 = refl

pair3r172 : PairRow s3 (D.coord 172)
pair3r172 = refl

pair3r173 : PairRow s3 (D.coord 173)
pair3r173 = refl

pair3r174 : PairRow s3 (D.coord 174)
pair3r174 = refl

pair3r175 : PairRow s3 (D.coord 175)
pair3r175 = refl

pair3r176 : PairRow s3 (D.coord 176)
pair3r176 = refl

pair3r177 : PairRow s3 (D.coord 177)
pair3r177 = refl

pair3r178 : PairRow s3 (D.coord 178)
pair3r178 = refl

pair3r179 : PairRow s3 (D.coord 179)
pair3r179 = refl

pair3r180 : PairRow s3 (D.coord 180)
pair3r180 = refl

pair3r181 : PairRow s3 (D.coord 181)
pair3r181 = refl

pair3r182 : PairRow s3 (D.coord 182)
pair3r182 = refl

pair3r183 : PairRow s3 (D.coord 183)
pair3r183 = refl

pair3r184 : PairRow s3 (D.coord 184)
pair3r184 = refl

pair3r185 : PairRow s3 (D.coord 185)
pair3r185 = refl

pair3r186 : PairRow s3 (D.coord 186)
pair3r186 = refl

pair3r187 : PairRow s3 (D.coord 187)
pair3r187 = refl

pair3r188 : PairRow s3 (D.coord 188)
pair3r188 = refl

pair3r189 : PairRow s3 (D.coord 189)
pair3r189 = refl

pair3r190 : PairRow s3 (D.coord 190)
pair3r190 = refl

pair3r191 : PairRow s3 (D.coord 191)
pair3r191 = refl

pair3r192 : PairRow s3 (D.coord 192)
pair3r192 = refl

pair3r193 : PairRow s3 (D.coord 193)
pair3r193 = refl

pair3r194 : PairRow s3 (D.coord 194)
pair3r194 = refl

pair3r195 : PairRow s3 (D.coord 195)
pair3r195 = refl

pair3r196 : PairRow s3 (D.coord 196)
pair3r196 = refl

pair3r197 : PairRow s3 (D.coord 197)
pair3r197 = refl

pair3r198 : PairRow s3 (D.coord 198)
pair3r198 = refl

pair3r199 : PairRow s3 (D.coord 199)
pair3r199 = refl

pair3r200 : PairRow s3 (D.coord 200)
pair3r200 = refl

pair3r201 : PairRow s3 (D.coord 201)
pair3r201 = refl

pair3r202 : PairRow s3 (D.coord 202)
pair3r202 = refl

pair3r203 : PairRow s3 (D.coord 203)
pair3r203 = refl

pair3r204 : PairRow s3 (D.coord 204)
pair3r204 = refl

pair3r205 : PairRow s3 (D.coord 205)
pair3r205 = refl

pair3r206 : PairRow s3 (D.coord 206)
pair3r206 = refl

pair3r207 : PairRow s3 (D.coord 207)
pair3r207 = refl

pair3r208 : PairRow s3 (D.coord 208)
pair3r208 = refl

pair3r209 : PairRow s3 (D.coord 209)
pair3r209 = refl

pair3r210 : PairRow s3 (D.coord 210)
pair3r210 = refl

pair3r211 : PairRow s3 (D.coord 211)
pair3r211 = refl

pair3r212 : PairRow s3 (D.coord 212)
pair3r212 = refl

pair3r213 : PairRow s3 (D.coord 213)
pair3r213 = refl

pair3r214 : PairRow s3 (D.coord 214)
pair3r214 = refl

pair3r215 : PairRow s3 (D.coord 215)
pair3r215 = refl

pair3r216 : PairRow s3 (D.coord 216)
pair3r216 = refl

pair3r217 : PairRow s3 (D.coord 217)
pair3r217 = refl

pair3r218 : PairRow s3 (D.coord 218)
pair3r218 = refl

pair3r219 : PairRow s3 (D.coord 219)
pair3r219 = refl

pair3r220 : PairRow s3 (D.coord 220)
pair3r220 = refl

pair3r221 : PairRow s3 (D.coord 221)
pair3r221 = refl

pair3r222 : PairRow s3 (D.coord 222)
pair3r222 = refl

pair3r223 : PairRow s3 (D.coord 223)
pair3r223 = refl

pair3r224 : PairRow s3 (D.coord 224)
pair3r224 = refl

pair3r225 : PairRow s3 (D.coord 225)
pair3r225 = refl

pair3r226 : PairRow s3 (D.coord 226)
pair3r226 = refl

pair3r227 : PairRow s3 (D.coord 227)
pair3r227 = refl

pair3r228 : PairRow s3 (D.coord 228)
pair3r228 = refl

pair3r229 : PairRow s3 (D.coord 229)
pair3r229 = refl

pair3r230 : PairRow s3 (D.coord 230)
pair3r230 = refl

pair3r231 : PairRow s3 (D.coord 231)
pair3r231 = refl

pair3r232 : PairRow s3 (D.coord 232)
pair3r232 = refl

pair3r233 : PairRow s3 (D.coord 233)
pair3r233 = refl

pair3r234 : PairRow s3 (D.coord 234)
pair3r234 = refl

pair3r235 : PairRow s3 (D.coord 235)
pair3r235 = refl

pair3r236 : PairRow s3 (D.coord 236)
pair3r236 = refl

pair3r237 : PairRow s3 (D.coord 237)
pair3r237 = refl

pair3r238 : PairRow s3 (D.coord 238)
pair3r238 = refl

pair3r239 : PairRow s3 (D.coord 239)
pair3r239 = refl

pair3r240 : PairRow s3 (D.coord 240)
pair3r240 = refl

pair3r241 : PairRow s3 (D.coord 241)
pair3r241 = refl

pair3r242 : PairRow s3 (D.coord 242)
pair3r242 = refl

pair3r243 : PairRow s3 (D.coord 243)
pair3r243 = refl

pair3r244 : PairRow s3 (D.coord 244)
pair3r244 = refl

pair3r245 : PairRow s3 (D.coord 245)
pair3r245 = refl

pair3r246 : PairRow s3 (D.coord 246)
pair3r246 = refl

pair3r247 : PairRow s3 (D.coord 247)
pair3r247 = refl

rows3 : AllP (PairRow s3) coordinates
rows3 =
  pair3r0 ∷ᵃ
  pair3r1 ∷ᵃ
  pair3r2 ∷ᵃ
  pair3r3 ∷ᵃ
  pair3r4 ∷ᵃ
  pair3r5 ∷ᵃ
  pair3r6 ∷ᵃ
  pair3r7 ∷ᵃ
  pair3r8 ∷ᵃ
  pair3r9 ∷ᵃ
  pair3r10 ∷ᵃ
  pair3r11 ∷ᵃ
  pair3r12 ∷ᵃ
  pair3r13 ∷ᵃ
  pair3r14 ∷ᵃ
  pair3r15 ∷ᵃ
  pair3r16 ∷ᵃ
  pair3r17 ∷ᵃ
  pair3r18 ∷ᵃ
  pair3r19 ∷ᵃ
  pair3r20 ∷ᵃ
  pair3r21 ∷ᵃ
  pair3r22 ∷ᵃ
  pair3r23 ∷ᵃ
  pair3r24 ∷ᵃ
  pair3r25 ∷ᵃ
  pair3r26 ∷ᵃ
  pair3r27 ∷ᵃ
  pair3r28 ∷ᵃ
  pair3r29 ∷ᵃ
  pair3r30 ∷ᵃ
  pair3r31 ∷ᵃ
  pair3r32 ∷ᵃ
  pair3r33 ∷ᵃ
  pair3r34 ∷ᵃ
  pair3r35 ∷ᵃ
  pair3r36 ∷ᵃ
  pair3r37 ∷ᵃ
  pair3r38 ∷ᵃ
  pair3r39 ∷ᵃ
  pair3r40 ∷ᵃ
  pair3r41 ∷ᵃ
  pair3r42 ∷ᵃ
  pair3r43 ∷ᵃ
  pair3r44 ∷ᵃ
  pair3r45 ∷ᵃ
  pair3r46 ∷ᵃ
  pair3r47 ∷ᵃ
  pair3r48 ∷ᵃ
  pair3r49 ∷ᵃ
  pair3r50 ∷ᵃ
  pair3r51 ∷ᵃ
  pair3r52 ∷ᵃ
  pair3r53 ∷ᵃ
  pair3r54 ∷ᵃ
  pair3r55 ∷ᵃ
  pair3r56 ∷ᵃ
  pair3r57 ∷ᵃ
  pair3r58 ∷ᵃ
  pair3r59 ∷ᵃ
  pair3r60 ∷ᵃ
  pair3r61 ∷ᵃ
  pair3r62 ∷ᵃ
  pair3r63 ∷ᵃ
  pair3r64 ∷ᵃ
  pair3r65 ∷ᵃ
  pair3r66 ∷ᵃ
  pair3r67 ∷ᵃ
  pair3r68 ∷ᵃ
  pair3r69 ∷ᵃ
  pair3r70 ∷ᵃ
  pair3r71 ∷ᵃ
  pair3r72 ∷ᵃ
  pair3r73 ∷ᵃ
  pair3r74 ∷ᵃ
  pair3r75 ∷ᵃ
  pair3r76 ∷ᵃ
  pair3r77 ∷ᵃ
  pair3r78 ∷ᵃ
  pair3r79 ∷ᵃ
  pair3r80 ∷ᵃ
  pair3r81 ∷ᵃ
  pair3r82 ∷ᵃ
  pair3r83 ∷ᵃ
  pair3r84 ∷ᵃ
  pair3r85 ∷ᵃ
  pair3r86 ∷ᵃ
  pair3r87 ∷ᵃ
  pair3r88 ∷ᵃ
  pair3r89 ∷ᵃ
  pair3r90 ∷ᵃ
  pair3r91 ∷ᵃ
  pair3r92 ∷ᵃ
  pair3r93 ∷ᵃ
  pair3r94 ∷ᵃ
  pair3r95 ∷ᵃ
  pair3r96 ∷ᵃ
  pair3r97 ∷ᵃ
  pair3r98 ∷ᵃ
  pair3r99 ∷ᵃ
  pair3r100 ∷ᵃ
  pair3r101 ∷ᵃ
  pair3r102 ∷ᵃ
  pair3r103 ∷ᵃ
  pair3r104 ∷ᵃ
  pair3r105 ∷ᵃ
  pair3r106 ∷ᵃ
  pair3r107 ∷ᵃ
  pair3r108 ∷ᵃ
  pair3r109 ∷ᵃ
  pair3r110 ∷ᵃ
  pair3r111 ∷ᵃ
  pair3r112 ∷ᵃ
  pair3r113 ∷ᵃ
  pair3r114 ∷ᵃ
  pair3r115 ∷ᵃ
  pair3r116 ∷ᵃ
  pair3r117 ∷ᵃ
  pair3r118 ∷ᵃ
  pair3r119 ∷ᵃ
  pair3r120 ∷ᵃ
  pair3r121 ∷ᵃ
  pair3r122 ∷ᵃ
  pair3r123 ∷ᵃ
  pair3r124 ∷ᵃ
  pair3r125 ∷ᵃ
  pair3r126 ∷ᵃ
  pair3r127 ∷ᵃ
  pair3r128 ∷ᵃ
  pair3r129 ∷ᵃ
  pair3r130 ∷ᵃ
  pair3r131 ∷ᵃ
  pair3r132 ∷ᵃ
  pair3r133 ∷ᵃ
  pair3r134 ∷ᵃ
  pair3r135 ∷ᵃ
  pair3r136 ∷ᵃ
  pair3r137 ∷ᵃ
  pair3r138 ∷ᵃ
  pair3r139 ∷ᵃ
  pair3r140 ∷ᵃ
  pair3r141 ∷ᵃ
  pair3r142 ∷ᵃ
  pair3r143 ∷ᵃ
  pair3r144 ∷ᵃ
  pair3r145 ∷ᵃ
  pair3r146 ∷ᵃ
  pair3r147 ∷ᵃ
  pair3r148 ∷ᵃ
  pair3r149 ∷ᵃ
  pair3r150 ∷ᵃ
  pair3r151 ∷ᵃ
  pair3r152 ∷ᵃ
  pair3r153 ∷ᵃ
  pair3r154 ∷ᵃ
  pair3r155 ∷ᵃ
  pair3r156 ∷ᵃ
  pair3r157 ∷ᵃ
  pair3r158 ∷ᵃ
  pair3r159 ∷ᵃ
  pair3r160 ∷ᵃ
  pair3r161 ∷ᵃ
  pair3r162 ∷ᵃ
  pair3r163 ∷ᵃ
  pair3r164 ∷ᵃ
  pair3r165 ∷ᵃ
  pair3r166 ∷ᵃ
  pair3r167 ∷ᵃ
  pair3r168 ∷ᵃ
  pair3r169 ∷ᵃ
  pair3r170 ∷ᵃ
  pair3r171 ∷ᵃ
  pair3r172 ∷ᵃ
  pair3r173 ∷ᵃ
  pair3r174 ∷ᵃ
  pair3r175 ∷ᵃ
  pair3r176 ∷ᵃ
  pair3r177 ∷ᵃ
  pair3r178 ∷ᵃ
  pair3r179 ∷ᵃ
  pair3r180 ∷ᵃ
  pair3r181 ∷ᵃ
  pair3r182 ∷ᵃ
  pair3r183 ∷ᵃ
  pair3r184 ∷ᵃ
  pair3r185 ∷ᵃ
  pair3r186 ∷ᵃ
  pair3r187 ∷ᵃ
  pair3r188 ∷ᵃ
  pair3r189 ∷ᵃ
  pair3r190 ∷ᵃ
  pair3r191 ∷ᵃ
  pair3r192 ∷ᵃ
  pair3r193 ∷ᵃ
  pair3r194 ∷ᵃ
  pair3r195 ∷ᵃ
  pair3r196 ∷ᵃ
  pair3r197 ∷ᵃ
  pair3r198 ∷ᵃ
  pair3r199 ∷ᵃ
  pair3r200 ∷ᵃ
  pair3r201 ∷ᵃ
  pair3r202 ∷ᵃ
  pair3r203 ∷ᵃ
  pair3r204 ∷ᵃ
  pair3r205 ∷ᵃ
  pair3r206 ∷ᵃ
  pair3r207 ∷ᵃ
  pair3r208 ∷ᵃ
  pair3r209 ∷ᵃ
  pair3r210 ∷ᵃ
  pair3r211 ∷ᵃ
  pair3r212 ∷ᵃ
  pair3r213 ∷ᵃ
  pair3r214 ∷ᵃ
  pair3r215 ∷ᵃ
  pair3r216 ∷ᵃ
  pair3r217 ∷ᵃ
  pair3r218 ∷ᵃ
  pair3r219 ∷ᵃ
  pair3r220 ∷ᵃ
  pair3r221 ∷ᵃ
  pair3r222 ∷ᵃ
  pair3r223 ∷ᵃ
  pair3r224 ∷ᵃ
  pair3r225 ∷ᵃ
  pair3r226 ∷ᵃ
  pair3r227 ∷ᵃ
  pair3r228 ∷ᵃ
  pair3r229 ∷ᵃ
  pair3r230 ∷ᵃ
  pair3r231 ∷ᵃ
  pair3r232 ∷ᵃ
  pair3r233 ∷ᵃ
  pair3r234 ∷ᵃ
  pair3r235 ∷ᵃ
  pair3r236 ∷ᵃ
  pair3r237 ∷ᵃ
  pair3r238 ∷ᵃ
  pair3r239 ∷ᵃ
  pair3r240 ∷ᵃ
  pair3r241 ∷ᵃ
  pair3r242 ∷ᵃ
  pair3r243 ∷ᵃ
  pair3r244 ∷ᵃ
  pair3r245 ∷ᵃ
  pair3r246 ∷ᵃ
  pair3r247 ∷ᵃ []ᵃ

pair4r0 : PairRow s4 (D.coord 0)
pair4r0 = refl

pair4r1 : PairRow s4 (D.coord 1)
pair4r1 = refl

pair4r2 : PairRow s4 (D.coord 2)
pair4r2 = refl

pair4r3 : PairRow s4 (D.coord 3)
pair4r3 = refl

pair4r4 : PairRow s4 (D.coord 4)
pair4r4 = refl

pair4r5 : PairRow s4 (D.coord 5)
pair4r5 = refl

pair4r6 : PairRow s4 (D.coord 6)
pair4r6 = refl

pair4r7 : PairRow s4 (D.coord 7)
pair4r7 = refl

pair4r8 : PairRow s4 (D.coord 8)
pair4r8 = refl

pair4r9 : PairRow s4 (D.coord 9)
pair4r9 = refl

pair4r10 : PairRow s4 (D.coord 10)
pair4r10 = refl

pair4r11 : PairRow s4 (D.coord 11)
pair4r11 = refl

pair4r12 : PairRow s4 (D.coord 12)
pair4r12 = refl

pair4r13 : PairRow s4 (D.coord 13)
pair4r13 = refl

pair4r14 : PairRow s4 (D.coord 14)
pair4r14 = refl

pair4r15 : PairRow s4 (D.coord 15)
pair4r15 = refl

pair4r16 : PairRow s4 (D.coord 16)
pair4r16 = refl

pair4r17 : PairRow s4 (D.coord 17)
pair4r17 = refl

pair4r18 : PairRow s4 (D.coord 18)
pair4r18 = refl

pair4r19 : PairRow s4 (D.coord 19)
pair4r19 = refl

pair4r20 : PairRow s4 (D.coord 20)
pair4r20 = refl

pair4r21 : PairRow s4 (D.coord 21)
pair4r21 = refl

pair4r22 : PairRow s4 (D.coord 22)
pair4r22 = refl

pair4r23 : PairRow s4 (D.coord 23)
pair4r23 = refl

pair4r24 : PairRow s4 (D.coord 24)
pair4r24 = refl

pair4r25 : PairRow s4 (D.coord 25)
pair4r25 = refl

pair4r26 : PairRow s4 (D.coord 26)
pair4r26 = refl

pair4r27 : PairRow s4 (D.coord 27)
pair4r27 = refl

pair4r28 : PairRow s4 (D.coord 28)
pair4r28 = refl

pair4r29 : PairRow s4 (D.coord 29)
pair4r29 = refl

pair4r30 : PairRow s4 (D.coord 30)
pair4r30 = refl

pair4r31 : PairRow s4 (D.coord 31)
pair4r31 = refl

pair4r32 : PairRow s4 (D.coord 32)
pair4r32 = refl

pair4r33 : PairRow s4 (D.coord 33)
pair4r33 = refl

pair4r34 : PairRow s4 (D.coord 34)
pair4r34 = refl

pair4r35 : PairRow s4 (D.coord 35)
pair4r35 = refl

pair4r36 : PairRow s4 (D.coord 36)
pair4r36 = refl

pair4r37 : PairRow s4 (D.coord 37)
pair4r37 = refl

pair4r38 : PairRow s4 (D.coord 38)
pair4r38 = refl

pair4r39 : PairRow s4 (D.coord 39)
pair4r39 = refl

pair4r40 : PairRow s4 (D.coord 40)
pair4r40 = refl

pair4r41 : PairRow s4 (D.coord 41)
pair4r41 = refl

pair4r42 : PairRow s4 (D.coord 42)
pair4r42 = refl

pair4r43 : PairRow s4 (D.coord 43)
pair4r43 = refl

pair4r44 : PairRow s4 (D.coord 44)
pair4r44 = refl

pair4r45 : PairRow s4 (D.coord 45)
pair4r45 = refl

pair4r46 : PairRow s4 (D.coord 46)
pair4r46 = refl

pair4r47 : PairRow s4 (D.coord 47)
pair4r47 = refl

pair4r48 : PairRow s4 (D.coord 48)
pair4r48 = refl

pair4r49 : PairRow s4 (D.coord 49)
pair4r49 = refl

pair4r50 : PairRow s4 (D.coord 50)
pair4r50 = refl

pair4r51 : PairRow s4 (D.coord 51)
pair4r51 = refl

pair4r52 : PairRow s4 (D.coord 52)
pair4r52 = refl

pair4r53 : PairRow s4 (D.coord 53)
pair4r53 = refl

pair4r54 : PairRow s4 (D.coord 54)
pair4r54 = refl

pair4r55 : PairRow s4 (D.coord 55)
pair4r55 = refl

pair4r56 : PairRow s4 (D.coord 56)
pair4r56 = refl

pair4r57 : PairRow s4 (D.coord 57)
pair4r57 = refl

pair4r58 : PairRow s4 (D.coord 58)
pair4r58 = refl

pair4r59 : PairRow s4 (D.coord 59)
pair4r59 = refl

pair4r60 : PairRow s4 (D.coord 60)
pair4r60 = refl

pair4r61 : PairRow s4 (D.coord 61)
pair4r61 = refl

pair4r62 : PairRow s4 (D.coord 62)
pair4r62 = refl

pair4r63 : PairRow s4 (D.coord 63)
pair4r63 = refl

pair4r64 : PairRow s4 (D.coord 64)
pair4r64 = refl

pair4r65 : PairRow s4 (D.coord 65)
pair4r65 = refl

pair4r66 : PairRow s4 (D.coord 66)
pair4r66 = refl

pair4r67 : PairRow s4 (D.coord 67)
pair4r67 = refl

pair4r68 : PairRow s4 (D.coord 68)
pair4r68 = refl

pair4r69 : PairRow s4 (D.coord 69)
pair4r69 = refl

pair4r70 : PairRow s4 (D.coord 70)
pair4r70 = refl

pair4r71 : PairRow s4 (D.coord 71)
pair4r71 = refl

pair4r72 : PairRow s4 (D.coord 72)
pair4r72 = refl

pair4r73 : PairRow s4 (D.coord 73)
pair4r73 = refl

pair4r74 : PairRow s4 (D.coord 74)
pair4r74 = refl

pair4r75 : PairRow s4 (D.coord 75)
pair4r75 = refl

pair4r76 : PairRow s4 (D.coord 76)
pair4r76 = refl

pair4r77 : PairRow s4 (D.coord 77)
pair4r77 = refl

pair4r78 : PairRow s4 (D.coord 78)
pair4r78 = refl

pair4r79 : PairRow s4 (D.coord 79)
pair4r79 = refl

pair4r80 : PairRow s4 (D.coord 80)
pair4r80 = refl

pair4r81 : PairRow s4 (D.coord 81)
pair4r81 = refl

pair4r82 : PairRow s4 (D.coord 82)
pair4r82 = refl

pair4r83 : PairRow s4 (D.coord 83)
pair4r83 = refl

pair4r84 : PairRow s4 (D.coord 84)
pair4r84 = refl

pair4r85 : PairRow s4 (D.coord 85)
pair4r85 = refl

pair4r86 : PairRow s4 (D.coord 86)
pair4r86 = refl

pair4r87 : PairRow s4 (D.coord 87)
pair4r87 = refl

pair4r88 : PairRow s4 (D.coord 88)
pair4r88 = refl

pair4r89 : PairRow s4 (D.coord 89)
pair4r89 = refl

pair4r90 : PairRow s4 (D.coord 90)
pair4r90 = refl

pair4r91 : PairRow s4 (D.coord 91)
pair4r91 = refl

pair4r92 : PairRow s4 (D.coord 92)
pair4r92 = refl

pair4r93 : PairRow s4 (D.coord 93)
pair4r93 = refl

pair4r94 : PairRow s4 (D.coord 94)
pair4r94 = refl

pair4r95 : PairRow s4 (D.coord 95)
pair4r95 = refl

pair4r96 : PairRow s4 (D.coord 96)
pair4r96 = refl

pair4r97 : PairRow s4 (D.coord 97)
pair4r97 = refl

pair4r98 : PairRow s4 (D.coord 98)
pair4r98 = refl

pair4r99 : PairRow s4 (D.coord 99)
pair4r99 = refl

pair4r100 : PairRow s4 (D.coord 100)
pair4r100 = refl

pair4r101 : PairRow s4 (D.coord 101)
pair4r101 = refl

pair4r102 : PairRow s4 (D.coord 102)
pair4r102 = refl

pair4r103 : PairRow s4 (D.coord 103)
pair4r103 = refl

pair4r104 : PairRow s4 (D.coord 104)
pair4r104 = refl

pair4r105 : PairRow s4 (D.coord 105)
pair4r105 = refl

pair4r106 : PairRow s4 (D.coord 106)
pair4r106 = refl

pair4r107 : PairRow s4 (D.coord 107)
pair4r107 = refl

pair4r108 : PairRow s4 (D.coord 108)
pair4r108 = refl

pair4r109 : PairRow s4 (D.coord 109)
pair4r109 = refl

pair4r110 : PairRow s4 (D.coord 110)
pair4r110 = refl

pair4r111 : PairRow s4 (D.coord 111)
pair4r111 = refl

pair4r112 : PairRow s4 (D.coord 112)
pair4r112 = refl

pair4r113 : PairRow s4 (D.coord 113)
pair4r113 = refl

pair4r114 : PairRow s4 (D.coord 114)
pair4r114 = refl

pair4r115 : PairRow s4 (D.coord 115)
pair4r115 = refl

pair4r116 : PairRow s4 (D.coord 116)
pair4r116 = refl

pair4r117 : PairRow s4 (D.coord 117)
pair4r117 = refl

pair4r118 : PairRow s4 (D.coord 118)
pair4r118 = refl

pair4r119 : PairRow s4 (D.coord 119)
pair4r119 = refl

pair4r120 : PairRow s4 (D.coord 120)
pair4r120 = refl

pair4r121 : PairRow s4 (D.coord 121)
pair4r121 = refl

pair4r122 : PairRow s4 (D.coord 122)
pair4r122 = refl

pair4r123 : PairRow s4 (D.coord 123)
pair4r123 = refl

pair4r124 : PairRow s4 (D.coord 124)
pair4r124 = refl

pair4r125 : PairRow s4 (D.coord 125)
pair4r125 = refl

pair4r126 : PairRow s4 (D.coord 126)
pair4r126 = refl

pair4r127 : PairRow s4 (D.coord 127)
pair4r127 = refl

pair4r128 : PairRow s4 (D.coord 128)
pair4r128 = refl

pair4r129 : PairRow s4 (D.coord 129)
pair4r129 = refl

pair4r130 : PairRow s4 (D.coord 130)
pair4r130 = refl

pair4r131 : PairRow s4 (D.coord 131)
pair4r131 = refl

pair4r132 : PairRow s4 (D.coord 132)
pair4r132 = refl

pair4r133 : PairRow s4 (D.coord 133)
pair4r133 = refl

pair4r134 : PairRow s4 (D.coord 134)
pair4r134 = refl

pair4r135 : PairRow s4 (D.coord 135)
pair4r135 = refl

pair4r136 : PairRow s4 (D.coord 136)
pair4r136 = refl

pair4r137 : PairRow s4 (D.coord 137)
pair4r137 = refl

pair4r138 : PairRow s4 (D.coord 138)
pair4r138 = refl

pair4r139 : PairRow s4 (D.coord 139)
pair4r139 = refl

pair4r140 : PairRow s4 (D.coord 140)
pair4r140 = refl

pair4r141 : PairRow s4 (D.coord 141)
pair4r141 = refl

pair4r142 : PairRow s4 (D.coord 142)
pair4r142 = refl

pair4r143 : PairRow s4 (D.coord 143)
pair4r143 = refl

pair4r144 : PairRow s4 (D.coord 144)
pair4r144 = refl

pair4r145 : PairRow s4 (D.coord 145)
pair4r145 = refl

pair4r146 : PairRow s4 (D.coord 146)
pair4r146 = refl

pair4r147 : PairRow s4 (D.coord 147)
pair4r147 = refl

pair4r148 : PairRow s4 (D.coord 148)
pair4r148 = refl

pair4r149 : PairRow s4 (D.coord 149)
pair4r149 = refl

pair4r150 : PairRow s4 (D.coord 150)
pair4r150 = refl

pair4r151 : PairRow s4 (D.coord 151)
pair4r151 = refl

pair4r152 : PairRow s4 (D.coord 152)
pair4r152 = refl

pair4r153 : PairRow s4 (D.coord 153)
pair4r153 = refl

pair4r154 : PairRow s4 (D.coord 154)
pair4r154 = refl

pair4r155 : PairRow s4 (D.coord 155)
pair4r155 = refl

pair4r156 : PairRow s4 (D.coord 156)
pair4r156 = refl

pair4r157 : PairRow s4 (D.coord 157)
pair4r157 = refl

pair4r158 : PairRow s4 (D.coord 158)
pair4r158 = refl

pair4r159 : PairRow s4 (D.coord 159)
pair4r159 = refl

pair4r160 : PairRow s4 (D.coord 160)
pair4r160 = refl

pair4r161 : PairRow s4 (D.coord 161)
pair4r161 = refl

pair4r162 : PairRow s4 (D.coord 162)
pair4r162 = refl

pair4r163 : PairRow s4 (D.coord 163)
pair4r163 = refl

pair4r164 : PairRow s4 (D.coord 164)
pair4r164 = refl

pair4r165 : PairRow s4 (D.coord 165)
pair4r165 = refl

pair4r166 : PairRow s4 (D.coord 166)
pair4r166 = refl

pair4r167 : PairRow s4 (D.coord 167)
pair4r167 = refl

pair4r168 : PairRow s4 (D.coord 168)
pair4r168 = refl

pair4r169 : PairRow s4 (D.coord 169)
pair4r169 = refl

pair4r170 : PairRow s4 (D.coord 170)
pair4r170 = refl

pair4r171 : PairRow s4 (D.coord 171)
pair4r171 = refl

pair4r172 : PairRow s4 (D.coord 172)
pair4r172 = refl

pair4r173 : PairRow s4 (D.coord 173)
pair4r173 = refl

pair4r174 : PairRow s4 (D.coord 174)
pair4r174 = refl

pair4r175 : PairRow s4 (D.coord 175)
pair4r175 = refl

pair4r176 : PairRow s4 (D.coord 176)
pair4r176 = refl

pair4r177 : PairRow s4 (D.coord 177)
pair4r177 = refl

pair4r178 : PairRow s4 (D.coord 178)
pair4r178 = refl

pair4r179 : PairRow s4 (D.coord 179)
pair4r179 = refl

pair4r180 : PairRow s4 (D.coord 180)
pair4r180 = refl

pair4r181 : PairRow s4 (D.coord 181)
pair4r181 = refl

pair4r182 : PairRow s4 (D.coord 182)
pair4r182 = refl

pair4r183 : PairRow s4 (D.coord 183)
pair4r183 = refl

pair4r184 : PairRow s4 (D.coord 184)
pair4r184 = refl

pair4r185 : PairRow s4 (D.coord 185)
pair4r185 = refl

pair4r186 : PairRow s4 (D.coord 186)
pair4r186 = refl

pair4r187 : PairRow s4 (D.coord 187)
pair4r187 = refl

pair4r188 : PairRow s4 (D.coord 188)
pair4r188 = refl

pair4r189 : PairRow s4 (D.coord 189)
pair4r189 = refl

pair4r190 : PairRow s4 (D.coord 190)
pair4r190 = refl

pair4r191 : PairRow s4 (D.coord 191)
pair4r191 = refl

pair4r192 : PairRow s4 (D.coord 192)
pair4r192 = refl

pair4r193 : PairRow s4 (D.coord 193)
pair4r193 = refl

pair4r194 : PairRow s4 (D.coord 194)
pair4r194 = refl

pair4r195 : PairRow s4 (D.coord 195)
pair4r195 = refl

pair4r196 : PairRow s4 (D.coord 196)
pair4r196 = refl

pair4r197 : PairRow s4 (D.coord 197)
pair4r197 = refl

pair4r198 : PairRow s4 (D.coord 198)
pair4r198 = refl

pair4r199 : PairRow s4 (D.coord 199)
pair4r199 = refl

pair4r200 : PairRow s4 (D.coord 200)
pair4r200 = refl

pair4r201 : PairRow s4 (D.coord 201)
pair4r201 = refl

pair4r202 : PairRow s4 (D.coord 202)
pair4r202 = refl

pair4r203 : PairRow s4 (D.coord 203)
pair4r203 = refl

pair4r204 : PairRow s4 (D.coord 204)
pair4r204 = refl

pair4r205 : PairRow s4 (D.coord 205)
pair4r205 = refl

pair4r206 : PairRow s4 (D.coord 206)
pair4r206 = refl

pair4r207 : PairRow s4 (D.coord 207)
pair4r207 = refl

pair4r208 : PairRow s4 (D.coord 208)
pair4r208 = refl

pair4r209 : PairRow s4 (D.coord 209)
pair4r209 = refl

pair4r210 : PairRow s4 (D.coord 210)
pair4r210 = refl

pair4r211 : PairRow s4 (D.coord 211)
pair4r211 = refl

pair4r212 : PairRow s4 (D.coord 212)
pair4r212 = refl

pair4r213 : PairRow s4 (D.coord 213)
pair4r213 = refl

pair4r214 : PairRow s4 (D.coord 214)
pair4r214 = refl

pair4r215 : PairRow s4 (D.coord 215)
pair4r215 = refl

pair4r216 : PairRow s4 (D.coord 216)
pair4r216 = refl

pair4r217 : PairRow s4 (D.coord 217)
pair4r217 = refl

pair4r218 : PairRow s4 (D.coord 218)
pair4r218 = refl

pair4r219 : PairRow s4 (D.coord 219)
pair4r219 = refl

pair4r220 : PairRow s4 (D.coord 220)
pair4r220 = refl

pair4r221 : PairRow s4 (D.coord 221)
pair4r221 = refl

pair4r222 : PairRow s4 (D.coord 222)
pair4r222 = refl

pair4r223 : PairRow s4 (D.coord 223)
pair4r223 = refl

pair4r224 : PairRow s4 (D.coord 224)
pair4r224 = refl

pair4r225 : PairRow s4 (D.coord 225)
pair4r225 = refl

pair4r226 : PairRow s4 (D.coord 226)
pair4r226 = refl

pair4r227 : PairRow s4 (D.coord 227)
pair4r227 = refl

pair4r228 : PairRow s4 (D.coord 228)
pair4r228 = refl

pair4r229 : PairRow s4 (D.coord 229)
pair4r229 = refl

pair4r230 : PairRow s4 (D.coord 230)
pair4r230 = refl

pair4r231 : PairRow s4 (D.coord 231)
pair4r231 = refl

pair4r232 : PairRow s4 (D.coord 232)
pair4r232 = refl

pair4r233 : PairRow s4 (D.coord 233)
pair4r233 = refl

pair4r234 : PairRow s4 (D.coord 234)
pair4r234 = refl

pair4r235 : PairRow s4 (D.coord 235)
pair4r235 = refl

pair4r236 : PairRow s4 (D.coord 236)
pair4r236 = refl

pair4r237 : PairRow s4 (D.coord 237)
pair4r237 = refl

pair4r238 : PairRow s4 (D.coord 238)
pair4r238 = refl

pair4r239 : PairRow s4 (D.coord 239)
pair4r239 = refl

pair4r240 : PairRow s4 (D.coord 240)
pair4r240 = refl

pair4r241 : PairRow s4 (D.coord 241)
pair4r241 = refl

pair4r242 : PairRow s4 (D.coord 242)
pair4r242 = refl

pair4r243 : PairRow s4 (D.coord 243)
pair4r243 = refl

pair4r244 : PairRow s4 (D.coord 244)
pair4r244 = refl

pair4r245 : PairRow s4 (D.coord 245)
pair4r245 = refl

pair4r246 : PairRow s4 (D.coord 246)
pair4r246 = refl

pair4r247 : PairRow s4 (D.coord 247)
pair4r247 = refl

rows4 : AllP (PairRow s4) coordinates
rows4 =
  pair4r0 ∷ᵃ
  pair4r1 ∷ᵃ
  pair4r2 ∷ᵃ
  pair4r3 ∷ᵃ
  pair4r4 ∷ᵃ
  pair4r5 ∷ᵃ
  pair4r6 ∷ᵃ
  pair4r7 ∷ᵃ
  pair4r8 ∷ᵃ
  pair4r9 ∷ᵃ
  pair4r10 ∷ᵃ
  pair4r11 ∷ᵃ
  pair4r12 ∷ᵃ
  pair4r13 ∷ᵃ
  pair4r14 ∷ᵃ
  pair4r15 ∷ᵃ
  pair4r16 ∷ᵃ
  pair4r17 ∷ᵃ
  pair4r18 ∷ᵃ
  pair4r19 ∷ᵃ
  pair4r20 ∷ᵃ
  pair4r21 ∷ᵃ
  pair4r22 ∷ᵃ
  pair4r23 ∷ᵃ
  pair4r24 ∷ᵃ
  pair4r25 ∷ᵃ
  pair4r26 ∷ᵃ
  pair4r27 ∷ᵃ
  pair4r28 ∷ᵃ
  pair4r29 ∷ᵃ
  pair4r30 ∷ᵃ
  pair4r31 ∷ᵃ
  pair4r32 ∷ᵃ
  pair4r33 ∷ᵃ
  pair4r34 ∷ᵃ
  pair4r35 ∷ᵃ
  pair4r36 ∷ᵃ
  pair4r37 ∷ᵃ
  pair4r38 ∷ᵃ
  pair4r39 ∷ᵃ
  pair4r40 ∷ᵃ
  pair4r41 ∷ᵃ
  pair4r42 ∷ᵃ
  pair4r43 ∷ᵃ
  pair4r44 ∷ᵃ
  pair4r45 ∷ᵃ
  pair4r46 ∷ᵃ
  pair4r47 ∷ᵃ
  pair4r48 ∷ᵃ
  pair4r49 ∷ᵃ
  pair4r50 ∷ᵃ
  pair4r51 ∷ᵃ
  pair4r52 ∷ᵃ
  pair4r53 ∷ᵃ
  pair4r54 ∷ᵃ
  pair4r55 ∷ᵃ
  pair4r56 ∷ᵃ
  pair4r57 ∷ᵃ
  pair4r58 ∷ᵃ
  pair4r59 ∷ᵃ
  pair4r60 ∷ᵃ
  pair4r61 ∷ᵃ
  pair4r62 ∷ᵃ
  pair4r63 ∷ᵃ
  pair4r64 ∷ᵃ
  pair4r65 ∷ᵃ
  pair4r66 ∷ᵃ
  pair4r67 ∷ᵃ
  pair4r68 ∷ᵃ
  pair4r69 ∷ᵃ
  pair4r70 ∷ᵃ
  pair4r71 ∷ᵃ
  pair4r72 ∷ᵃ
  pair4r73 ∷ᵃ
  pair4r74 ∷ᵃ
  pair4r75 ∷ᵃ
  pair4r76 ∷ᵃ
  pair4r77 ∷ᵃ
  pair4r78 ∷ᵃ
  pair4r79 ∷ᵃ
  pair4r80 ∷ᵃ
  pair4r81 ∷ᵃ
  pair4r82 ∷ᵃ
  pair4r83 ∷ᵃ
  pair4r84 ∷ᵃ
  pair4r85 ∷ᵃ
  pair4r86 ∷ᵃ
  pair4r87 ∷ᵃ
  pair4r88 ∷ᵃ
  pair4r89 ∷ᵃ
  pair4r90 ∷ᵃ
  pair4r91 ∷ᵃ
  pair4r92 ∷ᵃ
  pair4r93 ∷ᵃ
  pair4r94 ∷ᵃ
  pair4r95 ∷ᵃ
  pair4r96 ∷ᵃ
  pair4r97 ∷ᵃ
  pair4r98 ∷ᵃ
  pair4r99 ∷ᵃ
  pair4r100 ∷ᵃ
  pair4r101 ∷ᵃ
  pair4r102 ∷ᵃ
  pair4r103 ∷ᵃ
  pair4r104 ∷ᵃ
  pair4r105 ∷ᵃ
  pair4r106 ∷ᵃ
  pair4r107 ∷ᵃ
  pair4r108 ∷ᵃ
  pair4r109 ∷ᵃ
  pair4r110 ∷ᵃ
  pair4r111 ∷ᵃ
  pair4r112 ∷ᵃ
  pair4r113 ∷ᵃ
  pair4r114 ∷ᵃ
  pair4r115 ∷ᵃ
  pair4r116 ∷ᵃ
  pair4r117 ∷ᵃ
  pair4r118 ∷ᵃ
  pair4r119 ∷ᵃ
  pair4r120 ∷ᵃ
  pair4r121 ∷ᵃ
  pair4r122 ∷ᵃ
  pair4r123 ∷ᵃ
  pair4r124 ∷ᵃ
  pair4r125 ∷ᵃ
  pair4r126 ∷ᵃ
  pair4r127 ∷ᵃ
  pair4r128 ∷ᵃ
  pair4r129 ∷ᵃ
  pair4r130 ∷ᵃ
  pair4r131 ∷ᵃ
  pair4r132 ∷ᵃ
  pair4r133 ∷ᵃ
  pair4r134 ∷ᵃ
  pair4r135 ∷ᵃ
  pair4r136 ∷ᵃ
  pair4r137 ∷ᵃ
  pair4r138 ∷ᵃ
  pair4r139 ∷ᵃ
  pair4r140 ∷ᵃ
  pair4r141 ∷ᵃ
  pair4r142 ∷ᵃ
  pair4r143 ∷ᵃ
  pair4r144 ∷ᵃ
  pair4r145 ∷ᵃ
  pair4r146 ∷ᵃ
  pair4r147 ∷ᵃ
  pair4r148 ∷ᵃ
  pair4r149 ∷ᵃ
  pair4r150 ∷ᵃ
  pair4r151 ∷ᵃ
  pair4r152 ∷ᵃ
  pair4r153 ∷ᵃ
  pair4r154 ∷ᵃ
  pair4r155 ∷ᵃ
  pair4r156 ∷ᵃ
  pair4r157 ∷ᵃ
  pair4r158 ∷ᵃ
  pair4r159 ∷ᵃ
  pair4r160 ∷ᵃ
  pair4r161 ∷ᵃ
  pair4r162 ∷ᵃ
  pair4r163 ∷ᵃ
  pair4r164 ∷ᵃ
  pair4r165 ∷ᵃ
  pair4r166 ∷ᵃ
  pair4r167 ∷ᵃ
  pair4r168 ∷ᵃ
  pair4r169 ∷ᵃ
  pair4r170 ∷ᵃ
  pair4r171 ∷ᵃ
  pair4r172 ∷ᵃ
  pair4r173 ∷ᵃ
  pair4r174 ∷ᵃ
  pair4r175 ∷ᵃ
  pair4r176 ∷ᵃ
  pair4r177 ∷ᵃ
  pair4r178 ∷ᵃ
  pair4r179 ∷ᵃ
  pair4r180 ∷ᵃ
  pair4r181 ∷ᵃ
  pair4r182 ∷ᵃ
  pair4r183 ∷ᵃ
  pair4r184 ∷ᵃ
  pair4r185 ∷ᵃ
  pair4r186 ∷ᵃ
  pair4r187 ∷ᵃ
  pair4r188 ∷ᵃ
  pair4r189 ∷ᵃ
  pair4r190 ∷ᵃ
  pair4r191 ∷ᵃ
  pair4r192 ∷ᵃ
  pair4r193 ∷ᵃ
  pair4r194 ∷ᵃ
  pair4r195 ∷ᵃ
  pair4r196 ∷ᵃ
  pair4r197 ∷ᵃ
  pair4r198 ∷ᵃ
  pair4r199 ∷ᵃ
  pair4r200 ∷ᵃ
  pair4r201 ∷ᵃ
  pair4r202 ∷ᵃ
  pair4r203 ∷ᵃ
  pair4r204 ∷ᵃ
  pair4r205 ∷ᵃ
  pair4r206 ∷ᵃ
  pair4r207 ∷ᵃ
  pair4r208 ∷ᵃ
  pair4r209 ∷ᵃ
  pair4r210 ∷ᵃ
  pair4r211 ∷ᵃ
  pair4r212 ∷ᵃ
  pair4r213 ∷ᵃ
  pair4r214 ∷ᵃ
  pair4r215 ∷ᵃ
  pair4r216 ∷ᵃ
  pair4r217 ∷ᵃ
  pair4r218 ∷ᵃ
  pair4r219 ∷ᵃ
  pair4r220 ∷ᵃ
  pair4r221 ∷ᵃ
  pair4r222 ∷ᵃ
  pair4r223 ∷ᵃ
  pair4r224 ∷ᵃ
  pair4r225 ∷ᵃ
  pair4r226 ∷ᵃ
  pair4r227 ∷ᵃ
  pair4r228 ∷ᵃ
  pair4r229 ∷ᵃ
  pair4r230 ∷ᵃ
  pair4r231 ∷ᵃ
  pair4r232 ∷ᵃ
  pair4r233 ∷ᵃ
  pair4r234 ∷ᵃ
  pair4r235 ∷ᵃ
  pair4r236 ∷ᵃ
  pair4r237 ∷ᵃ
  pair4r238 ∷ᵃ
  pair4r239 ∷ᵃ
  pair4r240 ∷ᵃ
  pair4r241 ∷ᵃ
  pair4r242 ∷ᵃ
  pair4r243 ∷ᵃ
  pair4r244 ∷ᵃ
  pair4r245 ∷ᵃ
  pair4r246 ∷ᵃ
  pair4r247 ∷ᵃ []ᵃ

pair5r0 : PairRow s5 (D.coord 0)
pair5r0 = refl

pair5r1 : PairRow s5 (D.coord 1)
pair5r1 = refl

pair5r2 : PairRow s5 (D.coord 2)
pair5r2 = refl

pair5r3 : PairRow s5 (D.coord 3)
pair5r3 = refl

pair5r4 : PairRow s5 (D.coord 4)
pair5r4 = refl

pair5r5 : PairRow s5 (D.coord 5)
pair5r5 = refl

pair5r6 : PairRow s5 (D.coord 6)
pair5r6 = refl

pair5r7 : PairRow s5 (D.coord 7)
pair5r7 = refl

pair5r8 : PairRow s5 (D.coord 8)
pair5r8 = refl

pair5r9 : PairRow s5 (D.coord 9)
pair5r9 = refl

pair5r10 : PairRow s5 (D.coord 10)
pair5r10 = refl

pair5r11 : PairRow s5 (D.coord 11)
pair5r11 = refl

pair5r12 : PairRow s5 (D.coord 12)
pair5r12 = refl

pair5r13 : PairRow s5 (D.coord 13)
pair5r13 = refl

pair5r14 : PairRow s5 (D.coord 14)
pair5r14 = refl

pair5r15 : PairRow s5 (D.coord 15)
pair5r15 = refl

pair5r16 : PairRow s5 (D.coord 16)
pair5r16 = refl

pair5r17 : PairRow s5 (D.coord 17)
pair5r17 = refl

pair5r18 : PairRow s5 (D.coord 18)
pair5r18 = refl

pair5r19 : PairRow s5 (D.coord 19)
pair5r19 = refl

pair5r20 : PairRow s5 (D.coord 20)
pair5r20 = refl

pair5r21 : PairRow s5 (D.coord 21)
pair5r21 = refl

pair5r22 : PairRow s5 (D.coord 22)
pair5r22 = refl

pair5r23 : PairRow s5 (D.coord 23)
pair5r23 = refl

pair5r24 : PairRow s5 (D.coord 24)
pair5r24 = refl

pair5r25 : PairRow s5 (D.coord 25)
pair5r25 = refl

pair5r26 : PairRow s5 (D.coord 26)
pair5r26 = refl

pair5r27 : PairRow s5 (D.coord 27)
pair5r27 = refl

pair5r28 : PairRow s5 (D.coord 28)
pair5r28 = refl

pair5r29 : PairRow s5 (D.coord 29)
pair5r29 = refl

pair5r30 : PairRow s5 (D.coord 30)
pair5r30 = refl

pair5r31 : PairRow s5 (D.coord 31)
pair5r31 = refl

pair5r32 : PairRow s5 (D.coord 32)
pair5r32 = refl

pair5r33 : PairRow s5 (D.coord 33)
pair5r33 = refl

pair5r34 : PairRow s5 (D.coord 34)
pair5r34 = refl

pair5r35 : PairRow s5 (D.coord 35)
pair5r35 = refl

pair5r36 : PairRow s5 (D.coord 36)
pair5r36 = refl

pair5r37 : PairRow s5 (D.coord 37)
pair5r37 = refl

pair5r38 : PairRow s5 (D.coord 38)
pair5r38 = refl

pair5r39 : PairRow s5 (D.coord 39)
pair5r39 = refl

pair5r40 : PairRow s5 (D.coord 40)
pair5r40 = refl

pair5r41 : PairRow s5 (D.coord 41)
pair5r41 = refl

pair5r42 : PairRow s5 (D.coord 42)
pair5r42 = refl

pair5r43 : PairRow s5 (D.coord 43)
pair5r43 = refl

pair5r44 : PairRow s5 (D.coord 44)
pair5r44 = refl

pair5r45 : PairRow s5 (D.coord 45)
pair5r45 = refl

pair5r46 : PairRow s5 (D.coord 46)
pair5r46 = refl

pair5r47 : PairRow s5 (D.coord 47)
pair5r47 = refl

pair5r48 : PairRow s5 (D.coord 48)
pair5r48 = refl

pair5r49 : PairRow s5 (D.coord 49)
pair5r49 = refl

pair5r50 : PairRow s5 (D.coord 50)
pair5r50 = refl

pair5r51 : PairRow s5 (D.coord 51)
pair5r51 = refl

pair5r52 : PairRow s5 (D.coord 52)
pair5r52 = refl

pair5r53 : PairRow s5 (D.coord 53)
pair5r53 = refl

pair5r54 : PairRow s5 (D.coord 54)
pair5r54 = refl

pair5r55 : PairRow s5 (D.coord 55)
pair5r55 = refl

pair5r56 : PairRow s5 (D.coord 56)
pair5r56 = refl

pair5r57 : PairRow s5 (D.coord 57)
pair5r57 = refl

pair5r58 : PairRow s5 (D.coord 58)
pair5r58 = refl

pair5r59 : PairRow s5 (D.coord 59)
pair5r59 = refl

pair5r60 : PairRow s5 (D.coord 60)
pair5r60 = refl

pair5r61 : PairRow s5 (D.coord 61)
pair5r61 = refl

pair5r62 : PairRow s5 (D.coord 62)
pair5r62 = refl

pair5r63 : PairRow s5 (D.coord 63)
pair5r63 = refl

pair5r64 : PairRow s5 (D.coord 64)
pair5r64 = refl

pair5r65 : PairRow s5 (D.coord 65)
pair5r65 = refl

pair5r66 : PairRow s5 (D.coord 66)
pair5r66 = refl

pair5r67 : PairRow s5 (D.coord 67)
pair5r67 = refl

pair5r68 : PairRow s5 (D.coord 68)
pair5r68 = refl

pair5r69 : PairRow s5 (D.coord 69)
pair5r69 = refl

pair5r70 : PairRow s5 (D.coord 70)
pair5r70 = refl

pair5r71 : PairRow s5 (D.coord 71)
pair5r71 = refl

pair5r72 : PairRow s5 (D.coord 72)
pair5r72 = refl

pair5r73 : PairRow s5 (D.coord 73)
pair5r73 = refl

pair5r74 : PairRow s5 (D.coord 74)
pair5r74 = refl

pair5r75 : PairRow s5 (D.coord 75)
pair5r75 = refl

pair5r76 : PairRow s5 (D.coord 76)
pair5r76 = refl

pair5r77 : PairRow s5 (D.coord 77)
pair5r77 = refl

pair5r78 : PairRow s5 (D.coord 78)
pair5r78 = refl

pair5r79 : PairRow s5 (D.coord 79)
pair5r79 = refl

pair5r80 : PairRow s5 (D.coord 80)
pair5r80 = refl

pair5r81 : PairRow s5 (D.coord 81)
pair5r81 = refl

pair5r82 : PairRow s5 (D.coord 82)
pair5r82 = refl

pair5r83 : PairRow s5 (D.coord 83)
pair5r83 = refl

pair5r84 : PairRow s5 (D.coord 84)
pair5r84 = refl

pair5r85 : PairRow s5 (D.coord 85)
pair5r85 = refl

pair5r86 : PairRow s5 (D.coord 86)
pair5r86 = refl

pair5r87 : PairRow s5 (D.coord 87)
pair5r87 = refl

pair5r88 : PairRow s5 (D.coord 88)
pair5r88 = refl

pair5r89 : PairRow s5 (D.coord 89)
pair5r89 = refl

pair5r90 : PairRow s5 (D.coord 90)
pair5r90 = refl

pair5r91 : PairRow s5 (D.coord 91)
pair5r91 = refl

pair5r92 : PairRow s5 (D.coord 92)
pair5r92 = refl

pair5r93 : PairRow s5 (D.coord 93)
pair5r93 = refl

pair5r94 : PairRow s5 (D.coord 94)
pair5r94 = refl

pair5r95 : PairRow s5 (D.coord 95)
pair5r95 = refl

pair5r96 : PairRow s5 (D.coord 96)
pair5r96 = refl

pair5r97 : PairRow s5 (D.coord 97)
pair5r97 = refl

pair5r98 : PairRow s5 (D.coord 98)
pair5r98 = refl

pair5r99 : PairRow s5 (D.coord 99)
pair5r99 = refl

pair5r100 : PairRow s5 (D.coord 100)
pair5r100 = refl

pair5r101 : PairRow s5 (D.coord 101)
pair5r101 = refl

pair5r102 : PairRow s5 (D.coord 102)
pair5r102 = refl

pair5r103 : PairRow s5 (D.coord 103)
pair5r103 = refl

pair5r104 : PairRow s5 (D.coord 104)
pair5r104 = refl

pair5r105 : PairRow s5 (D.coord 105)
pair5r105 = refl

pair5r106 : PairRow s5 (D.coord 106)
pair5r106 = refl

pair5r107 : PairRow s5 (D.coord 107)
pair5r107 = refl

pair5r108 : PairRow s5 (D.coord 108)
pair5r108 = refl

pair5r109 : PairRow s5 (D.coord 109)
pair5r109 = refl

pair5r110 : PairRow s5 (D.coord 110)
pair5r110 = refl

pair5r111 : PairRow s5 (D.coord 111)
pair5r111 = refl

pair5r112 : PairRow s5 (D.coord 112)
pair5r112 = refl

pair5r113 : PairRow s5 (D.coord 113)
pair5r113 = refl

pair5r114 : PairRow s5 (D.coord 114)
pair5r114 = refl

pair5r115 : PairRow s5 (D.coord 115)
pair5r115 = refl

pair5r116 : PairRow s5 (D.coord 116)
pair5r116 = refl

pair5r117 : PairRow s5 (D.coord 117)
pair5r117 = refl

pair5r118 : PairRow s5 (D.coord 118)
pair5r118 = refl

pair5r119 : PairRow s5 (D.coord 119)
pair5r119 = refl

pair5r120 : PairRow s5 (D.coord 120)
pair5r120 = refl

pair5r121 : PairRow s5 (D.coord 121)
pair5r121 = refl

pair5r122 : PairRow s5 (D.coord 122)
pair5r122 = refl

pair5r123 : PairRow s5 (D.coord 123)
pair5r123 = refl

pair5r124 : PairRow s5 (D.coord 124)
pair5r124 = refl

pair5r125 : PairRow s5 (D.coord 125)
pair5r125 = refl

pair5r126 : PairRow s5 (D.coord 126)
pair5r126 = refl

pair5r127 : PairRow s5 (D.coord 127)
pair5r127 = refl

pair5r128 : PairRow s5 (D.coord 128)
pair5r128 = refl

pair5r129 : PairRow s5 (D.coord 129)
pair5r129 = refl

pair5r130 : PairRow s5 (D.coord 130)
pair5r130 = refl

pair5r131 : PairRow s5 (D.coord 131)
pair5r131 = refl

pair5r132 : PairRow s5 (D.coord 132)
pair5r132 = refl

pair5r133 : PairRow s5 (D.coord 133)
pair5r133 = refl

pair5r134 : PairRow s5 (D.coord 134)
pair5r134 = refl

pair5r135 : PairRow s5 (D.coord 135)
pair5r135 = refl

pair5r136 : PairRow s5 (D.coord 136)
pair5r136 = refl

pair5r137 : PairRow s5 (D.coord 137)
pair5r137 = refl

pair5r138 : PairRow s5 (D.coord 138)
pair5r138 = refl

pair5r139 : PairRow s5 (D.coord 139)
pair5r139 = refl

pair5r140 : PairRow s5 (D.coord 140)
pair5r140 = refl

pair5r141 : PairRow s5 (D.coord 141)
pair5r141 = refl

pair5r142 : PairRow s5 (D.coord 142)
pair5r142 = refl

pair5r143 : PairRow s5 (D.coord 143)
pair5r143 = refl

pair5r144 : PairRow s5 (D.coord 144)
pair5r144 = refl

pair5r145 : PairRow s5 (D.coord 145)
pair5r145 = refl

pair5r146 : PairRow s5 (D.coord 146)
pair5r146 = refl

pair5r147 : PairRow s5 (D.coord 147)
pair5r147 = refl

pair5r148 : PairRow s5 (D.coord 148)
pair5r148 = refl

pair5r149 : PairRow s5 (D.coord 149)
pair5r149 = refl

pair5r150 : PairRow s5 (D.coord 150)
pair5r150 = refl

pair5r151 : PairRow s5 (D.coord 151)
pair5r151 = refl

pair5r152 : PairRow s5 (D.coord 152)
pair5r152 = refl

pair5r153 : PairRow s5 (D.coord 153)
pair5r153 = refl

pair5r154 : PairRow s5 (D.coord 154)
pair5r154 = refl

pair5r155 : PairRow s5 (D.coord 155)
pair5r155 = refl

pair5r156 : PairRow s5 (D.coord 156)
pair5r156 = refl

pair5r157 : PairRow s5 (D.coord 157)
pair5r157 = refl

pair5r158 : PairRow s5 (D.coord 158)
pair5r158 = refl

pair5r159 : PairRow s5 (D.coord 159)
pair5r159 = refl

pair5r160 : PairRow s5 (D.coord 160)
pair5r160 = refl

pair5r161 : PairRow s5 (D.coord 161)
pair5r161 = refl

pair5r162 : PairRow s5 (D.coord 162)
pair5r162 = refl

pair5r163 : PairRow s5 (D.coord 163)
pair5r163 = refl

pair5r164 : PairRow s5 (D.coord 164)
pair5r164 = refl

pair5r165 : PairRow s5 (D.coord 165)
pair5r165 = refl

pair5r166 : PairRow s5 (D.coord 166)
pair5r166 = refl

pair5r167 : PairRow s5 (D.coord 167)
pair5r167 = refl

pair5r168 : PairRow s5 (D.coord 168)
pair5r168 = refl

pair5r169 : PairRow s5 (D.coord 169)
pair5r169 = refl

pair5r170 : PairRow s5 (D.coord 170)
pair5r170 = refl

pair5r171 : PairRow s5 (D.coord 171)
pair5r171 = refl

pair5r172 : PairRow s5 (D.coord 172)
pair5r172 = refl

pair5r173 : PairRow s5 (D.coord 173)
pair5r173 = refl

pair5r174 : PairRow s5 (D.coord 174)
pair5r174 = refl

pair5r175 : PairRow s5 (D.coord 175)
pair5r175 = refl

pair5r176 : PairRow s5 (D.coord 176)
pair5r176 = refl

pair5r177 : PairRow s5 (D.coord 177)
pair5r177 = refl

pair5r178 : PairRow s5 (D.coord 178)
pair5r178 = refl

pair5r179 : PairRow s5 (D.coord 179)
pair5r179 = refl

pair5r180 : PairRow s5 (D.coord 180)
pair5r180 = refl

pair5r181 : PairRow s5 (D.coord 181)
pair5r181 = refl

pair5r182 : PairRow s5 (D.coord 182)
pair5r182 = refl

pair5r183 : PairRow s5 (D.coord 183)
pair5r183 = refl

pair5r184 : PairRow s5 (D.coord 184)
pair5r184 = refl

pair5r185 : PairRow s5 (D.coord 185)
pair5r185 = refl

pair5r186 : PairRow s5 (D.coord 186)
pair5r186 = refl

pair5r187 : PairRow s5 (D.coord 187)
pair5r187 = refl

pair5r188 : PairRow s5 (D.coord 188)
pair5r188 = refl

pair5r189 : PairRow s5 (D.coord 189)
pair5r189 = refl

pair5r190 : PairRow s5 (D.coord 190)
pair5r190 = refl

pair5r191 : PairRow s5 (D.coord 191)
pair5r191 = refl

pair5r192 : PairRow s5 (D.coord 192)
pair5r192 = refl

pair5r193 : PairRow s5 (D.coord 193)
pair5r193 = refl

pair5r194 : PairRow s5 (D.coord 194)
pair5r194 = refl

pair5r195 : PairRow s5 (D.coord 195)
pair5r195 = refl

pair5r196 : PairRow s5 (D.coord 196)
pair5r196 = refl

pair5r197 : PairRow s5 (D.coord 197)
pair5r197 = refl

pair5r198 : PairRow s5 (D.coord 198)
pair5r198 = refl

pair5r199 : PairRow s5 (D.coord 199)
pair5r199 = refl

pair5r200 : PairRow s5 (D.coord 200)
pair5r200 = refl

pair5r201 : PairRow s5 (D.coord 201)
pair5r201 = refl

pair5r202 : PairRow s5 (D.coord 202)
pair5r202 = refl

pair5r203 : PairRow s5 (D.coord 203)
pair5r203 = refl

pair5r204 : PairRow s5 (D.coord 204)
pair5r204 = refl

pair5r205 : PairRow s5 (D.coord 205)
pair5r205 = refl

pair5r206 : PairRow s5 (D.coord 206)
pair5r206 = refl

pair5r207 : PairRow s5 (D.coord 207)
pair5r207 = refl

pair5r208 : PairRow s5 (D.coord 208)
pair5r208 = refl

pair5r209 : PairRow s5 (D.coord 209)
pair5r209 = refl

pair5r210 : PairRow s5 (D.coord 210)
pair5r210 = refl

pair5r211 : PairRow s5 (D.coord 211)
pair5r211 = refl

pair5r212 : PairRow s5 (D.coord 212)
pair5r212 = refl

pair5r213 : PairRow s5 (D.coord 213)
pair5r213 = refl

pair5r214 : PairRow s5 (D.coord 214)
pair5r214 = refl

pair5r215 : PairRow s5 (D.coord 215)
pair5r215 = refl

pair5r216 : PairRow s5 (D.coord 216)
pair5r216 = refl

pair5r217 : PairRow s5 (D.coord 217)
pair5r217 = refl

pair5r218 : PairRow s5 (D.coord 218)
pair5r218 = refl

pair5r219 : PairRow s5 (D.coord 219)
pair5r219 = refl

pair5r220 : PairRow s5 (D.coord 220)
pair5r220 = refl

pair5r221 : PairRow s5 (D.coord 221)
pair5r221 = refl

pair5r222 : PairRow s5 (D.coord 222)
pair5r222 = refl

pair5r223 : PairRow s5 (D.coord 223)
pair5r223 = refl

pair5r224 : PairRow s5 (D.coord 224)
pair5r224 = refl

pair5r225 : PairRow s5 (D.coord 225)
pair5r225 = refl

pair5r226 : PairRow s5 (D.coord 226)
pair5r226 = refl

pair5r227 : PairRow s5 (D.coord 227)
pair5r227 = refl

pair5r228 : PairRow s5 (D.coord 228)
pair5r228 = refl

pair5r229 : PairRow s5 (D.coord 229)
pair5r229 = refl

pair5r230 : PairRow s5 (D.coord 230)
pair5r230 = refl

pair5r231 : PairRow s5 (D.coord 231)
pair5r231 = refl

pair5r232 : PairRow s5 (D.coord 232)
pair5r232 = refl

pair5r233 : PairRow s5 (D.coord 233)
pair5r233 = refl

pair5r234 : PairRow s5 (D.coord 234)
pair5r234 = refl

pair5r235 : PairRow s5 (D.coord 235)
pair5r235 = refl

pair5r236 : PairRow s5 (D.coord 236)
pair5r236 = refl

pair5r237 : PairRow s5 (D.coord 237)
pair5r237 = refl

pair5r238 : PairRow s5 (D.coord 238)
pair5r238 = refl

pair5r239 : PairRow s5 (D.coord 239)
pair5r239 = refl

pair5r240 : PairRow s5 (D.coord 240)
pair5r240 = refl

pair5r241 : PairRow s5 (D.coord 241)
pair5r241 = refl

pair5r242 : PairRow s5 (D.coord 242)
pair5r242 = refl

pair5r243 : PairRow s5 (D.coord 243)
pair5r243 = refl

pair5r244 : PairRow s5 (D.coord 244)
pair5r244 = refl

pair5r245 : PairRow s5 (D.coord 245)
pair5r245 = refl

pair5r246 : PairRow s5 (D.coord 246)
pair5r246 = refl

pair5r247 : PairRow s5 (D.coord 247)
pair5r247 = refl

rows5 : AllP (PairRow s5) coordinates
rows5 =
  pair5r0 ∷ᵃ
  pair5r1 ∷ᵃ
  pair5r2 ∷ᵃ
  pair5r3 ∷ᵃ
  pair5r4 ∷ᵃ
  pair5r5 ∷ᵃ
  pair5r6 ∷ᵃ
  pair5r7 ∷ᵃ
  pair5r8 ∷ᵃ
  pair5r9 ∷ᵃ
  pair5r10 ∷ᵃ
  pair5r11 ∷ᵃ
  pair5r12 ∷ᵃ
  pair5r13 ∷ᵃ
  pair5r14 ∷ᵃ
  pair5r15 ∷ᵃ
  pair5r16 ∷ᵃ
  pair5r17 ∷ᵃ
  pair5r18 ∷ᵃ
  pair5r19 ∷ᵃ
  pair5r20 ∷ᵃ
  pair5r21 ∷ᵃ
  pair5r22 ∷ᵃ
  pair5r23 ∷ᵃ
  pair5r24 ∷ᵃ
  pair5r25 ∷ᵃ
  pair5r26 ∷ᵃ
  pair5r27 ∷ᵃ
  pair5r28 ∷ᵃ
  pair5r29 ∷ᵃ
  pair5r30 ∷ᵃ
  pair5r31 ∷ᵃ
  pair5r32 ∷ᵃ
  pair5r33 ∷ᵃ
  pair5r34 ∷ᵃ
  pair5r35 ∷ᵃ
  pair5r36 ∷ᵃ
  pair5r37 ∷ᵃ
  pair5r38 ∷ᵃ
  pair5r39 ∷ᵃ
  pair5r40 ∷ᵃ
  pair5r41 ∷ᵃ
  pair5r42 ∷ᵃ
  pair5r43 ∷ᵃ
  pair5r44 ∷ᵃ
  pair5r45 ∷ᵃ
  pair5r46 ∷ᵃ
  pair5r47 ∷ᵃ
  pair5r48 ∷ᵃ
  pair5r49 ∷ᵃ
  pair5r50 ∷ᵃ
  pair5r51 ∷ᵃ
  pair5r52 ∷ᵃ
  pair5r53 ∷ᵃ
  pair5r54 ∷ᵃ
  pair5r55 ∷ᵃ
  pair5r56 ∷ᵃ
  pair5r57 ∷ᵃ
  pair5r58 ∷ᵃ
  pair5r59 ∷ᵃ
  pair5r60 ∷ᵃ
  pair5r61 ∷ᵃ
  pair5r62 ∷ᵃ
  pair5r63 ∷ᵃ
  pair5r64 ∷ᵃ
  pair5r65 ∷ᵃ
  pair5r66 ∷ᵃ
  pair5r67 ∷ᵃ
  pair5r68 ∷ᵃ
  pair5r69 ∷ᵃ
  pair5r70 ∷ᵃ
  pair5r71 ∷ᵃ
  pair5r72 ∷ᵃ
  pair5r73 ∷ᵃ
  pair5r74 ∷ᵃ
  pair5r75 ∷ᵃ
  pair5r76 ∷ᵃ
  pair5r77 ∷ᵃ
  pair5r78 ∷ᵃ
  pair5r79 ∷ᵃ
  pair5r80 ∷ᵃ
  pair5r81 ∷ᵃ
  pair5r82 ∷ᵃ
  pair5r83 ∷ᵃ
  pair5r84 ∷ᵃ
  pair5r85 ∷ᵃ
  pair5r86 ∷ᵃ
  pair5r87 ∷ᵃ
  pair5r88 ∷ᵃ
  pair5r89 ∷ᵃ
  pair5r90 ∷ᵃ
  pair5r91 ∷ᵃ
  pair5r92 ∷ᵃ
  pair5r93 ∷ᵃ
  pair5r94 ∷ᵃ
  pair5r95 ∷ᵃ
  pair5r96 ∷ᵃ
  pair5r97 ∷ᵃ
  pair5r98 ∷ᵃ
  pair5r99 ∷ᵃ
  pair5r100 ∷ᵃ
  pair5r101 ∷ᵃ
  pair5r102 ∷ᵃ
  pair5r103 ∷ᵃ
  pair5r104 ∷ᵃ
  pair5r105 ∷ᵃ
  pair5r106 ∷ᵃ
  pair5r107 ∷ᵃ
  pair5r108 ∷ᵃ
  pair5r109 ∷ᵃ
  pair5r110 ∷ᵃ
  pair5r111 ∷ᵃ
  pair5r112 ∷ᵃ
  pair5r113 ∷ᵃ
  pair5r114 ∷ᵃ
  pair5r115 ∷ᵃ
  pair5r116 ∷ᵃ
  pair5r117 ∷ᵃ
  pair5r118 ∷ᵃ
  pair5r119 ∷ᵃ
  pair5r120 ∷ᵃ
  pair5r121 ∷ᵃ
  pair5r122 ∷ᵃ
  pair5r123 ∷ᵃ
  pair5r124 ∷ᵃ
  pair5r125 ∷ᵃ
  pair5r126 ∷ᵃ
  pair5r127 ∷ᵃ
  pair5r128 ∷ᵃ
  pair5r129 ∷ᵃ
  pair5r130 ∷ᵃ
  pair5r131 ∷ᵃ
  pair5r132 ∷ᵃ
  pair5r133 ∷ᵃ
  pair5r134 ∷ᵃ
  pair5r135 ∷ᵃ
  pair5r136 ∷ᵃ
  pair5r137 ∷ᵃ
  pair5r138 ∷ᵃ
  pair5r139 ∷ᵃ
  pair5r140 ∷ᵃ
  pair5r141 ∷ᵃ
  pair5r142 ∷ᵃ
  pair5r143 ∷ᵃ
  pair5r144 ∷ᵃ
  pair5r145 ∷ᵃ
  pair5r146 ∷ᵃ
  pair5r147 ∷ᵃ
  pair5r148 ∷ᵃ
  pair5r149 ∷ᵃ
  pair5r150 ∷ᵃ
  pair5r151 ∷ᵃ
  pair5r152 ∷ᵃ
  pair5r153 ∷ᵃ
  pair5r154 ∷ᵃ
  pair5r155 ∷ᵃ
  pair5r156 ∷ᵃ
  pair5r157 ∷ᵃ
  pair5r158 ∷ᵃ
  pair5r159 ∷ᵃ
  pair5r160 ∷ᵃ
  pair5r161 ∷ᵃ
  pair5r162 ∷ᵃ
  pair5r163 ∷ᵃ
  pair5r164 ∷ᵃ
  pair5r165 ∷ᵃ
  pair5r166 ∷ᵃ
  pair5r167 ∷ᵃ
  pair5r168 ∷ᵃ
  pair5r169 ∷ᵃ
  pair5r170 ∷ᵃ
  pair5r171 ∷ᵃ
  pair5r172 ∷ᵃ
  pair5r173 ∷ᵃ
  pair5r174 ∷ᵃ
  pair5r175 ∷ᵃ
  pair5r176 ∷ᵃ
  pair5r177 ∷ᵃ
  pair5r178 ∷ᵃ
  pair5r179 ∷ᵃ
  pair5r180 ∷ᵃ
  pair5r181 ∷ᵃ
  pair5r182 ∷ᵃ
  pair5r183 ∷ᵃ
  pair5r184 ∷ᵃ
  pair5r185 ∷ᵃ
  pair5r186 ∷ᵃ
  pair5r187 ∷ᵃ
  pair5r188 ∷ᵃ
  pair5r189 ∷ᵃ
  pair5r190 ∷ᵃ
  pair5r191 ∷ᵃ
  pair5r192 ∷ᵃ
  pair5r193 ∷ᵃ
  pair5r194 ∷ᵃ
  pair5r195 ∷ᵃ
  pair5r196 ∷ᵃ
  pair5r197 ∷ᵃ
  pair5r198 ∷ᵃ
  pair5r199 ∷ᵃ
  pair5r200 ∷ᵃ
  pair5r201 ∷ᵃ
  pair5r202 ∷ᵃ
  pair5r203 ∷ᵃ
  pair5r204 ∷ᵃ
  pair5r205 ∷ᵃ
  pair5r206 ∷ᵃ
  pair5r207 ∷ᵃ
  pair5r208 ∷ᵃ
  pair5r209 ∷ᵃ
  pair5r210 ∷ᵃ
  pair5r211 ∷ᵃ
  pair5r212 ∷ᵃ
  pair5r213 ∷ᵃ
  pair5r214 ∷ᵃ
  pair5r215 ∷ᵃ
  pair5r216 ∷ᵃ
  pair5r217 ∷ᵃ
  pair5r218 ∷ᵃ
  pair5r219 ∷ᵃ
  pair5r220 ∷ᵃ
  pair5r221 ∷ᵃ
  pair5r222 ∷ᵃ
  pair5r223 ∷ᵃ
  pair5r224 ∷ᵃ
  pair5r225 ∷ᵃ
  pair5r226 ∷ᵃ
  pair5r227 ∷ᵃ
  pair5r228 ∷ᵃ
  pair5r229 ∷ᵃ
  pair5r230 ∷ᵃ
  pair5r231 ∷ᵃ
  pair5r232 ∷ᵃ
  pair5r233 ∷ᵃ
  pair5r234 ∷ᵃ
  pair5r235 ∷ᵃ
  pair5r236 ∷ᵃ
  pair5r237 ∷ᵃ
  pair5r238 ∷ᵃ
  pair5r239 ∷ᵃ
  pair5r240 ∷ᵃ
  pair5r241 ∷ᵃ
  pair5r242 ∷ᵃ
  pair5r243 ∷ᵃ
  pair5r244 ∷ᵃ
  pair5r245 ∷ᵃ
  pair5r246 ∷ᵃ
  pair5r247 ∷ᵃ []ᵃ

pair6r0 : PairRow s6 (D.coord 0)
pair6r0 = refl

pair6r1 : PairRow s6 (D.coord 1)
pair6r1 = refl

pair6r2 : PairRow s6 (D.coord 2)
pair6r2 = refl

pair6r3 : PairRow s6 (D.coord 3)
pair6r3 = refl

pair6r4 : PairRow s6 (D.coord 4)
pair6r4 = refl

pair6r5 : PairRow s6 (D.coord 5)
pair6r5 = refl

pair6r6 : PairRow s6 (D.coord 6)
pair6r6 = refl

pair6r7 : PairRow s6 (D.coord 7)
pair6r7 = refl

pair6r8 : PairRow s6 (D.coord 8)
pair6r8 = refl

pair6r9 : PairRow s6 (D.coord 9)
pair6r9 = refl

pair6r10 : PairRow s6 (D.coord 10)
pair6r10 = refl

pair6r11 : PairRow s6 (D.coord 11)
pair6r11 = refl

pair6r12 : PairRow s6 (D.coord 12)
pair6r12 = refl

pair6r13 : PairRow s6 (D.coord 13)
pair6r13 = refl

pair6r14 : PairRow s6 (D.coord 14)
pair6r14 = refl

pair6r15 : PairRow s6 (D.coord 15)
pair6r15 = refl

pair6r16 : PairRow s6 (D.coord 16)
pair6r16 = refl

pair6r17 : PairRow s6 (D.coord 17)
pair6r17 = refl

pair6r18 : PairRow s6 (D.coord 18)
pair6r18 = refl

pair6r19 : PairRow s6 (D.coord 19)
pair6r19 = refl

pair6r20 : PairRow s6 (D.coord 20)
pair6r20 = refl

pair6r21 : PairRow s6 (D.coord 21)
pair6r21 = refl

pair6r22 : PairRow s6 (D.coord 22)
pair6r22 = refl

pair6r23 : PairRow s6 (D.coord 23)
pair6r23 = refl

pair6r24 : PairRow s6 (D.coord 24)
pair6r24 = refl

pair6r25 : PairRow s6 (D.coord 25)
pair6r25 = refl

pair6r26 : PairRow s6 (D.coord 26)
pair6r26 = refl

pair6r27 : PairRow s6 (D.coord 27)
pair6r27 = refl

pair6r28 : PairRow s6 (D.coord 28)
pair6r28 = refl

pair6r29 : PairRow s6 (D.coord 29)
pair6r29 = refl

pair6r30 : PairRow s6 (D.coord 30)
pair6r30 = refl

pair6r31 : PairRow s6 (D.coord 31)
pair6r31 = refl

pair6r32 : PairRow s6 (D.coord 32)
pair6r32 = refl

pair6r33 : PairRow s6 (D.coord 33)
pair6r33 = refl

pair6r34 : PairRow s6 (D.coord 34)
pair6r34 = refl

pair6r35 : PairRow s6 (D.coord 35)
pair6r35 = refl

pair6r36 : PairRow s6 (D.coord 36)
pair6r36 = refl

pair6r37 : PairRow s6 (D.coord 37)
pair6r37 = refl

pair6r38 : PairRow s6 (D.coord 38)
pair6r38 = refl

pair6r39 : PairRow s6 (D.coord 39)
pair6r39 = refl

pair6r40 : PairRow s6 (D.coord 40)
pair6r40 = refl

pair6r41 : PairRow s6 (D.coord 41)
pair6r41 = refl

pair6r42 : PairRow s6 (D.coord 42)
pair6r42 = refl

pair6r43 : PairRow s6 (D.coord 43)
pair6r43 = refl

pair6r44 : PairRow s6 (D.coord 44)
pair6r44 = refl

pair6r45 : PairRow s6 (D.coord 45)
pair6r45 = refl

pair6r46 : PairRow s6 (D.coord 46)
pair6r46 = refl

pair6r47 : PairRow s6 (D.coord 47)
pair6r47 = refl

pair6r48 : PairRow s6 (D.coord 48)
pair6r48 = refl

pair6r49 : PairRow s6 (D.coord 49)
pair6r49 = refl

pair6r50 : PairRow s6 (D.coord 50)
pair6r50 = refl

pair6r51 : PairRow s6 (D.coord 51)
pair6r51 = refl

pair6r52 : PairRow s6 (D.coord 52)
pair6r52 = refl

pair6r53 : PairRow s6 (D.coord 53)
pair6r53 = refl

pair6r54 : PairRow s6 (D.coord 54)
pair6r54 = refl

pair6r55 : PairRow s6 (D.coord 55)
pair6r55 = refl

pair6r56 : PairRow s6 (D.coord 56)
pair6r56 = refl

pair6r57 : PairRow s6 (D.coord 57)
pair6r57 = refl

pair6r58 : PairRow s6 (D.coord 58)
pair6r58 = refl

pair6r59 : PairRow s6 (D.coord 59)
pair6r59 = refl

pair6r60 : PairRow s6 (D.coord 60)
pair6r60 = refl

pair6r61 : PairRow s6 (D.coord 61)
pair6r61 = refl

pair6r62 : PairRow s6 (D.coord 62)
pair6r62 = refl

pair6r63 : PairRow s6 (D.coord 63)
pair6r63 = refl

pair6r64 : PairRow s6 (D.coord 64)
pair6r64 = refl

pair6r65 : PairRow s6 (D.coord 65)
pair6r65 = refl

pair6r66 : PairRow s6 (D.coord 66)
pair6r66 = refl

pair6r67 : PairRow s6 (D.coord 67)
pair6r67 = refl

pair6r68 : PairRow s6 (D.coord 68)
pair6r68 = refl

pair6r69 : PairRow s6 (D.coord 69)
pair6r69 = refl

pair6r70 : PairRow s6 (D.coord 70)
pair6r70 = refl

pair6r71 : PairRow s6 (D.coord 71)
pair6r71 = refl

pair6r72 : PairRow s6 (D.coord 72)
pair6r72 = refl

pair6r73 : PairRow s6 (D.coord 73)
pair6r73 = refl

pair6r74 : PairRow s6 (D.coord 74)
pair6r74 = refl

pair6r75 : PairRow s6 (D.coord 75)
pair6r75 = refl

pair6r76 : PairRow s6 (D.coord 76)
pair6r76 = refl

pair6r77 : PairRow s6 (D.coord 77)
pair6r77 = refl

pair6r78 : PairRow s6 (D.coord 78)
pair6r78 = refl

pair6r79 : PairRow s6 (D.coord 79)
pair6r79 = refl

pair6r80 : PairRow s6 (D.coord 80)
pair6r80 = refl

pair6r81 : PairRow s6 (D.coord 81)
pair6r81 = refl

pair6r82 : PairRow s6 (D.coord 82)
pair6r82 = refl

pair6r83 : PairRow s6 (D.coord 83)
pair6r83 = refl

pair6r84 : PairRow s6 (D.coord 84)
pair6r84 = refl

pair6r85 : PairRow s6 (D.coord 85)
pair6r85 = refl

pair6r86 : PairRow s6 (D.coord 86)
pair6r86 = refl

pair6r87 : PairRow s6 (D.coord 87)
pair6r87 = refl

pair6r88 : PairRow s6 (D.coord 88)
pair6r88 = refl

pair6r89 : PairRow s6 (D.coord 89)
pair6r89 = refl

pair6r90 : PairRow s6 (D.coord 90)
pair6r90 = refl

pair6r91 : PairRow s6 (D.coord 91)
pair6r91 = refl

pair6r92 : PairRow s6 (D.coord 92)
pair6r92 = refl

pair6r93 : PairRow s6 (D.coord 93)
pair6r93 = refl

pair6r94 : PairRow s6 (D.coord 94)
pair6r94 = refl

pair6r95 : PairRow s6 (D.coord 95)
pair6r95 = refl

pair6r96 : PairRow s6 (D.coord 96)
pair6r96 = refl

pair6r97 : PairRow s6 (D.coord 97)
pair6r97 = refl

pair6r98 : PairRow s6 (D.coord 98)
pair6r98 = refl

pair6r99 : PairRow s6 (D.coord 99)
pair6r99 = refl

pair6r100 : PairRow s6 (D.coord 100)
pair6r100 = refl

pair6r101 : PairRow s6 (D.coord 101)
pair6r101 = refl

pair6r102 : PairRow s6 (D.coord 102)
pair6r102 = refl

pair6r103 : PairRow s6 (D.coord 103)
pair6r103 = refl

pair6r104 : PairRow s6 (D.coord 104)
pair6r104 = refl

pair6r105 : PairRow s6 (D.coord 105)
pair6r105 = refl

pair6r106 : PairRow s6 (D.coord 106)
pair6r106 = refl

pair6r107 : PairRow s6 (D.coord 107)
pair6r107 = refl

pair6r108 : PairRow s6 (D.coord 108)
pair6r108 = refl

pair6r109 : PairRow s6 (D.coord 109)
pair6r109 = refl

pair6r110 : PairRow s6 (D.coord 110)
pair6r110 = refl

pair6r111 : PairRow s6 (D.coord 111)
pair6r111 = refl

pair6r112 : PairRow s6 (D.coord 112)
pair6r112 = refl

pair6r113 : PairRow s6 (D.coord 113)
pair6r113 = refl

pair6r114 : PairRow s6 (D.coord 114)
pair6r114 = refl

pair6r115 : PairRow s6 (D.coord 115)
pair6r115 = refl

pair6r116 : PairRow s6 (D.coord 116)
pair6r116 = refl

pair6r117 : PairRow s6 (D.coord 117)
pair6r117 = refl

pair6r118 : PairRow s6 (D.coord 118)
pair6r118 = refl

pair6r119 : PairRow s6 (D.coord 119)
pair6r119 = refl

pair6r120 : PairRow s6 (D.coord 120)
pair6r120 = refl

pair6r121 : PairRow s6 (D.coord 121)
pair6r121 = refl

pair6r122 : PairRow s6 (D.coord 122)
pair6r122 = refl

pair6r123 : PairRow s6 (D.coord 123)
pair6r123 = refl

pair6r124 : PairRow s6 (D.coord 124)
pair6r124 = refl

pair6r125 : PairRow s6 (D.coord 125)
pair6r125 = refl

pair6r126 : PairRow s6 (D.coord 126)
pair6r126 = refl

pair6r127 : PairRow s6 (D.coord 127)
pair6r127 = refl

pair6r128 : PairRow s6 (D.coord 128)
pair6r128 = refl

pair6r129 : PairRow s6 (D.coord 129)
pair6r129 = refl

pair6r130 : PairRow s6 (D.coord 130)
pair6r130 = refl

pair6r131 : PairRow s6 (D.coord 131)
pair6r131 = refl

pair6r132 : PairRow s6 (D.coord 132)
pair6r132 = refl

pair6r133 : PairRow s6 (D.coord 133)
pair6r133 = refl

pair6r134 : PairRow s6 (D.coord 134)
pair6r134 = refl

pair6r135 : PairRow s6 (D.coord 135)
pair6r135 = refl

pair6r136 : PairRow s6 (D.coord 136)
pair6r136 = refl

pair6r137 : PairRow s6 (D.coord 137)
pair6r137 = refl

pair6r138 : PairRow s6 (D.coord 138)
pair6r138 = refl

pair6r139 : PairRow s6 (D.coord 139)
pair6r139 = refl

pair6r140 : PairRow s6 (D.coord 140)
pair6r140 = refl

pair6r141 : PairRow s6 (D.coord 141)
pair6r141 = refl

pair6r142 : PairRow s6 (D.coord 142)
pair6r142 = refl

pair6r143 : PairRow s6 (D.coord 143)
pair6r143 = refl

pair6r144 : PairRow s6 (D.coord 144)
pair6r144 = refl

pair6r145 : PairRow s6 (D.coord 145)
pair6r145 = refl

pair6r146 : PairRow s6 (D.coord 146)
pair6r146 = refl

pair6r147 : PairRow s6 (D.coord 147)
pair6r147 = refl

pair6r148 : PairRow s6 (D.coord 148)
pair6r148 = refl

pair6r149 : PairRow s6 (D.coord 149)
pair6r149 = refl

pair6r150 : PairRow s6 (D.coord 150)
pair6r150 = refl

pair6r151 : PairRow s6 (D.coord 151)
pair6r151 = refl

pair6r152 : PairRow s6 (D.coord 152)
pair6r152 = refl

pair6r153 : PairRow s6 (D.coord 153)
pair6r153 = refl

pair6r154 : PairRow s6 (D.coord 154)
pair6r154 = refl

pair6r155 : PairRow s6 (D.coord 155)
pair6r155 = refl

pair6r156 : PairRow s6 (D.coord 156)
pair6r156 = refl

pair6r157 : PairRow s6 (D.coord 157)
pair6r157 = refl

pair6r158 : PairRow s6 (D.coord 158)
pair6r158 = refl

pair6r159 : PairRow s6 (D.coord 159)
pair6r159 = refl

pair6r160 : PairRow s6 (D.coord 160)
pair6r160 = refl

pair6r161 : PairRow s6 (D.coord 161)
pair6r161 = refl

pair6r162 : PairRow s6 (D.coord 162)
pair6r162 = refl

pair6r163 : PairRow s6 (D.coord 163)
pair6r163 = refl

pair6r164 : PairRow s6 (D.coord 164)
pair6r164 = refl

pair6r165 : PairRow s6 (D.coord 165)
pair6r165 = refl

pair6r166 : PairRow s6 (D.coord 166)
pair6r166 = refl

pair6r167 : PairRow s6 (D.coord 167)
pair6r167 = refl

pair6r168 : PairRow s6 (D.coord 168)
pair6r168 = refl

pair6r169 : PairRow s6 (D.coord 169)
pair6r169 = refl

pair6r170 : PairRow s6 (D.coord 170)
pair6r170 = refl

pair6r171 : PairRow s6 (D.coord 171)
pair6r171 = refl

pair6r172 : PairRow s6 (D.coord 172)
pair6r172 = refl

pair6r173 : PairRow s6 (D.coord 173)
pair6r173 = refl

pair6r174 : PairRow s6 (D.coord 174)
pair6r174 = refl

pair6r175 : PairRow s6 (D.coord 175)
pair6r175 = refl

pair6r176 : PairRow s6 (D.coord 176)
pair6r176 = refl

pair6r177 : PairRow s6 (D.coord 177)
pair6r177 = refl

pair6r178 : PairRow s6 (D.coord 178)
pair6r178 = refl

pair6r179 : PairRow s6 (D.coord 179)
pair6r179 = refl

pair6r180 : PairRow s6 (D.coord 180)
pair6r180 = refl

pair6r181 : PairRow s6 (D.coord 181)
pair6r181 = refl

pair6r182 : PairRow s6 (D.coord 182)
pair6r182 = refl

pair6r183 : PairRow s6 (D.coord 183)
pair6r183 = refl

pair6r184 : PairRow s6 (D.coord 184)
pair6r184 = refl

pair6r185 : PairRow s6 (D.coord 185)
pair6r185 = refl

pair6r186 : PairRow s6 (D.coord 186)
pair6r186 = refl

pair6r187 : PairRow s6 (D.coord 187)
pair6r187 = refl

pair6r188 : PairRow s6 (D.coord 188)
pair6r188 = refl

pair6r189 : PairRow s6 (D.coord 189)
pair6r189 = refl

pair6r190 : PairRow s6 (D.coord 190)
pair6r190 = refl

pair6r191 : PairRow s6 (D.coord 191)
pair6r191 = refl

pair6r192 : PairRow s6 (D.coord 192)
pair6r192 = refl

pair6r193 : PairRow s6 (D.coord 193)
pair6r193 = refl

pair6r194 : PairRow s6 (D.coord 194)
pair6r194 = refl

pair6r195 : PairRow s6 (D.coord 195)
pair6r195 = refl

pair6r196 : PairRow s6 (D.coord 196)
pair6r196 = refl

pair6r197 : PairRow s6 (D.coord 197)
pair6r197 = refl

pair6r198 : PairRow s6 (D.coord 198)
pair6r198 = refl

pair6r199 : PairRow s6 (D.coord 199)
pair6r199 = refl

pair6r200 : PairRow s6 (D.coord 200)
pair6r200 = refl

pair6r201 : PairRow s6 (D.coord 201)
pair6r201 = refl

pair6r202 : PairRow s6 (D.coord 202)
pair6r202 = refl

pair6r203 : PairRow s6 (D.coord 203)
pair6r203 = refl

pair6r204 : PairRow s6 (D.coord 204)
pair6r204 = refl

pair6r205 : PairRow s6 (D.coord 205)
pair6r205 = refl

pair6r206 : PairRow s6 (D.coord 206)
pair6r206 = refl

pair6r207 : PairRow s6 (D.coord 207)
pair6r207 = refl

pair6r208 : PairRow s6 (D.coord 208)
pair6r208 = refl

pair6r209 : PairRow s6 (D.coord 209)
pair6r209 = refl

pair6r210 : PairRow s6 (D.coord 210)
pair6r210 = refl

pair6r211 : PairRow s6 (D.coord 211)
pair6r211 = refl

pair6r212 : PairRow s6 (D.coord 212)
pair6r212 = refl

pair6r213 : PairRow s6 (D.coord 213)
pair6r213 = refl

pair6r214 : PairRow s6 (D.coord 214)
pair6r214 = refl

pair6r215 : PairRow s6 (D.coord 215)
pair6r215 = refl

pair6r216 : PairRow s6 (D.coord 216)
pair6r216 = refl

pair6r217 : PairRow s6 (D.coord 217)
pair6r217 = refl

pair6r218 : PairRow s6 (D.coord 218)
pair6r218 = refl

pair6r219 : PairRow s6 (D.coord 219)
pair6r219 = refl

pair6r220 : PairRow s6 (D.coord 220)
pair6r220 = refl

pair6r221 : PairRow s6 (D.coord 221)
pair6r221 = refl

pair6r222 : PairRow s6 (D.coord 222)
pair6r222 = refl

pair6r223 : PairRow s6 (D.coord 223)
pair6r223 = refl

pair6r224 : PairRow s6 (D.coord 224)
pair6r224 = refl

pair6r225 : PairRow s6 (D.coord 225)
pair6r225 = refl

pair6r226 : PairRow s6 (D.coord 226)
pair6r226 = refl

pair6r227 : PairRow s6 (D.coord 227)
pair6r227 = refl

pair6r228 : PairRow s6 (D.coord 228)
pair6r228 = refl

pair6r229 : PairRow s6 (D.coord 229)
pair6r229 = refl

pair6r230 : PairRow s6 (D.coord 230)
pair6r230 = refl

pair6r231 : PairRow s6 (D.coord 231)
pair6r231 = refl

pair6r232 : PairRow s6 (D.coord 232)
pair6r232 = refl

pair6r233 : PairRow s6 (D.coord 233)
pair6r233 = refl

pair6r234 : PairRow s6 (D.coord 234)
pair6r234 = refl

pair6r235 : PairRow s6 (D.coord 235)
pair6r235 = refl

pair6r236 : PairRow s6 (D.coord 236)
pair6r236 = refl

pair6r237 : PairRow s6 (D.coord 237)
pair6r237 = refl

pair6r238 : PairRow s6 (D.coord 238)
pair6r238 = refl

pair6r239 : PairRow s6 (D.coord 239)
pair6r239 = refl

pair6r240 : PairRow s6 (D.coord 240)
pair6r240 = refl

pair6r241 : PairRow s6 (D.coord 241)
pair6r241 = refl

pair6r242 : PairRow s6 (D.coord 242)
pair6r242 = refl

pair6r243 : PairRow s6 (D.coord 243)
pair6r243 = refl

pair6r244 : PairRow s6 (D.coord 244)
pair6r244 = refl

pair6r245 : PairRow s6 (D.coord 245)
pair6r245 = refl

pair6r246 : PairRow s6 (D.coord 246)
pair6r246 = refl

pair6r247 : PairRow s6 (D.coord 247)
pair6r247 = refl

rows6 : AllP (PairRow s6) coordinates
rows6 =
  pair6r0 ∷ᵃ
  pair6r1 ∷ᵃ
  pair6r2 ∷ᵃ
  pair6r3 ∷ᵃ
  pair6r4 ∷ᵃ
  pair6r5 ∷ᵃ
  pair6r6 ∷ᵃ
  pair6r7 ∷ᵃ
  pair6r8 ∷ᵃ
  pair6r9 ∷ᵃ
  pair6r10 ∷ᵃ
  pair6r11 ∷ᵃ
  pair6r12 ∷ᵃ
  pair6r13 ∷ᵃ
  pair6r14 ∷ᵃ
  pair6r15 ∷ᵃ
  pair6r16 ∷ᵃ
  pair6r17 ∷ᵃ
  pair6r18 ∷ᵃ
  pair6r19 ∷ᵃ
  pair6r20 ∷ᵃ
  pair6r21 ∷ᵃ
  pair6r22 ∷ᵃ
  pair6r23 ∷ᵃ
  pair6r24 ∷ᵃ
  pair6r25 ∷ᵃ
  pair6r26 ∷ᵃ
  pair6r27 ∷ᵃ
  pair6r28 ∷ᵃ
  pair6r29 ∷ᵃ
  pair6r30 ∷ᵃ
  pair6r31 ∷ᵃ
  pair6r32 ∷ᵃ
  pair6r33 ∷ᵃ
  pair6r34 ∷ᵃ
  pair6r35 ∷ᵃ
  pair6r36 ∷ᵃ
  pair6r37 ∷ᵃ
  pair6r38 ∷ᵃ
  pair6r39 ∷ᵃ
  pair6r40 ∷ᵃ
  pair6r41 ∷ᵃ
  pair6r42 ∷ᵃ
  pair6r43 ∷ᵃ
  pair6r44 ∷ᵃ
  pair6r45 ∷ᵃ
  pair6r46 ∷ᵃ
  pair6r47 ∷ᵃ
  pair6r48 ∷ᵃ
  pair6r49 ∷ᵃ
  pair6r50 ∷ᵃ
  pair6r51 ∷ᵃ
  pair6r52 ∷ᵃ
  pair6r53 ∷ᵃ
  pair6r54 ∷ᵃ
  pair6r55 ∷ᵃ
  pair6r56 ∷ᵃ
  pair6r57 ∷ᵃ
  pair6r58 ∷ᵃ
  pair6r59 ∷ᵃ
  pair6r60 ∷ᵃ
  pair6r61 ∷ᵃ
  pair6r62 ∷ᵃ
  pair6r63 ∷ᵃ
  pair6r64 ∷ᵃ
  pair6r65 ∷ᵃ
  pair6r66 ∷ᵃ
  pair6r67 ∷ᵃ
  pair6r68 ∷ᵃ
  pair6r69 ∷ᵃ
  pair6r70 ∷ᵃ
  pair6r71 ∷ᵃ
  pair6r72 ∷ᵃ
  pair6r73 ∷ᵃ
  pair6r74 ∷ᵃ
  pair6r75 ∷ᵃ
  pair6r76 ∷ᵃ
  pair6r77 ∷ᵃ
  pair6r78 ∷ᵃ
  pair6r79 ∷ᵃ
  pair6r80 ∷ᵃ
  pair6r81 ∷ᵃ
  pair6r82 ∷ᵃ
  pair6r83 ∷ᵃ
  pair6r84 ∷ᵃ
  pair6r85 ∷ᵃ
  pair6r86 ∷ᵃ
  pair6r87 ∷ᵃ
  pair6r88 ∷ᵃ
  pair6r89 ∷ᵃ
  pair6r90 ∷ᵃ
  pair6r91 ∷ᵃ
  pair6r92 ∷ᵃ
  pair6r93 ∷ᵃ
  pair6r94 ∷ᵃ
  pair6r95 ∷ᵃ
  pair6r96 ∷ᵃ
  pair6r97 ∷ᵃ
  pair6r98 ∷ᵃ
  pair6r99 ∷ᵃ
  pair6r100 ∷ᵃ
  pair6r101 ∷ᵃ
  pair6r102 ∷ᵃ
  pair6r103 ∷ᵃ
  pair6r104 ∷ᵃ
  pair6r105 ∷ᵃ
  pair6r106 ∷ᵃ
  pair6r107 ∷ᵃ
  pair6r108 ∷ᵃ
  pair6r109 ∷ᵃ
  pair6r110 ∷ᵃ
  pair6r111 ∷ᵃ
  pair6r112 ∷ᵃ
  pair6r113 ∷ᵃ
  pair6r114 ∷ᵃ
  pair6r115 ∷ᵃ
  pair6r116 ∷ᵃ
  pair6r117 ∷ᵃ
  pair6r118 ∷ᵃ
  pair6r119 ∷ᵃ
  pair6r120 ∷ᵃ
  pair6r121 ∷ᵃ
  pair6r122 ∷ᵃ
  pair6r123 ∷ᵃ
  pair6r124 ∷ᵃ
  pair6r125 ∷ᵃ
  pair6r126 ∷ᵃ
  pair6r127 ∷ᵃ
  pair6r128 ∷ᵃ
  pair6r129 ∷ᵃ
  pair6r130 ∷ᵃ
  pair6r131 ∷ᵃ
  pair6r132 ∷ᵃ
  pair6r133 ∷ᵃ
  pair6r134 ∷ᵃ
  pair6r135 ∷ᵃ
  pair6r136 ∷ᵃ
  pair6r137 ∷ᵃ
  pair6r138 ∷ᵃ
  pair6r139 ∷ᵃ
  pair6r140 ∷ᵃ
  pair6r141 ∷ᵃ
  pair6r142 ∷ᵃ
  pair6r143 ∷ᵃ
  pair6r144 ∷ᵃ
  pair6r145 ∷ᵃ
  pair6r146 ∷ᵃ
  pair6r147 ∷ᵃ
  pair6r148 ∷ᵃ
  pair6r149 ∷ᵃ
  pair6r150 ∷ᵃ
  pair6r151 ∷ᵃ
  pair6r152 ∷ᵃ
  pair6r153 ∷ᵃ
  pair6r154 ∷ᵃ
  pair6r155 ∷ᵃ
  pair6r156 ∷ᵃ
  pair6r157 ∷ᵃ
  pair6r158 ∷ᵃ
  pair6r159 ∷ᵃ
  pair6r160 ∷ᵃ
  pair6r161 ∷ᵃ
  pair6r162 ∷ᵃ
  pair6r163 ∷ᵃ
  pair6r164 ∷ᵃ
  pair6r165 ∷ᵃ
  pair6r166 ∷ᵃ
  pair6r167 ∷ᵃ
  pair6r168 ∷ᵃ
  pair6r169 ∷ᵃ
  pair6r170 ∷ᵃ
  pair6r171 ∷ᵃ
  pair6r172 ∷ᵃ
  pair6r173 ∷ᵃ
  pair6r174 ∷ᵃ
  pair6r175 ∷ᵃ
  pair6r176 ∷ᵃ
  pair6r177 ∷ᵃ
  pair6r178 ∷ᵃ
  pair6r179 ∷ᵃ
  pair6r180 ∷ᵃ
  pair6r181 ∷ᵃ
  pair6r182 ∷ᵃ
  pair6r183 ∷ᵃ
  pair6r184 ∷ᵃ
  pair6r185 ∷ᵃ
  pair6r186 ∷ᵃ
  pair6r187 ∷ᵃ
  pair6r188 ∷ᵃ
  pair6r189 ∷ᵃ
  pair6r190 ∷ᵃ
  pair6r191 ∷ᵃ
  pair6r192 ∷ᵃ
  pair6r193 ∷ᵃ
  pair6r194 ∷ᵃ
  pair6r195 ∷ᵃ
  pair6r196 ∷ᵃ
  pair6r197 ∷ᵃ
  pair6r198 ∷ᵃ
  pair6r199 ∷ᵃ
  pair6r200 ∷ᵃ
  pair6r201 ∷ᵃ
  pair6r202 ∷ᵃ
  pair6r203 ∷ᵃ
  pair6r204 ∷ᵃ
  pair6r205 ∷ᵃ
  pair6r206 ∷ᵃ
  pair6r207 ∷ᵃ
  pair6r208 ∷ᵃ
  pair6r209 ∷ᵃ
  pair6r210 ∷ᵃ
  pair6r211 ∷ᵃ
  pair6r212 ∷ᵃ
  pair6r213 ∷ᵃ
  pair6r214 ∷ᵃ
  pair6r215 ∷ᵃ
  pair6r216 ∷ᵃ
  pair6r217 ∷ᵃ
  pair6r218 ∷ᵃ
  pair6r219 ∷ᵃ
  pair6r220 ∷ᵃ
  pair6r221 ∷ᵃ
  pair6r222 ∷ᵃ
  pair6r223 ∷ᵃ
  pair6r224 ∷ᵃ
  pair6r225 ∷ᵃ
  pair6r226 ∷ᵃ
  pair6r227 ∷ᵃ
  pair6r228 ∷ᵃ
  pair6r229 ∷ᵃ
  pair6r230 ∷ᵃ
  pair6r231 ∷ᵃ
  pair6r232 ∷ᵃ
  pair6r233 ∷ᵃ
  pair6r234 ∷ᵃ
  pair6r235 ∷ᵃ
  pair6r236 ∷ᵃ
  pair6r237 ∷ᵃ
  pair6r238 ∷ᵃ
  pair6r239 ∷ᵃ
  pair6r240 ∷ᵃ
  pair6r241 ∷ᵃ
  pair6r242 ∷ᵃ
  pair6r243 ∷ᵃ
  pair6r244 ∷ᵃ
  pair6r245 ∷ᵃ
  pair6r246 ∷ᵃ
  pair6r247 ∷ᵃ []ᵃ

pair7r0 : PairRow s7 (D.coord 0)
pair7r0 = refl

pair7r1 : PairRow s7 (D.coord 1)
pair7r1 = refl

pair7r2 : PairRow s7 (D.coord 2)
pair7r2 = refl

pair7r3 : PairRow s7 (D.coord 3)
pair7r3 = refl

pair7r4 : PairRow s7 (D.coord 4)
pair7r4 = refl

pair7r5 : PairRow s7 (D.coord 5)
pair7r5 = refl

pair7r6 : PairRow s7 (D.coord 6)
pair7r6 = refl

pair7r7 : PairRow s7 (D.coord 7)
pair7r7 = refl

pair7r8 : PairRow s7 (D.coord 8)
pair7r8 = refl

pair7r9 : PairRow s7 (D.coord 9)
pair7r9 = refl

pair7r10 : PairRow s7 (D.coord 10)
pair7r10 = refl

pair7r11 : PairRow s7 (D.coord 11)
pair7r11 = refl

pair7r12 : PairRow s7 (D.coord 12)
pair7r12 = refl

pair7r13 : PairRow s7 (D.coord 13)
pair7r13 = refl

pair7r14 : PairRow s7 (D.coord 14)
pair7r14 = refl

pair7r15 : PairRow s7 (D.coord 15)
pair7r15 = refl

pair7r16 : PairRow s7 (D.coord 16)
pair7r16 = refl

pair7r17 : PairRow s7 (D.coord 17)
pair7r17 = refl

pair7r18 : PairRow s7 (D.coord 18)
pair7r18 = refl

pair7r19 : PairRow s7 (D.coord 19)
pair7r19 = refl

pair7r20 : PairRow s7 (D.coord 20)
pair7r20 = refl

pair7r21 : PairRow s7 (D.coord 21)
pair7r21 = refl

pair7r22 : PairRow s7 (D.coord 22)
pair7r22 = refl

pair7r23 : PairRow s7 (D.coord 23)
pair7r23 = refl

pair7r24 : PairRow s7 (D.coord 24)
pair7r24 = refl

pair7r25 : PairRow s7 (D.coord 25)
pair7r25 = refl

pair7r26 : PairRow s7 (D.coord 26)
pair7r26 = refl

pair7r27 : PairRow s7 (D.coord 27)
pair7r27 = refl

pair7r28 : PairRow s7 (D.coord 28)
pair7r28 = refl

pair7r29 : PairRow s7 (D.coord 29)
pair7r29 = refl

pair7r30 : PairRow s7 (D.coord 30)
pair7r30 = refl

pair7r31 : PairRow s7 (D.coord 31)
pair7r31 = refl

pair7r32 : PairRow s7 (D.coord 32)
pair7r32 = refl

pair7r33 : PairRow s7 (D.coord 33)
pair7r33 = refl

pair7r34 : PairRow s7 (D.coord 34)
pair7r34 = refl

pair7r35 : PairRow s7 (D.coord 35)
pair7r35 = refl

pair7r36 : PairRow s7 (D.coord 36)
pair7r36 = refl

pair7r37 : PairRow s7 (D.coord 37)
pair7r37 = refl

pair7r38 : PairRow s7 (D.coord 38)
pair7r38 = refl

pair7r39 : PairRow s7 (D.coord 39)
pair7r39 = refl

pair7r40 : PairRow s7 (D.coord 40)
pair7r40 = refl

pair7r41 : PairRow s7 (D.coord 41)
pair7r41 = refl

pair7r42 : PairRow s7 (D.coord 42)
pair7r42 = refl

pair7r43 : PairRow s7 (D.coord 43)
pair7r43 = refl

pair7r44 : PairRow s7 (D.coord 44)
pair7r44 = refl

pair7r45 : PairRow s7 (D.coord 45)
pair7r45 = refl

pair7r46 : PairRow s7 (D.coord 46)
pair7r46 = refl

pair7r47 : PairRow s7 (D.coord 47)
pair7r47 = refl

pair7r48 : PairRow s7 (D.coord 48)
pair7r48 = refl

pair7r49 : PairRow s7 (D.coord 49)
pair7r49 = refl

pair7r50 : PairRow s7 (D.coord 50)
pair7r50 = refl

pair7r51 : PairRow s7 (D.coord 51)
pair7r51 = refl

pair7r52 : PairRow s7 (D.coord 52)
pair7r52 = refl

pair7r53 : PairRow s7 (D.coord 53)
pair7r53 = refl

pair7r54 : PairRow s7 (D.coord 54)
pair7r54 = refl

pair7r55 : PairRow s7 (D.coord 55)
pair7r55 = refl

pair7r56 : PairRow s7 (D.coord 56)
pair7r56 = refl

pair7r57 : PairRow s7 (D.coord 57)
pair7r57 = refl

pair7r58 : PairRow s7 (D.coord 58)
pair7r58 = refl

pair7r59 : PairRow s7 (D.coord 59)
pair7r59 = refl

pair7r60 : PairRow s7 (D.coord 60)
pair7r60 = refl

pair7r61 : PairRow s7 (D.coord 61)
pair7r61 = refl

pair7r62 : PairRow s7 (D.coord 62)
pair7r62 = refl

pair7r63 : PairRow s7 (D.coord 63)
pair7r63 = refl

pair7r64 : PairRow s7 (D.coord 64)
pair7r64 = refl

pair7r65 : PairRow s7 (D.coord 65)
pair7r65 = refl

pair7r66 : PairRow s7 (D.coord 66)
pair7r66 = refl

pair7r67 : PairRow s7 (D.coord 67)
pair7r67 = refl

pair7r68 : PairRow s7 (D.coord 68)
pair7r68 = refl

pair7r69 : PairRow s7 (D.coord 69)
pair7r69 = refl

pair7r70 : PairRow s7 (D.coord 70)
pair7r70 = refl

pair7r71 : PairRow s7 (D.coord 71)
pair7r71 = refl

pair7r72 : PairRow s7 (D.coord 72)
pair7r72 = refl

pair7r73 : PairRow s7 (D.coord 73)
pair7r73 = refl

pair7r74 : PairRow s7 (D.coord 74)
pair7r74 = refl

pair7r75 : PairRow s7 (D.coord 75)
pair7r75 = refl

pair7r76 : PairRow s7 (D.coord 76)
pair7r76 = refl

pair7r77 : PairRow s7 (D.coord 77)
pair7r77 = refl

pair7r78 : PairRow s7 (D.coord 78)
pair7r78 = refl

pair7r79 : PairRow s7 (D.coord 79)
pair7r79 = refl

pair7r80 : PairRow s7 (D.coord 80)
pair7r80 = refl

pair7r81 : PairRow s7 (D.coord 81)
pair7r81 = refl

pair7r82 : PairRow s7 (D.coord 82)
pair7r82 = refl

pair7r83 : PairRow s7 (D.coord 83)
pair7r83 = refl

pair7r84 : PairRow s7 (D.coord 84)
pair7r84 = refl

pair7r85 : PairRow s7 (D.coord 85)
pair7r85 = refl

pair7r86 : PairRow s7 (D.coord 86)
pair7r86 = refl

pair7r87 : PairRow s7 (D.coord 87)
pair7r87 = refl

pair7r88 : PairRow s7 (D.coord 88)
pair7r88 = refl

pair7r89 : PairRow s7 (D.coord 89)
pair7r89 = refl

pair7r90 : PairRow s7 (D.coord 90)
pair7r90 = refl

pair7r91 : PairRow s7 (D.coord 91)
pair7r91 = refl

pair7r92 : PairRow s7 (D.coord 92)
pair7r92 = refl

pair7r93 : PairRow s7 (D.coord 93)
pair7r93 = refl

pair7r94 : PairRow s7 (D.coord 94)
pair7r94 = refl

pair7r95 : PairRow s7 (D.coord 95)
pair7r95 = refl

pair7r96 : PairRow s7 (D.coord 96)
pair7r96 = refl

pair7r97 : PairRow s7 (D.coord 97)
pair7r97 = refl

pair7r98 : PairRow s7 (D.coord 98)
pair7r98 = refl

pair7r99 : PairRow s7 (D.coord 99)
pair7r99 = refl

pair7r100 : PairRow s7 (D.coord 100)
pair7r100 = refl

pair7r101 : PairRow s7 (D.coord 101)
pair7r101 = refl

pair7r102 : PairRow s7 (D.coord 102)
pair7r102 = refl

pair7r103 : PairRow s7 (D.coord 103)
pair7r103 = refl

pair7r104 : PairRow s7 (D.coord 104)
pair7r104 = refl

pair7r105 : PairRow s7 (D.coord 105)
pair7r105 = refl

pair7r106 : PairRow s7 (D.coord 106)
pair7r106 = refl

pair7r107 : PairRow s7 (D.coord 107)
pair7r107 = refl

pair7r108 : PairRow s7 (D.coord 108)
pair7r108 = refl

pair7r109 : PairRow s7 (D.coord 109)
pair7r109 = refl

pair7r110 : PairRow s7 (D.coord 110)
pair7r110 = refl

pair7r111 : PairRow s7 (D.coord 111)
pair7r111 = refl

pair7r112 : PairRow s7 (D.coord 112)
pair7r112 = refl

pair7r113 : PairRow s7 (D.coord 113)
pair7r113 = refl

pair7r114 : PairRow s7 (D.coord 114)
pair7r114 = refl

pair7r115 : PairRow s7 (D.coord 115)
pair7r115 = refl

pair7r116 : PairRow s7 (D.coord 116)
pair7r116 = refl

pair7r117 : PairRow s7 (D.coord 117)
pair7r117 = refl

pair7r118 : PairRow s7 (D.coord 118)
pair7r118 = refl

pair7r119 : PairRow s7 (D.coord 119)
pair7r119 = refl

pair7r120 : PairRow s7 (D.coord 120)
pair7r120 = refl

pair7r121 : PairRow s7 (D.coord 121)
pair7r121 = refl

pair7r122 : PairRow s7 (D.coord 122)
pair7r122 = refl

pair7r123 : PairRow s7 (D.coord 123)
pair7r123 = refl

pair7r124 : PairRow s7 (D.coord 124)
pair7r124 = refl

pair7r125 : PairRow s7 (D.coord 125)
pair7r125 = refl

pair7r126 : PairRow s7 (D.coord 126)
pair7r126 = refl

pair7r127 : PairRow s7 (D.coord 127)
pair7r127 = refl

pair7r128 : PairRow s7 (D.coord 128)
pair7r128 = refl

pair7r129 : PairRow s7 (D.coord 129)
pair7r129 = refl

pair7r130 : PairRow s7 (D.coord 130)
pair7r130 = refl

pair7r131 : PairRow s7 (D.coord 131)
pair7r131 = refl

pair7r132 : PairRow s7 (D.coord 132)
pair7r132 = refl

pair7r133 : PairRow s7 (D.coord 133)
pair7r133 = refl

pair7r134 : PairRow s7 (D.coord 134)
pair7r134 = refl

pair7r135 : PairRow s7 (D.coord 135)
pair7r135 = refl

pair7r136 : PairRow s7 (D.coord 136)
pair7r136 = refl

pair7r137 : PairRow s7 (D.coord 137)
pair7r137 = refl

pair7r138 : PairRow s7 (D.coord 138)
pair7r138 = refl

pair7r139 : PairRow s7 (D.coord 139)
pair7r139 = refl

pair7r140 : PairRow s7 (D.coord 140)
pair7r140 = refl

pair7r141 : PairRow s7 (D.coord 141)
pair7r141 = refl

pair7r142 : PairRow s7 (D.coord 142)
pair7r142 = refl

pair7r143 : PairRow s7 (D.coord 143)
pair7r143 = refl

pair7r144 : PairRow s7 (D.coord 144)
pair7r144 = refl

pair7r145 : PairRow s7 (D.coord 145)
pair7r145 = refl

pair7r146 : PairRow s7 (D.coord 146)
pair7r146 = refl

pair7r147 : PairRow s7 (D.coord 147)
pair7r147 = refl

pair7r148 : PairRow s7 (D.coord 148)
pair7r148 = refl

pair7r149 : PairRow s7 (D.coord 149)
pair7r149 = refl

pair7r150 : PairRow s7 (D.coord 150)
pair7r150 = refl

pair7r151 : PairRow s7 (D.coord 151)
pair7r151 = refl

pair7r152 : PairRow s7 (D.coord 152)
pair7r152 = refl

pair7r153 : PairRow s7 (D.coord 153)
pair7r153 = refl

pair7r154 : PairRow s7 (D.coord 154)
pair7r154 = refl

pair7r155 : PairRow s7 (D.coord 155)
pair7r155 = refl

pair7r156 : PairRow s7 (D.coord 156)
pair7r156 = refl

pair7r157 : PairRow s7 (D.coord 157)
pair7r157 = refl

pair7r158 : PairRow s7 (D.coord 158)
pair7r158 = refl

pair7r159 : PairRow s7 (D.coord 159)
pair7r159 = refl

pair7r160 : PairRow s7 (D.coord 160)
pair7r160 = refl

pair7r161 : PairRow s7 (D.coord 161)
pair7r161 = refl

pair7r162 : PairRow s7 (D.coord 162)
pair7r162 = refl

pair7r163 : PairRow s7 (D.coord 163)
pair7r163 = refl

pair7r164 : PairRow s7 (D.coord 164)
pair7r164 = refl

pair7r165 : PairRow s7 (D.coord 165)
pair7r165 = refl

pair7r166 : PairRow s7 (D.coord 166)
pair7r166 = refl

pair7r167 : PairRow s7 (D.coord 167)
pair7r167 = refl

pair7r168 : PairRow s7 (D.coord 168)
pair7r168 = refl

pair7r169 : PairRow s7 (D.coord 169)
pair7r169 = refl

pair7r170 : PairRow s7 (D.coord 170)
pair7r170 = refl

pair7r171 : PairRow s7 (D.coord 171)
pair7r171 = refl

pair7r172 : PairRow s7 (D.coord 172)
pair7r172 = refl

pair7r173 : PairRow s7 (D.coord 173)
pair7r173 = refl

pair7r174 : PairRow s7 (D.coord 174)
pair7r174 = refl

pair7r175 : PairRow s7 (D.coord 175)
pair7r175 = refl

pair7r176 : PairRow s7 (D.coord 176)
pair7r176 = refl

pair7r177 : PairRow s7 (D.coord 177)
pair7r177 = refl

pair7r178 : PairRow s7 (D.coord 178)
pair7r178 = refl

pair7r179 : PairRow s7 (D.coord 179)
pair7r179 = refl

pair7r180 : PairRow s7 (D.coord 180)
pair7r180 = refl

pair7r181 : PairRow s7 (D.coord 181)
pair7r181 = refl

pair7r182 : PairRow s7 (D.coord 182)
pair7r182 = refl

pair7r183 : PairRow s7 (D.coord 183)
pair7r183 = refl

pair7r184 : PairRow s7 (D.coord 184)
pair7r184 = refl

pair7r185 : PairRow s7 (D.coord 185)
pair7r185 = refl

pair7r186 : PairRow s7 (D.coord 186)
pair7r186 = refl

pair7r187 : PairRow s7 (D.coord 187)
pair7r187 = refl

pair7r188 : PairRow s7 (D.coord 188)
pair7r188 = refl

pair7r189 : PairRow s7 (D.coord 189)
pair7r189 = refl

pair7r190 : PairRow s7 (D.coord 190)
pair7r190 = refl

pair7r191 : PairRow s7 (D.coord 191)
pair7r191 = refl

pair7r192 : PairRow s7 (D.coord 192)
pair7r192 = refl

pair7r193 : PairRow s7 (D.coord 193)
pair7r193 = refl

pair7r194 : PairRow s7 (D.coord 194)
pair7r194 = refl

pair7r195 : PairRow s7 (D.coord 195)
pair7r195 = refl

pair7r196 : PairRow s7 (D.coord 196)
pair7r196 = refl

pair7r197 : PairRow s7 (D.coord 197)
pair7r197 = refl

pair7r198 : PairRow s7 (D.coord 198)
pair7r198 = refl

pair7r199 : PairRow s7 (D.coord 199)
pair7r199 = refl

pair7r200 : PairRow s7 (D.coord 200)
pair7r200 = refl

pair7r201 : PairRow s7 (D.coord 201)
pair7r201 = refl

pair7r202 : PairRow s7 (D.coord 202)
pair7r202 = refl

pair7r203 : PairRow s7 (D.coord 203)
pair7r203 = refl

pair7r204 : PairRow s7 (D.coord 204)
pair7r204 = refl

pair7r205 : PairRow s7 (D.coord 205)
pair7r205 = refl

pair7r206 : PairRow s7 (D.coord 206)
pair7r206 = refl

pair7r207 : PairRow s7 (D.coord 207)
pair7r207 = refl

pair7r208 : PairRow s7 (D.coord 208)
pair7r208 = refl

pair7r209 : PairRow s7 (D.coord 209)
pair7r209 = refl

pair7r210 : PairRow s7 (D.coord 210)
pair7r210 = refl

pair7r211 : PairRow s7 (D.coord 211)
pair7r211 = refl

pair7r212 : PairRow s7 (D.coord 212)
pair7r212 = refl

pair7r213 : PairRow s7 (D.coord 213)
pair7r213 = refl

pair7r214 : PairRow s7 (D.coord 214)
pair7r214 = refl

pair7r215 : PairRow s7 (D.coord 215)
pair7r215 = refl

pair7r216 : PairRow s7 (D.coord 216)
pair7r216 = refl

pair7r217 : PairRow s7 (D.coord 217)
pair7r217 = refl

pair7r218 : PairRow s7 (D.coord 218)
pair7r218 = refl

pair7r219 : PairRow s7 (D.coord 219)
pair7r219 = refl

pair7r220 : PairRow s7 (D.coord 220)
pair7r220 = refl

pair7r221 : PairRow s7 (D.coord 221)
pair7r221 = refl

pair7r222 : PairRow s7 (D.coord 222)
pair7r222 = refl

pair7r223 : PairRow s7 (D.coord 223)
pair7r223 = refl

pair7r224 : PairRow s7 (D.coord 224)
pair7r224 = refl

pair7r225 : PairRow s7 (D.coord 225)
pair7r225 = refl

pair7r226 : PairRow s7 (D.coord 226)
pair7r226 = refl

pair7r227 : PairRow s7 (D.coord 227)
pair7r227 = refl

pair7r228 : PairRow s7 (D.coord 228)
pair7r228 = refl

pair7r229 : PairRow s7 (D.coord 229)
pair7r229 = refl

pair7r230 : PairRow s7 (D.coord 230)
pair7r230 = refl

pair7r231 : PairRow s7 (D.coord 231)
pair7r231 = refl

pair7r232 : PairRow s7 (D.coord 232)
pair7r232 = refl

pair7r233 : PairRow s7 (D.coord 233)
pair7r233 = refl

pair7r234 : PairRow s7 (D.coord 234)
pair7r234 = refl

pair7r235 : PairRow s7 (D.coord 235)
pair7r235 = refl

pair7r236 : PairRow s7 (D.coord 236)
pair7r236 = refl

pair7r237 : PairRow s7 (D.coord 237)
pair7r237 = refl

pair7r238 : PairRow s7 (D.coord 238)
pair7r238 = refl

pair7r239 : PairRow s7 (D.coord 239)
pair7r239 = refl

pair7r240 : PairRow s7 (D.coord 240)
pair7r240 = refl

pair7r241 : PairRow s7 (D.coord 241)
pair7r241 = refl

pair7r242 : PairRow s7 (D.coord 242)
pair7r242 = refl

pair7r243 : PairRow s7 (D.coord 243)
pair7r243 = refl

pair7r244 : PairRow s7 (D.coord 244)
pair7r244 = refl

pair7r245 : PairRow s7 (D.coord 245)
pair7r245 = refl

pair7r246 : PairRow s7 (D.coord 246)
pair7r246 = refl

pair7r247 : PairRow s7 (D.coord 247)
pair7r247 = refl

rows7 : AllP (PairRow s7) coordinates
rows7 =
  pair7r0 ∷ᵃ
  pair7r1 ∷ᵃ
  pair7r2 ∷ᵃ
  pair7r3 ∷ᵃ
  pair7r4 ∷ᵃ
  pair7r5 ∷ᵃ
  pair7r6 ∷ᵃ
  pair7r7 ∷ᵃ
  pair7r8 ∷ᵃ
  pair7r9 ∷ᵃ
  pair7r10 ∷ᵃ
  pair7r11 ∷ᵃ
  pair7r12 ∷ᵃ
  pair7r13 ∷ᵃ
  pair7r14 ∷ᵃ
  pair7r15 ∷ᵃ
  pair7r16 ∷ᵃ
  pair7r17 ∷ᵃ
  pair7r18 ∷ᵃ
  pair7r19 ∷ᵃ
  pair7r20 ∷ᵃ
  pair7r21 ∷ᵃ
  pair7r22 ∷ᵃ
  pair7r23 ∷ᵃ
  pair7r24 ∷ᵃ
  pair7r25 ∷ᵃ
  pair7r26 ∷ᵃ
  pair7r27 ∷ᵃ
  pair7r28 ∷ᵃ
  pair7r29 ∷ᵃ
  pair7r30 ∷ᵃ
  pair7r31 ∷ᵃ
  pair7r32 ∷ᵃ
  pair7r33 ∷ᵃ
  pair7r34 ∷ᵃ
  pair7r35 ∷ᵃ
  pair7r36 ∷ᵃ
  pair7r37 ∷ᵃ
  pair7r38 ∷ᵃ
  pair7r39 ∷ᵃ
  pair7r40 ∷ᵃ
  pair7r41 ∷ᵃ
  pair7r42 ∷ᵃ
  pair7r43 ∷ᵃ
  pair7r44 ∷ᵃ
  pair7r45 ∷ᵃ
  pair7r46 ∷ᵃ
  pair7r47 ∷ᵃ
  pair7r48 ∷ᵃ
  pair7r49 ∷ᵃ
  pair7r50 ∷ᵃ
  pair7r51 ∷ᵃ
  pair7r52 ∷ᵃ
  pair7r53 ∷ᵃ
  pair7r54 ∷ᵃ
  pair7r55 ∷ᵃ
  pair7r56 ∷ᵃ
  pair7r57 ∷ᵃ
  pair7r58 ∷ᵃ
  pair7r59 ∷ᵃ
  pair7r60 ∷ᵃ
  pair7r61 ∷ᵃ
  pair7r62 ∷ᵃ
  pair7r63 ∷ᵃ
  pair7r64 ∷ᵃ
  pair7r65 ∷ᵃ
  pair7r66 ∷ᵃ
  pair7r67 ∷ᵃ
  pair7r68 ∷ᵃ
  pair7r69 ∷ᵃ
  pair7r70 ∷ᵃ
  pair7r71 ∷ᵃ
  pair7r72 ∷ᵃ
  pair7r73 ∷ᵃ
  pair7r74 ∷ᵃ
  pair7r75 ∷ᵃ
  pair7r76 ∷ᵃ
  pair7r77 ∷ᵃ
  pair7r78 ∷ᵃ
  pair7r79 ∷ᵃ
  pair7r80 ∷ᵃ
  pair7r81 ∷ᵃ
  pair7r82 ∷ᵃ
  pair7r83 ∷ᵃ
  pair7r84 ∷ᵃ
  pair7r85 ∷ᵃ
  pair7r86 ∷ᵃ
  pair7r87 ∷ᵃ
  pair7r88 ∷ᵃ
  pair7r89 ∷ᵃ
  pair7r90 ∷ᵃ
  pair7r91 ∷ᵃ
  pair7r92 ∷ᵃ
  pair7r93 ∷ᵃ
  pair7r94 ∷ᵃ
  pair7r95 ∷ᵃ
  pair7r96 ∷ᵃ
  pair7r97 ∷ᵃ
  pair7r98 ∷ᵃ
  pair7r99 ∷ᵃ
  pair7r100 ∷ᵃ
  pair7r101 ∷ᵃ
  pair7r102 ∷ᵃ
  pair7r103 ∷ᵃ
  pair7r104 ∷ᵃ
  pair7r105 ∷ᵃ
  pair7r106 ∷ᵃ
  pair7r107 ∷ᵃ
  pair7r108 ∷ᵃ
  pair7r109 ∷ᵃ
  pair7r110 ∷ᵃ
  pair7r111 ∷ᵃ
  pair7r112 ∷ᵃ
  pair7r113 ∷ᵃ
  pair7r114 ∷ᵃ
  pair7r115 ∷ᵃ
  pair7r116 ∷ᵃ
  pair7r117 ∷ᵃ
  pair7r118 ∷ᵃ
  pair7r119 ∷ᵃ
  pair7r120 ∷ᵃ
  pair7r121 ∷ᵃ
  pair7r122 ∷ᵃ
  pair7r123 ∷ᵃ
  pair7r124 ∷ᵃ
  pair7r125 ∷ᵃ
  pair7r126 ∷ᵃ
  pair7r127 ∷ᵃ
  pair7r128 ∷ᵃ
  pair7r129 ∷ᵃ
  pair7r130 ∷ᵃ
  pair7r131 ∷ᵃ
  pair7r132 ∷ᵃ
  pair7r133 ∷ᵃ
  pair7r134 ∷ᵃ
  pair7r135 ∷ᵃ
  pair7r136 ∷ᵃ
  pair7r137 ∷ᵃ
  pair7r138 ∷ᵃ
  pair7r139 ∷ᵃ
  pair7r140 ∷ᵃ
  pair7r141 ∷ᵃ
  pair7r142 ∷ᵃ
  pair7r143 ∷ᵃ
  pair7r144 ∷ᵃ
  pair7r145 ∷ᵃ
  pair7r146 ∷ᵃ
  pair7r147 ∷ᵃ
  pair7r148 ∷ᵃ
  pair7r149 ∷ᵃ
  pair7r150 ∷ᵃ
  pair7r151 ∷ᵃ
  pair7r152 ∷ᵃ
  pair7r153 ∷ᵃ
  pair7r154 ∷ᵃ
  pair7r155 ∷ᵃ
  pair7r156 ∷ᵃ
  pair7r157 ∷ᵃ
  pair7r158 ∷ᵃ
  pair7r159 ∷ᵃ
  pair7r160 ∷ᵃ
  pair7r161 ∷ᵃ
  pair7r162 ∷ᵃ
  pair7r163 ∷ᵃ
  pair7r164 ∷ᵃ
  pair7r165 ∷ᵃ
  pair7r166 ∷ᵃ
  pair7r167 ∷ᵃ
  pair7r168 ∷ᵃ
  pair7r169 ∷ᵃ
  pair7r170 ∷ᵃ
  pair7r171 ∷ᵃ
  pair7r172 ∷ᵃ
  pair7r173 ∷ᵃ
  pair7r174 ∷ᵃ
  pair7r175 ∷ᵃ
  pair7r176 ∷ᵃ
  pair7r177 ∷ᵃ
  pair7r178 ∷ᵃ
  pair7r179 ∷ᵃ
  pair7r180 ∷ᵃ
  pair7r181 ∷ᵃ
  pair7r182 ∷ᵃ
  pair7r183 ∷ᵃ
  pair7r184 ∷ᵃ
  pair7r185 ∷ᵃ
  pair7r186 ∷ᵃ
  pair7r187 ∷ᵃ
  pair7r188 ∷ᵃ
  pair7r189 ∷ᵃ
  pair7r190 ∷ᵃ
  pair7r191 ∷ᵃ
  pair7r192 ∷ᵃ
  pair7r193 ∷ᵃ
  pair7r194 ∷ᵃ
  pair7r195 ∷ᵃ
  pair7r196 ∷ᵃ
  pair7r197 ∷ᵃ
  pair7r198 ∷ᵃ
  pair7r199 ∷ᵃ
  pair7r200 ∷ᵃ
  pair7r201 ∷ᵃ
  pair7r202 ∷ᵃ
  pair7r203 ∷ᵃ
  pair7r204 ∷ᵃ
  pair7r205 ∷ᵃ
  pair7r206 ∷ᵃ
  pair7r207 ∷ᵃ
  pair7r208 ∷ᵃ
  pair7r209 ∷ᵃ
  pair7r210 ∷ᵃ
  pair7r211 ∷ᵃ
  pair7r212 ∷ᵃ
  pair7r213 ∷ᵃ
  pair7r214 ∷ᵃ
  pair7r215 ∷ᵃ
  pair7r216 ∷ᵃ
  pair7r217 ∷ᵃ
  pair7r218 ∷ᵃ
  pair7r219 ∷ᵃ
  pair7r220 ∷ᵃ
  pair7r221 ∷ᵃ
  pair7r222 ∷ᵃ
  pair7r223 ∷ᵃ
  pair7r224 ∷ᵃ
  pair7r225 ∷ᵃ
  pair7r226 ∷ᵃ
  pair7r227 ∷ᵃ
  pair7r228 ∷ᵃ
  pair7r229 ∷ᵃ
  pair7r230 ∷ᵃ
  pair7r231 ∷ᵃ
  pair7r232 ∷ᵃ
  pair7r233 ∷ᵃ
  pair7r234 ∷ᵃ
  pair7r235 ∷ᵃ
  pair7r236 ∷ᵃ
  pair7r237 ∷ᵃ
  pair7r238 ∷ᵃ
  pair7r239 ∷ᵃ
  pair7r240 ∷ᵃ
  pair7r241 ∷ᵃ
  pair7r242 ∷ᵃ
  pair7r243 ∷ᵃ
  pair7r244 ∷ᵃ
  pair7r245 ∷ᵃ
  pair7r246 ∷ᵃ
  pair7r247 ∷ᵃ []ᵃ

allRows : (a : Simple) → AllP (PairRow a) coordinates
allRows s0 = rows0
allRows s1 = rows1
allRows s2 = rows2
allRows s3 = rows3
allRows s4 = rows4
allRows s5 = rows5
allRows s6 = rows6
allRows s7 = rows7

minusOneCancels : (x : ℤ) → (- (+ 1)) * x + x ≡ + 0
minusOneCancels x =
  trans (cong ((- (+ 1)) * x +_) (sym (Z.*-identityˡ x)))
    (trans (sym (F.rightDistribute (- (+ 1)) (+ 1) x)) (Z.*-zeroˡ x))

differenceSound : (xs ys : Sparse) → checkZero (difference xs ys) ≡ true →
  (l : Coordinate) → coefficient xs l ≡ coefficient ys l
differenceSound xs ys h l =
  trans (sym (Z.+-identityʳ (coefficient xs l)))
    (trans (cong (coefficient xs l +_) (sym (minusOneCancels (coefficient ys l))))
      (trans (sym (Z.+-assoc (coefficient xs l)
        ((- (+ 1)) * coefficient ys l) (coefficient ys l)))
        (trans (cong (_+ coefficient ys l)
          (trans (cong (coefficient xs l +_) (sym (coeffScale (- (+ 1)) ys l)))
            (trans (sym (coeffAppend xs (minusSparse ys) l))
              (checkZeroSound (difference xs ys) h l))))
          (Z.+-identityˡ (coefficient ys l)))))

pairSparseLaw : (a : Simple) (i j l : Coordinate) →
  coefficient (pairLeft a i j) l ≡ coefficient (pairRight a i j) l
pairSparseLaw a i j l =
  differenceSound (pairLeft a i j) (pairRight a i j)
    (J.allSound (λ k → checkZero (difference (pairLeft a i k) (pairRight a i k)))
      (allGet (allRows a) (complete i)) (complete j)) l

coeffAction : (a : Simple) (xs : Sparse) (l : Coordinate) →
  coefficient (actSparse a xs) l ≡ weighted xs (λ i → matrix a i l)
coeffAction a [] l = refl
coeffAction a ((i , c) ∷ xs) l =
  trans (coeffAppend (scaleSparse c (column a i)) (actSparse a xs) l)
    (cong₂ _+_ (coeffScale c (column a i) l) (coeffAction a xs l))

coeffBracket : (xs ys : Sparse) (l : Coordinate) →
  coefficient (brSparse xs ys) l ≡
    weighted xs (λ i → weighted ys (λ j → F.C i j l))
coeffBracket [] ys l = refl
coeffBracket ((i , c) ∷ xs) ys l =
  trans (coeffAppend (scaleSparse c (J.nested i ys)) (brSparse xs ys) l)
    (cong₂ _+_
      (trans (coeffScale c (J.nested i ys) l)
        (cong (c *_) (trans (J.coeffNested i ys l)
          (weightedCong ys _ _ (λ j → J.fastC i j l)))))
      (coeffBracket xs ys l))
  where
  weightedCong : (ts : Sparse) (f g : Coordinate → ℤ) →
    ((j : Coordinate) → f j ≡ g j) → weighted ts f ≡ weighted ts g
  weightedCong [] f g p = refl
  weightedCong ((j , c) ∷ ts) f g p =
    cong₂ _+_ (cong (c *_) (p j)) (weightedCong ts f g p)

leftKernel : Simple → Coordinate → Coordinate → Coordinate → ℤ
leftKernel a i j l = sum coordinates (λ m → F.C i j m * matrix a m l)

rightKernel : Simple → Coordinate → Coordinate → Coordinate → ℤ
rightKernel a i j l = sum coordinates (λ m →
  matrix a i m * sum coordinates (λ n → matrix a j n * F.C m n l))

leftExact : (a : Simple) (i j l : Coordinate) →
  coefficient (pairLeft a i j) l ≡ (+ 3) * leftKernel a i j l
leftExact a i j l = trans (coeffScale (+ 3) (actSparse a (D.fast i j)) l)
  (cong ((+ 3) *_) (trans (coeffAction a (D.fast i j) l)
    (trans (sym (weightedSum (D.fast i j) (λ m → matrix a m l)))
      (F.sumCong coordinates _ _ (λ m → cong (_* matrix a m l) (J.fastC i j m))))))

rightExact : (a : Simple) (i j l : Coordinate) →
  coefficient (pairRight a i j) l ≡ rightKernel a i j l
rightExact a i j l = trans (coeffBracket (column a i) (column a j) l)
  (trans (sym (weightedSum (column a i)
    (λ m → weighted (column a j) (λ n → F.C m n l))))
    (F.sumCong coordinates _ _ (λ m → cong (matrix a i m *_)
      (sym (weightedSum (column a j) (λ n → F.C m n l))))))

basisLaw : (a : Simple) (i j l : Coordinate) →
  (+ 3) * leftKernel a i j l ≡ rightKernel a i j l
basisLaw a i j l = trans (sym (leftExact a i j l))
  (trans (pairSparseLaw a i j l) (rightExact a i j l))

-- General finite coefficient contraction, with no new geometric assumptions.
contract : (f : Module) (M : Matrix) (v : Module) →
  sum coordinates (λ m → linear M f m * v m) ≡
  sum coordinates (λ i → f i * sum coordinates (λ m → M i m * v m))
contract f M v =
  trans (F.sumCong coordinates _ _ (λ m →
    trans (F.sumRightScale coordinates (λ i → f i * M i m) (v m))
      (F.sumCong coordinates _ _ (λ i → Z.*-assoc (f i) (M i m) (v m)))))
    (trans (F.sumSwap coordinates coordinates (λ m i → f i * (M i m * v m)))
      (F.sumCong coordinates _ _ (λ i →
        F.sumScale coordinates (f i) (λ m → M i m * v m))))

bilin : Module → Module → Matrix → ℤ
bilin f g K = sum coordinates (λ i → f i * sum coordinates (λ j → g j * K i j))

bilinCong : (f g : Module) (K L : Matrix) →
  ((i j : Coordinate) → K i j ≡ L i j) → bilin f g K ≡ bilin f g L
bilinCong f g K L p = F.sumCong coordinates _ _ (λ i →
  cong (f i *_) (F.sumCong coordinates _ _ (λ j → cong (g j *_) (p i j))))

bilinScale : (s : ℤ) (f g : Module) (K : Matrix) →
  bilin f g (λ i j → s * K i j) ≡ s * bilin f g K
bilinScale s f g K = trans (F.sumCong coordinates _ _ (λ i →
  trans (cong (f i *_) (trans
    (F.sumCong coordinates _ _ (λ j → F.mulSwap (g j) s (K i j)))
    (F.sumScale coordinates s (λ j → g j * K i j))))
    (F.mulSwap (f i) s (sum coordinates (λ j → g j * K i j)))))
  (F.sumScale coordinates s _)

postContract : (a : Simple) (f g : Module) (l : Coordinate) →
  action3 a (F.bracket f g) l ≡ bilin f g (λ i j → leftKernel a i j l)
postContract a f g l = trans
  (contract f (λ i m → sum coordinates (λ j → g j * F.C i j m))
    (λ m → matrix a m l))
  (F.sumCong coordinates _ _ (λ i →
    cong (f i *_) (contract g (λ j m → F.C i j m) (λ m → matrix a m l))))

rightContract : (M : Matrix) (f g : Module) (K : Matrix) →
  bilin f (linear M g) K ≡
  bilin f g (λ i j → sum coordinates (λ n → M j n * K i n))
rightContract M f g K = F.sumCong coordinates _ _ (λ i →
  cong (f i *_) (contract g M (K i)))

leftContract : (M : Matrix) (f g : Module) (K : Matrix) →
  bilin (linear M f) g K ≡
  bilin f g (λ i j → sum coordinates (λ m → M i m * K m j))
leftContract M f g K =
  trans (contract f M (λ m → sum coordinates (λ j → g j * K m j)))
    (F.sumCong coordinates _ _ (λ i →
      cong (f i *_) (trans
        (F.sumCong coordinates _ _ (λ m →
          trans (sym (F.sumScale coordinates (M i m) (λ j → g j * K m j)))
            (F.sumCong coordinates _ _ (λ j → F.mulSwap (M i m) (g j) (K m j)))))
        (trans (F.sumSwap coordinates coordinates (λ m j → g j * (M i m * K m j)))
          (F.sumCong coordinates _ _ (λ j →
            F.sumScale coordinates (g j) (λ m → M i m * K m j)))))))

preContract : (a : Simple) (f g : Module) (l : Coordinate) →
  F.bracket (action3 a f) (action3 a g) l ≡
    bilin f g (λ i j → rightKernel a i j l)
preContract a f g l = trans
  (rightContract (matrix a) (action3 a f) g (λ m n → F.C m n l))
  (leftContract (matrix a) f g (λ m j →
    sum coordinates (λ n → matrix a j n * F.C m n l)))

-- A = 3 n_alpha. Thus [Ax,Ay] = 3 A[x,y], not A[x,y].
-- Dividing by 9 over Q(omega) gives the ordinary automorphism identity.
scaledIntertwining : (a : Simple) (f g : Module) (l : Coordinate) →
  (+ 3) * action3 a (F.bracket f g) l ≡ F.bracket (action3 a f) (action3 a g) l
scaledIntertwining a f g l =
  trans (cong ((+ 3) *_) (postContract a f g l))
    (trans (sym (bilinScale (+ 3) f g (λ i j → leftKernel a i j l)))
      (trans (bilinCong f g _ _ (λ i j → basisLaw a i j l))
        (sym (preContract a f g l))))

nativeScaledIntertwining : (a : Simple) (f g : F.NativeModule) (x : Native.BasisLabel) →
  (+ 3) * nativeAction3 a (F.nativeBracket f g) x ≡
    F.nativeBracket (nativeAction3 a f) (nativeAction3 a g) x
nativeScaledIntertwining a f g x =
  trans (cong ((+ 3) *_)
    (F.sumCong coordinates _ _ (λ i →
      cong (_* matrix a i (B.basisForward x))
        (F.nativeRight (F.bracket (F.toModule f) (F.toModule g)) i))))
    (trans (scaledIntertwining a (F.toModule f) (F.toModule g) (B.basisForward x))
      (sym (F.sumCong coordinates _ _ (λ i →
        cong₂ _*_
          (F.nativeRight (action3 a (F.toModule f)) i)
          (F.sumCong coordinates _ _ (λ j →
            cong (_* F.C i j (B.basisForward x))
              (F.nativeRight (action3 a (F.toModule g)) j)))))))

-- Original receipt retained as the provenance/diagnostic owner only.
originalWeylOrder : Nat
originalWeylOrder = Original.fullWeylDiagnosticOrder Original.canonicalStructuredE8WeylReceipt

-- Concrete nonempty words. Composition is ordinary function composition:
-- push a w represents a after w; there is no hidden phase normalization.
data Word : Set where
  one : Simple → Word
  push : Simple → Word → Word

wordColumn : Word → Coordinate → Sparse
wordColumn (one a) i = column a i
wordColumn (push a w) i = actSparse a (wordColumn w i)

wordMatrix : Word → Matrix
wordMatrix w i l = coefficient (wordColumn w i) l

wordAction : Word → Module → Module
wordAction (one a) f = action3 a f
wordAction (push a w) f = action3 a (wordAction w f)

wordExpand : (w : Word) (f : Module) (l : Coordinate) →
  wordAction w f l ≡ linear (wordMatrix w) f l
wordExpand (one a) f l = refl
wordExpand (push a w) f l =
  trans (F.sumCong coordinates _ _ (λ m →
    cong (_* matrix a m l) (wordExpand w f m)))
    (trans (contract f (wordMatrix w) (λ m → matrix a m l))
      (F.sumCong coordinates _ _ (λ i →
        cong (f i *_) (trans
          (weightedSum (wordColumn w i) (λ m → matrix a m l))
          (sym (coeffAction a (wordColumn w i) l))))))

WordRow : Word → Word → Set
WordRow w v = J.all (λ i → checkZero (difference (wordColumn w i) (wordColumn v i)))
  coordinates ≡ true

wordRelation : (w v : Word) → WordRow w v →
  (f : Module) (l : Coordinate) → wordAction w f l ≡ wordAction v f l
wordRelation w v h f l =
  trans (wordExpand w f l)
    (trans (F.sumCong coordinates _ _ (λ i →
      cong (f i *_) (differenceSound (wordColumn w i) (wordColumn v i)
        (J.allSound (λ k → checkZero (difference (wordColumn w k) (wordColumn v k)))
          h (complete i)) l)))
      (sym (wordExpand v f l)))

two : Simple → Simple → Word
two a b = push a (one b)

three : Simple → Simple → Simple → Word
three a b c = push a (two b c)

four : Simple → Word
four a = push a (three a a a)

-- The seven edges are the literal e8_data() source graph:
-- (0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(2,7).
-- All 28 unordered simple-generator pairs are paid below.
braid01Check : WordRow (three s0 s1 s0) (three s1 s0 s1)
braid01Check = refl

braid01 : (f : Module) (l : Coordinate) →
  wordAction (three s0 s1 s0) f l ≡ wordAction (three s1 s0 s1) f l
braid01 = wordRelation (three s0 s1 s0) (three s1 s0 s1) braid01Check

braid02Check : WordRow (two s0 s2) (two s2 s0)
braid02Check = refl

braid02 : (f : Module) (l : Coordinate) →
  wordAction (two s0 s2) f l ≡ wordAction (two s2 s0) f l
braid02 = wordRelation (two s0 s2) (two s2 s0) braid02Check

braid03Check : WordRow (two s0 s3) (two s3 s0)
braid03Check = refl

braid03 : (f : Module) (l : Coordinate) →
  wordAction (two s0 s3) f l ≡ wordAction (two s3 s0) f l
braid03 = wordRelation (two s0 s3) (two s3 s0) braid03Check

braid04Check : WordRow (two s0 s4) (two s4 s0)
braid04Check = refl

braid04 : (f : Module) (l : Coordinate) →
  wordAction (two s0 s4) f l ≡ wordAction (two s4 s0) f l
braid04 = wordRelation (two s0 s4) (two s4 s0) braid04Check

braid05Check : WordRow (two s0 s5) (two s5 s0)
braid05Check = refl

braid05 : (f : Module) (l : Coordinate) →
  wordAction (two s0 s5) f l ≡ wordAction (two s5 s0) f l
braid05 = wordRelation (two s0 s5) (two s5 s0) braid05Check

braid06Check : WordRow (two s0 s6) (two s6 s0)
braid06Check = refl

braid06 : (f : Module) (l : Coordinate) →
  wordAction (two s0 s6) f l ≡ wordAction (two s6 s0) f l
braid06 = wordRelation (two s0 s6) (two s6 s0) braid06Check

braid07Check : WordRow (two s0 s7) (two s7 s0)
braid07Check = refl

braid07 : (f : Module) (l : Coordinate) →
  wordAction (two s0 s7) f l ≡ wordAction (two s7 s0) f l
braid07 = wordRelation (two s0 s7) (two s7 s0) braid07Check

braid12Check : WordRow (three s1 s2 s1) (three s2 s1 s2)
braid12Check = refl

braid12 : (f : Module) (l : Coordinate) →
  wordAction (three s1 s2 s1) f l ≡ wordAction (three s2 s1 s2) f l
braid12 = wordRelation (three s1 s2 s1) (three s2 s1 s2) braid12Check

braid13Check : WordRow (two s1 s3) (two s3 s1)
braid13Check = refl

braid13 : (f : Module) (l : Coordinate) →
  wordAction (two s1 s3) f l ≡ wordAction (two s3 s1) f l
braid13 = wordRelation (two s1 s3) (two s3 s1) braid13Check

braid14Check : WordRow (two s1 s4) (two s4 s1)
braid14Check = refl

braid14 : (f : Module) (l : Coordinate) →
  wordAction (two s1 s4) f l ≡ wordAction (two s4 s1) f l
braid14 = wordRelation (two s1 s4) (two s4 s1) braid14Check

braid15Check : WordRow (two s1 s5) (two s5 s1)
braid15Check = refl

braid15 : (f : Module) (l : Coordinate) →
  wordAction (two s1 s5) f l ≡ wordAction (two s5 s1) f l
braid15 = wordRelation (two s1 s5) (two s5 s1) braid15Check

braid16Check : WordRow (two s1 s6) (two s6 s1)
braid16Check = refl

braid16 : (f : Module) (l : Coordinate) →
  wordAction (two s1 s6) f l ≡ wordAction (two s6 s1) f l
braid16 = wordRelation (two s1 s6) (two s6 s1) braid16Check

braid17Check : WordRow (two s1 s7) (two s7 s1)
braid17Check = refl

braid17 : (f : Module) (l : Coordinate) →
  wordAction (two s1 s7) f l ≡ wordAction (two s7 s1) f l
braid17 = wordRelation (two s1 s7) (two s7 s1) braid17Check

braid23Check : WordRow (three s2 s3 s2) (three s3 s2 s3)
braid23Check = refl

braid23 : (f : Module) (l : Coordinate) →
  wordAction (three s2 s3 s2) f l ≡ wordAction (three s3 s2 s3) f l
braid23 = wordRelation (three s2 s3 s2) (three s3 s2 s3) braid23Check

braid24Check : WordRow (two s2 s4) (two s4 s2)
braid24Check = refl

braid24 : (f : Module) (l : Coordinate) →
  wordAction (two s2 s4) f l ≡ wordAction (two s4 s2) f l
braid24 = wordRelation (two s2 s4) (two s4 s2) braid24Check

braid25Check : WordRow (two s2 s5) (two s5 s2)
braid25Check = refl

braid25 : (f : Module) (l : Coordinate) →
  wordAction (two s2 s5) f l ≡ wordAction (two s5 s2) f l
braid25 = wordRelation (two s2 s5) (two s5 s2) braid25Check

braid26Check : WordRow (two s2 s6) (two s6 s2)
braid26Check = refl

braid26 : (f : Module) (l : Coordinate) →
  wordAction (two s2 s6) f l ≡ wordAction (two s6 s2) f l
braid26 = wordRelation (two s2 s6) (two s6 s2) braid26Check

braid27Check : WordRow (three s2 s7 s2) (three s7 s2 s7)
braid27Check = refl

braid27 : (f : Module) (l : Coordinate) →
  wordAction (three s2 s7 s2) f l ≡ wordAction (three s7 s2 s7) f l
braid27 = wordRelation (three s2 s7 s2) (three s7 s2 s7) braid27Check

braid34Check : WordRow (three s3 s4 s3) (three s4 s3 s4)
braid34Check = refl

braid34 : (f : Module) (l : Coordinate) →
  wordAction (three s3 s4 s3) f l ≡ wordAction (three s4 s3 s4) f l
braid34 = wordRelation (three s3 s4 s3) (three s4 s3 s4) braid34Check

braid35Check : WordRow (two s3 s5) (two s5 s3)
braid35Check = refl

braid35 : (f : Module) (l : Coordinate) →
  wordAction (two s3 s5) f l ≡ wordAction (two s5 s3) f l
braid35 = wordRelation (two s3 s5) (two s5 s3) braid35Check

braid36Check : WordRow (two s3 s6) (two s6 s3)
braid36Check = refl

braid36 : (f : Module) (l : Coordinate) →
  wordAction (two s3 s6) f l ≡ wordAction (two s6 s3) f l
braid36 = wordRelation (two s3 s6) (two s6 s3) braid36Check

braid37Check : WordRow (two s3 s7) (two s7 s3)
braid37Check = refl

braid37 : (f : Module) (l : Coordinate) →
  wordAction (two s3 s7) f l ≡ wordAction (two s7 s3) f l
braid37 = wordRelation (two s3 s7) (two s7 s3) braid37Check

braid45Check : WordRow (three s4 s5 s4) (three s5 s4 s5)
braid45Check = refl

braid45 : (f : Module) (l : Coordinate) →
  wordAction (three s4 s5 s4) f l ≡ wordAction (three s5 s4 s5) f l
braid45 = wordRelation (three s4 s5 s4) (three s5 s4 s5) braid45Check

braid46Check : WordRow (two s4 s6) (two s6 s4)
braid46Check = refl

braid46 : (f : Module) (l : Coordinate) →
  wordAction (two s4 s6) f l ≡ wordAction (two s6 s4) f l
braid46 = wordRelation (two s4 s6) (two s6 s4) braid46Check

braid47Check : WordRow (two s4 s7) (two s7 s4)
braid47Check = refl

braid47 : (f : Module) (l : Coordinate) →
  wordAction (two s4 s7) f l ≡ wordAction (two s7 s4) f l
braid47 = wordRelation (two s4 s7) (two s7 s4) braid47Check

braid56Check : WordRow (three s5 s6 s5) (three s6 s5 s6)
braid56Check = refl

braid56 : (f : Module) (l : Coordinate) →
  wordAction (three s5 s6 s5) f l ≡ wordAction (three s6 s5 s6) f l
braid56 = wordRelation (three s5 s6 s5) (three s6 s5 s6) braid56Check

braid57Check : WordRow (two s5 s7) (two s7 s5)
braid57Check = refl

braid57 : (f : Module) (l : Coordinate) →
  wordAction (two s5 s7) f l ≡ wordAction (two s7 s5) f l
braid57 = wordRelation (two s5 s7) (two s7 s5) braid57Check

braid67Check : WordRow (two s6 s7) (two s7 s6)
braid67Check = refl

braid67 : (f : Module) (l : Coordinate) →
  wordAction (two s6 s7) f l ≡ wordAction (two s7 s6) f l
braid67 = wordRelation (two s6 s7) (two s7 s6) braid67Check

-- Recover the original simple-root indices directly from the generated
-- data (which checks the unique Dynkin identification).
simpleCoordinate : Simple → Coordinate
simpleCoordinate a = D.coord (FIndex (actorCode a) A.simpleRootCodes)
  where
  FIndex : Nat → List Nat → Nat
  FIndex n [] = zero
  FIndex zero (x ∷ xs) = x
  FIndex (suc n) (x ∷ xs) = FIndex n xs

squareSign9 : Simple → Coordinate → ℤ
squareSign9 a (inj₂ h) = + 9
squareSign9 a (inj₁ i) with simpleCoordinate a
... | inj₂ h = + 9
... | inj₁ j with ∣ F.dot (F.root i) (F.root j) ∣ == 4
...   | true = - (+ 9)
...   | false = + 9

diagonal : (Coordinate → ℤ) → Coordinate → Sparse
diagonal d i = (i , d i) ∷ []

DiagonalRow : Word → (Coordinate → ℤ) → Set
DiagonalRow w d = J.all (λ i →
  checkZero (difference (wordColumn w i) (diagonal d i))) coordinates ≡ true

natSym : (m n : Nat) → (m == n) ≡ (n == m)
natSym zero zero = refl
natSym zero (suc n) = refl
natSym (suc m) zero = refl
natSym (suc m) (suc n) = natSym m n

diagonalContribution : (d : Coordinate → ℤ) (i l : Coordinate) →
  coefficient (diagonal d i) l ≡ F.contribution i (l , d i)
diagonalContribution d i l =
  trans (Z.+-identityʳ (F.contribution l (i , d i)))
    (trans (J.contributionSelect l (i , d i))
      (trans (cong (λ b → J.select b (d i)) (natSym (F.code l) (F.code i)))
        (sym (J.contributionSelect i (l , d i)))))

diagonalMove : (d f : Coordinate → ℤ) (i l : Coordinate) →
  f i * F.contribution i (l , d i) ≡
    F.contribution i (l , + 1) * (d i * f i)
diagonalMove d f i l with F.code i == F.code l
... | true = trans (Z.*-comm (f i) (d i)) (sym (Z.*-identityˡ (d i * f i)))
... | false = trans (Z.*-zeroʳ (f i)) (sym (Z.*-zeroˡ (d i * f i)))

diagonalLaw : (w : Word) (d : Coordinate → ℤ) → DiagonalRow w d →
  (f : Module) (l : Coordinate) → wordAction w f l ≡ d l * f l
diagonalLaw w d h f l =
  trans (wordExpand w f l)
    (trans (F.sumCong coordinates _ _ (λ i →
      trans (cong (f i *_) (trans
        (differenceSound (wordColumn w i) (diagonal d i)
          (J.allSound (λ k → checkZero (difference (wordColumn w k) (diagonal d k)))
            h (complete i)) l)
        (diagonalContribution d i l)))
        (diagonalMove d f i l)))
      (trans (J.sumDelta coordinates l (+ 1) (λ i → d i * f i)
        (complete l) J.inventoryUnique)
        (Z.*-identityˡ (d l * f l))))

square0Check : DiagonalRow (two s0 s0) (squareSign9 s0)
square0Check = refl

fourth0Check : DiagonalRow (four s0) (λ _ → + 81)
fourth0Check = refl

square1Check : DiagonalRow (two s1 s1) (squareSign9 s1)
square1Check = refl

fourth1Check : DiagonalRow (four s1) (λ _ → + 81)
fourth1Check = refl

square2Check : DiagonalRow (two s2 s2) (squareSign9 s2)
square2Check = refl

fourth2Check : DiagonalRow (four s2) (λ _ → + 81)
fourth2Check = refl

square3Check : DiagonalRow (two s3 s3) (squareSign9 s3)
square3Check = refl

fourth3Check : DiagonalRow (four s3) (λ _ → + 81)
fourth3Check = refl

square4Check : DiagonalRow (two s4 s4) (squareSign9 s4)
square4Check = refl

fourth4Check : DiagonalRow (four s4) (λ _ → + 81)
fourth4Check = refl

square5Check : DiagonalRow (two s5 s5) (squareSign9 s5)
square5Check = refl

fourth5Check : DiagonalRow (four s5) (λ _ → + 81)
fourth5Check = refl

square6Check : DiagonalRow (two s6 s6) (squareSign9 s6)
square6Check = refl

fourth6Check : DiagonalRow (four s6) (λ _ → + 81)
fourth6Check = refl

square7Check : DiagonalRow (two s7 s7) (squareSign9 s7)
square7Check = refl

fourth7Check : DiagonalRow (four s7) (λ _ → + 81)
fourth7Check = refl

squareCheck : (a : Simple) → DiagonalRow (two a a) (squareSign9 a)
squareCheck s0 = square0Check
squareCheck s1 = square1Check
squareCheck s2 = square2Check
squareCheck s3 = square3Check
squareCheck s4 = square4Check
squareCheck s5 = square5Check
squareCheck s6 = square6Check
squareCheck s7 = square7Check

fourthCheck : (a : Simple) → DiagonalRow (four a) (λ _ → + 81)
fourthCheck s0 = fourth0Check
fourthCheck s1 = fourth1Check
fourthCheck s2 = fourth2Check
fourthCheck s3 = fourth3Check
fourthCheck s4 = fourth4Check
fourthCheck s5 = fourth5Check
fourthCheck s6 = fourth6Check
fourthCheck s7 = fourth7Check

-- A=3n; A²=9 times the coroot parity and A⁴=81I.
-- Therefore n has an inverse over Q, not over the integral module.
squareLaw : (a : Simple) (f : Module) (l : Coordinate) →
  wordAction (two a a) f l ≡ squareSign9 a l * f l
squareLaw a = diagonalLaw (two a a) (squareSign9 a) (squareCheck a)

fourthLaw : (a : Simple) (f : Module) (l : Coordinate) →
  wordAction (four a) f l ≡ (+ 81) * f l
fourthLaw a = diagonalLaw (four a) (λ _ → + 81) (fourthCheck a)

-- Literal Tits construction from the previously certified bracket:
-- ad_T is three times ad for the unscaled Chevalley algebra.
-- E18 = 18 I + 6 ad_T + ad_T², with ad_T³=0.
-- epsilon(alpha,-alpha)=-1, so the middle exponential uses e_-alpha.
negRoot : List ℤ → List ℤ
negRoot [] = []
negRoot (x ∷ xs) = (- x) ∷ negRoot xs

oppositeCoordinate : Coordinate → Coordinate
oppositeCoordinate (inj₂ h) = inj₂ h
oppositeCoordinate (inj₁ i) with F.findRoot (negRoot (F.root i)) F.rootIndices
... | just j = inj₁ j
... | nothing = inj₁ i

unitColumn : Coordinate → Sparse
unitColumn i = (i , + 1) ∷ []

ad3 : Coordinate → Sparse → Sparse
ad3 = J.nested

adCube : Coordinate → Coordinate → Sparse
adCube a i = ad3 a (ad3 a (ad3 a (unitColumn i)))

exp18 : Coordinate → Sparse → Sparse
exp18 a xs = scaleSparse (+ 18) xs ++
  (scaleSparse (+ 6) (ad3 a xs) ++ ad3 a (ad3 a xs))

titsNumerator : Simple → Coordinate → Sparse
titsNumerator a i = exp18 (simpleCoordinate a)
  (exp18 (oppositeCoordinate (simpleCoordinate a))
    (exp18 (simpleCoordinate a) (unitColumn i)))

TitsRow : Simple → Set
TitsRow a = J.all (λ i →
  checkZero (difference (titsNumerator a i) (scaleSparse (+ 1944) (column a i))))
    coordinates ≡ true

NilpotentRow : Simple → Set
NilpotentRow a = J.all (λ i →
  J._and_ (checkZero (adCube (simpleCoordinate a) i))
    (checkZero (adCube (oppositeCoordinate (simpleCoordinate a)) i)))
      coordinates ≡ true

tits0Check : TitsRow s0
tits0Check = refl

nilpotent0Check : NilpotentRow s0
nilpotent0Check = refl

tits1Check : TitsRow s1
tits1Check = refl

nilpotent1Check : NilpotentRow s1
nilpotent1Check = refl

tits2Check : TitsRow s2
tits2Check = refl

nilpotent2Check : NilpotentRow s2
nilpotent2Check = refl

tits3Check : TitsRow s3
tits3Check = refl

nilpotent3Check : NilpotentRow s3
nilpotent3Check = refl

tits4Check : TitsRow s4
tits4Check = refl

nilpotent4Check : NilpotentRow s4
nilpotent4Check = refl

tits5Check : TitsRow s5
tits5Check = refl

nilpotent5Check : NilpotentRow s5
nilpotent5Check = refl

tits6Check : TitsRow s6
tits6Check = refl

nilpotent6Check : NilpotentRow s6
nilpotent6Check = refl

tits7Check : TitsRow s7
tits7Check = refl

nilpotent7Check : NilpotentRow s7
nilpotent7Check = refl

titsCheck : (a : Simple) → TitsRow a
titsCheck s0 = tits0Check
titsCheck s1 = tits1Check
titsCheck s2 = tits2Check
titsCheck s3 = tits3Check
titsCheck s4 = tits4Check
titsCheck s5 = tits5Check
titsCheck s6 = tits6Check
titsCheck s7 = tits7Check

nilpotentCheck : (a : Simple) → NilpotentRow a
nilpotentCheck s0 = nilpotent0Check
nilpotentCheck s1 = nilpotent1Check
nilpotentCheck s2 = nilpotent2Check
nilpotentCheck s3 = nilpotent3Check
nilpotentCheck s4 = nilpotent4Check
nilpotentCheck s5 = nilpotent5Check
nilpotentCheck s6 = nilpotent6Check
nilpotentCheck s7 = nilpotent7Check

titsExact : (a : Simple) (i l : Coordinate) →
  coefficient (titsNumerator a i) l ≡ (+ 1944) * matrix a i l
titsExact a i l =
  trans (differenceSound (titsNumerator a i) (scaleSparse (+ 1944) (column a i))
    (J.allSound (λ k →
      checkZero (difference (titsNumerator a k) (scaleSparse (+ 1944) (column a k))))
      (titsCheck a) (complete i)) l)
    (coeffScale (+ 1944) (column a i) l)

nilpotentPositive : (a : Simple) (i l : Coordinate) →
  coefficient (adCube (simpleCoordinate a) i) l ≡ + 0
nilpotentPositive a i l =
  checkZeroSound (adCube (simpleCoordinate a) i)
    (J.andL (J.allSound (λ k →
      J._and_ (checkZero (adCube (simpleCoordinate a) k))
        (checkZero (adCube (oppositeCoordinate (simpleCoordinate a)) k)))
      (nilpotentCheck a) (complete i))) l

nilpotentNegative : (a : Simple) (i l : Coordinate) →
  coefficient (adCube (oppositeCoordinate (simpleCoordinate a)) i) l ≡ + 0
nilpotentNegative a i l =
  checkZeroSound (adCube (oppositeCoordinate (simpleCoordinate a)) i)
    (J.andR (J.allSound (λ k →
      J._and_ (checkZero (adCube (simpleCoordinate a) k))
        (checkZero (adCube (oppositeCoordinate (simpleCoordinate a)) k)))
      (nilpotentCheck a) (complete i))) l

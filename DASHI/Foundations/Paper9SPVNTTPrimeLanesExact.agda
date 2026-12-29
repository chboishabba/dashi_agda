module DASHI.Foundations.Paper9SPVNTTPrimeLanesExact where

-- Concrete kernel-checkable trial certificates, stdlib roughness theorem.
-- Trial blocks are explicit 128-divisor segments, not a trusted Boolean
-- returned from external code. No proof by billion-element enumeration.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Data.Nat.DivMod using (_%_; _/_; m*n%n≡0)
open import Data.Nat.Divisibility using (_∣_; _∤_; divides)
open import Data.Nat.Primality using (Prime; _Rough_; 2-rough; ∤⇒rough-suc; rough∧square>⇒prime)
open import Relation.Nullary.Decidable using (yes; no; from-yes)
import DASHI.Foundations.Paper9SPVNTTPrimeFieldExact as F

scan : Nat → Nat → Nat → Bool
scan n d zero = true
scan n d (suc fuel) with n % suc d ≟ zero
... | yes _ = false
... | no _ = scan n (suc d) fuel

advance : Nat → Nat → Nat
advance d zero = d
advance d (suc fuel) = advance (suc d) fuel

notDivisor : ∀ n d → (n % suc d ≡ zero → ⊥) → suc d ∤ n
notDivisor n d nonzero (divides q eq) =
  nonzero (trans (cong (_% suc d) eq) (m*n%n≡0 q (suc d)))

extend : ∀ n d fuel → suc d Rough n → scan n d fuel ≡ true →
  suc (advance d fuel) Rough n
extend n d zero rough checked = rough
extend n d (suc fuel) rough checked with n % suc d ≟ zero
... | yes _ = ⊥-elim (falseNotTrue checked)
  where
  falseNotTrue : false ≡ true → ⊥
  falseNotTrue ()
... | no nz = extend n (suc d) fuel (∤⇒rough-suc (notDivisor n d nz) rough) checked

module Lane0 where
  p : Nat
  p = 998244353

  rough0 : 2 Rough p
  rough0 = 2-rough

  rough1 : 130 Rough p
  rough1 = extend p 1 128 rough0 refl

  rough2 : 258 Rough p
  rough2 = extend p 129 128 rough1 refl

  rough3 : 386 Rough p
  rough3 = extend p 257 128 rough2 refl

  rough4 : 514 Rough p
  rough4 = extend p 385 128 rough3 refl

  rough5 : 642 Rough p
  rough5 = extend p 513 128 rough4 refl

  rough6 : 770 Rough p
  rough6 = extend p 641 128 rough5 refl

  rough7 : 898 Rough p
  rough7 = extend p 769 128 rough6 refl

  rough8 : 1026 Rough p
  rough8 = extend p 897 128 rough7 refl

  rough9 : 1154 Rough p
  rough9 = extend p 1025 128 rough8 refl

  rough10 : 1282 Rough p
  rough10 = extend p 1153 128 rough9 refl

  rough11 : 1410 Rough p
  rough11 = extend p 1281 128 rough10 refl

  rough12 : 1538 Rough p
  rough12 = extend p 1409 128 rough11 refl

  rough13 : 1666 Rough p
  rough13 = extend p 1537 128 rough12 refl

  rough14 : 1794 Rough p
  rough14 = extend p 1665 128 rough13 refl

  rough15 : 1922 Rough p
  rough15 = extend p 1793 128 rough14 refl

  rough16 : 2050 Rough p
  rough16 = extend p 1921 128 rough15 refl

  rough17 : 2178 Rough p
  rough17 = extend p 2049 128 rough16 refl

  rough18 : 2306 Rough p
  rough18 = extend p 2177 128 rough17 refl

  rough19 : 2434 Rough p
  rough19 = extend p 2305 128 rough18 refl

  rough20 : 2562 Rough p
  rough20 = extend p 2433 128 rough19 refl

  rough21 : 2690 Rough p
  rough21 = extend p 2561 128 rough20 refl

  rough22 : 2818 Rough p
  rough22 = extend p 2689 128 rough21 refl

  rough23 : 2946 Rough p
  rough23 = extend p 2817 128 rough22 refl

  rough24 : 3074 Rough p
  rough24 = extend p 2945 128 rough23 refl

  rough25 : 3202 Rough p
  rough25 = extend p 3073 128 rough24 refl

  rough26 : 3330 Rough p
  rough26 = extend p 3201 128 rough25 refl

  rough27 : 3458 Rough p
  rough27 = extend p 3329 128 rough26 refl

  rough28 : 3586 Rough p
  rough28 = extend p 3457 128 rough27 refl

  rough29 : 3714 Rough p
  rough29 = extend p 3585 128 rough28 refl

  rough30 : 3842 Rough p
  rough30 = extend p 3713 128 rough29 refl

  rough31 : 3970 Rough p
  rough31 = extend p 3841 128 rough30 refl

  rough32 : 4098 Rough p
  rough32 = extend p 3969 128 rough31 refl

  rough33 : 4226 Rough p
  rough33 = extend p 4097 128 rough32 refl

  rough34 : 4354 Rough p
  rough34 = extend p 4225 128 rough33 refl

  rough35 : 4482 Rough p
  rough35 = extend p 4353 128 rough34 refl

  rough36 : 4610 Rough p
  rough36 = extend p 4481 128 rough35 refl

  rough37 : 4738 Rough p
  rough37 = extend p 4609 128 rough36 refl

  rough38 : 4866 Rough p
  rough38 = extend p 4737 128 rough37 refl

  rough39 : 4994 Rough p
  rough39 = extend p 4865 128 rough38 refl

  rough40 : 5122 Rough p
  rough40 = extend p 4993 128 rough39 refl

  rough41 : 5250 Rough p
  rough41 = extend p 5121 128 rough40 refl

  rough42 : 5378 Rough p
  rough42 = extend p 5249 128 rough41 refl

  rough43 : 5506 Rough p
  rough43 = extend p 5377 128 rough42 refl

  rough44 : 5634 Rough p
  rough44 = extend p 5505 128 rough43 refl

  rough45 : 5762 Rough p
  rough45 = extend p 5633 128 rough44 refl

  rough46 : 5890 Rough p
  rough46 = extend p 5761 128 rough45 refl

  rough47 : 6018 Rough p
  rough47 = extend p 5889 128 rough46 refl

  rough48 : 6146 Rough p
  rough48 = extend p 6017 128 rough47 refl

  rough49 : 6274 Rough p
  rough49 = extend p 6145 128 rough48 refl

  rough50 : 6402 Rough p
  rough50 = extend p 6273 128 rough49 refl

  rough51 : 6530 Rough p
  rough51 = extend p 6401 128 rough50 refl

  rough52 : 6658 Rough p
  rough52 = extend p 6529 128 rough51 refl

  rough53 : 6786 Rough p
  rough53 = extend p 6657 128 rough52 refl

  rough54 : 6914 Rough p
  rough54 = extend p 6785 128 rough53 refl

  rough55 : 7042 Rough p
  rough55 = extend p 6913 128 rough54 refl

  rough56 : 7170 Rough p
  rough56 = extend p 7041 128 rough55 refl

  rough57 : 7298 Rough p
  rough57 = extend p 7169 128 rough56 refl

  rough58 : 7426 Rough p
  rough58 = extend p 7297 128 rough57 refl

  rough59 : 7554 Rough p
  rough59 = extend p 7425 128 rough58 refl

  rough60 : 7682 Rough p
  rough60 = extend p 7553 128 rough59 refl

  rough61 : 7810 Rough p
  rough61 = extend p 7681 128 rough60 refl

  rough62 : 7938 Rough p
  rough62 = extend p 7809 128 rough61 refl

  rough63 : 8066 Rough p
  rough63 = extend p 7937 128 rough62 refl

  rough64 : 8194 Rough p
  rough64 = extend p 8065 128 rough63 refl

  rough65 : 8322 Rough p
  rough65 = extend p 8193 128 rough64 refl

  rough66 : 8450 Rough p
  rough66 = extend p 8321 128 rough65 refl

  rough67 : 8578 Rough p
  rough67 = extend p 8449 128 rough66 refl

  rough68 : 8706 Rough p
  rough68 = extend p 8577 128 rough67 refl

  rough69 : 8834 Rough p
  rough69 = extend p 8705 128 rough68 refl

  rough70 : 8962 Rough p
  rough70 = extend p 8833 128 rough69 refl

  rough71 : 9090 Rough p
  rough71 = extend p 8961 128 rough70 refl

  rough72 : 9218 Rough p
  rough72 = extend p 9089 128 rough71 refl

  rough73 : 9346 Rough p
  rough73 = extend p 9217 128 rough72 refl

  rough74 : 9474 Rough p
  rough74 = extend p 9345 128 rough73 refl

  rough75 : 9602 Rough p
  rough75 = extend p 9473 128 rough74 refl

  rough76 : 9730 Rough p
  rough76 = extend p 9601 128 rough75 refl

  rough77 : 9858 Rough p
  rough77 = extend p 9729 128 rough76 refl

  rough78 : 9986 Rough p
  rough78 = extend p 9857 128 rough77 refl

  rough79 : 10114 Rough p
  rough79 = extend p 9985 128 rough78 refl

  rough80 : 10242 Rough p
  rough80 = extend p 10113 128 rough79 refl

  rough81 : 10370 Rough p
  rough81 = extend p 10241 128 rough80 refl

  rough82 : 10498 Rough p
  rough82 = extend p 10369 128 rough81 refl

  rough83 : 10626 Rough p
  rough83 = extend p 10497 128 rough82 refl

  rough84 : 10754 Rough p
  rough84 = extend p 10625 128 rough83 refl

  rough85 : 10882 Rough p
  rough85 = extend p 10753 128 rough84 refl

  rough86 : 11010 Rough p
  rough86 = extend p 10881 128 rough85 refl

  rough87 : 11138 Rough p
  rough87 = extend p 11009 128 rough86 refl

  rough88 : 11266 Rough p
  rough88 = extend p 11137 128 rough87 refl

  rough89 : 11394 Rough p
  rough89 = extend p 11265 128 rough88 refl

  rough90 : 11522 Rough p
  rough90 = extend p 11393 128 rough89 refl

  rough91 : 11650 Rough p
  rough91 = extend p 11521 128 rough90 refl

  rough92 : 11778 Rough p
  rough92 = extend p 11649 128 rough91 refl

  rough93 : 11906 Rough p
  rough93 = extend p 11777 128 rough92 refl

  rough94 : 12034 Rough p
  rough94 = extend p 11905 128 rough93 refl

  rough95 : 12162 Rough p
  rough95 = extend p 12033 128 rough94 refl

  rough96 : 12290 Rough p
  rough96 = extend p 12161 128 rough95 refl

  rough97 : 12418 Rough p
  rough97 = extend p 12289 128 rough96 refl

  rough98 : 12546 Rough p
  rough98 = extend p 12417 128 rough97 refl

  rough99 : 12674 Rough p
  rough99 = extend p 12545 128 rough98 refl

  rough100 : 12802 Rough p
  rough100 = extend p 12673 128 rough99 refl

  rough101 : 12930 Rough p
  rough101 = extend p 12801 128 rough100 refl

  rough102 : 13058 Rough p
  rough102 = extend p 12929 128 rough101 refl

  rough103 : 13186 Rough p
  rough103 = extend p 13057 128 rough102 refl

  rough104 : 13314 Rough p
  rough104 = extend p 13185 128 rough103 refl

  rough105 : 13442 Rough p
  rough105 = extend p 13313 128 rough104 refl

  rough106 : 13570 Rough p
  rough106 = extend p 13441 128 rough105 refl

  rough107 : 13698 Rough p
  rough107 = extend p 13569 128 rough106 refl

  rough108 : 13826 Rough p
  rough108 = extend p 13697 128 rough107 refl

  rough109 : 13954 Rough p
  rough109 = extend p 13825 128 rough108 refl

  rough110 : 14082 Rough p
  rough110 = extend p 13953 128 rough109 refl

  rough111 : 14210 Rough p
  rough111 = extend p 14081 128 rough110 refl

  rough112 : 14338 Rough p
  rough112 = extend p 14209 128 rough111 refl

  rough113 : 14466 Rough p
  rough113 = extend p 14337 128 rough112 refl

  rough114 : 14594 Rough p
  rough114 = extend p 14465 128 rough113 refl

  rough115 : 14722 Rough p
  rough115 = extend p 14593 128 rough114 refl

  rough116 : 14850 Rough p
  rough116 = extend p 14721 128 rough115 refl

  rough117 : 14978 Rough p
  rough117 = extend p 14849 128 rough116 refl

  rough118 : 15106 Rough p
  rough118 = extend p 14977 128 rough117 refl

  rough119 : 15234 Rough p
  rough119 = extend p 15105 128 rough118 refl

  rough120 : 15362 Rough p
  rough120 = extend p 15233 128 rough119 refl

  rough121 : 15490 Rough p
  rough121 = extend p 15361 128 rough120 refl

  rough122 : 15618 Rough p
  rough122 = extend p 15489 128 rough121 refl

  rough123 : 15746 Rough p
  rough123 = extend p 15617 128 rough122 refl

  rough124 : 15874 Rough p
  rough124 = extend p 15745 128 rough123 refl

  rough125 : 16002 Rough p
  rough125 = extend p 15873 128 rough124 refl

  rough126 : 16130 Rough p
  rough126 = extend p 16001 128 rough125 refl

  rough127 : 16258 Rough p
  rough127 = extend p 16129 128 rough126 refl

  rough128 : 16386 Rough p
  rough128 = extend p 16257 128 rough127 refl

  rough129 : 16514 Rough p
  rough129 = extend p 16385 128 rough128 refl

  rough130 : 16642 Rough p
  rough130 = extend p 16513 128 rough129 refl

  rough131 : 16770 Rough p
  rough131 = extend p 16641 128 rough130 refl

  rough132 : 16898 Rough p
  rough132 = extend p 16769 128 rough131 refl

  rough133 : 17026 Rough p
  rough133 = extend p 16897 128 rough132 refl

  rough134 : 17154 Rough p
  rough134 = extend p 17025 128 rough133 refl

  rough135 : 17282 Rough p
  rough135 = extend p 17153 128 rough134 refl

  rough136 : 17410 Rough p
  rough136 = extend p 17281 128 rough135 refl

  rough137 : 17538 Rough p
  rough137 = extend p 17409 128 rough136 refl

  rough138 : 17666 Rough p
  rough138 = extend p 17537 128 rough137 refl

  rough139 : 17794 Rough p
  rough139 = extend p 17665 128 rough138 refl

  rough140 : 17922 Rough p
  rough140 = extend p 17793 128 rough139 refl

  rough141 : 18050 Rough p
  rough141 = extend p 17921 128 rough140 refl

  rough142 : 18178 Rough p
  rough142 = extend p 18049 128 rough141 refl

  rough143 : 18306 Rough p
  rough143 = extend p 18177 128 rough142 refl

  rough144 : 18434 Rough p
  rough144 = extend p 18305 128 rough143 refl

  rough145 : 18562 Rough p
  rough145 = extend p 18433 128 rough144 refl

  rough146 : 18690 Rough p
  rough146 = extend p 18561 128 rough145 refl

  rough147 : 18818 Rough p
  rough147 = extend p 18689 128 rough146 refl

  rough148 : 18946 Rough p
  rough148 = extend p 18817 128 rough147 refl

  rough149 : 19074 Rough p
  rough149 = extend p 18945 128 rough148 refl

  rough150 : 19202 Rough p
  rough150 = extend p 19073 128 rough149 refl

  rough151 : 19330 Rough p
  rough151 = extend p 19201 128 rough150 refl

  rough152 : 19458 Rough p
  rough152 = extend p 19329 128 rough151 refl

  rough153 : 19586 Rough p
  rough153 = extend p 19457 128 rough152 refl

  rough154 : 19714 Rough p
  rough154 = extend p 19585 128 rough153 refl

  rough155 : 19842 Rough p
  rough155 = extend p 19713 128 rough154 refl

  rough156 : 19970 Rough p
  rough156 = extend p 19841 128 rough155 refl

  rough157 : 20098 Rough p
  rough157 = extend p 19969 128 rough156 refl

  rough158 : 20226 Rough p
  rough158 = extend p 20097 128 rough157 refl

  rough159 : 20354 Rough p
  rough159 = extend p 20225 128 rough158 refl

  rough160 : 20482 Rough p
  rough160 = extend p 20353 128 rough159 refl

  rough161 : 20610 Rough p
  rough161 = extend p 20481 128 rough160 refl

  rough162 : 20738 Rough p
  rough162 = extend p 20609 128 rough161 refl

  rough163 : 20866 Rough p
  rough163 = extend p 20737 128 rough162 refl

  rough164 : 20994 Rough p
  rough164 = extend p 20865 128 rough163 refl

  rough165 : 21122 Rough p
  rough165 = extend p 20993 128 rough164 refl

  rough166 : 21250 Rough p
  rough166 = extend p 21121 128 rough165 refl

  rough167 : 21378 Rough p
  rough167 = extend p 21249 128 rough166 refl

  rough168 : 21506 Rough p
  rough168 = extend p 21377 128 rough167 refl

  rough169 : 21634 Rough p
  rough169 = extend p 21505 128 rough168 refl

  rough170 : 21762 Rough p
  rough170 = extend p 21633 128 rough169 refl

  rough171 : 21890 Rough p
  rough171 = extend p 21761 128 rough170 refl

  rough172 : 22018 Rough p
  rough172 = extend p 21889 128 rough171 refl

  rough173 : 22146 Rough p
  rough173 = extend p 22017 128 rough172 refl

  rough174 : 22274 Rough p
  rough174 = extend p 22145 128 rough173 refl

  rough175 : 22402 Rough p
  rough175 = extend p 22273 128 rough174 refl

  rough176 : 22530 Rough p
  rough176 = extend p 22401 128 rough175 refl

  rough177 : 22658 Rough p
  rough177 = extend p 22529 128 rough176 refl

  rough178 : 22786 Rough p
  rough178 = extend p 22657 128 rough177 refl

  rough179 : 22914 Rough p
  rough179 = extend p 22785 128 rough178 refl

  rough180 : 23042 Rough p
  rough180 = extend p 22913 128 rough179 refl

  rough181 : 23170 Rough p
  rough181 = extend p 23041 128 rough180 refl

  rough182 : 23298 Rough p
  rough182 = extend p 23169 128 rough181 refl

  rough183 : 23426 Rough p
  rough183 = extend p 23297 128 rough182 refl

  rough184 : 23554 Rough p
  rough184 = extend p 23425 128 rough183 refl

  rough185 : 23682 Rough p
  rough185 = extend p 23553 128 rough184 refl

  rough186 : 23810 Rough p
  rough186 = extend p 23681 128 rough185 refl

  rough187 : 23938 Rough p
  rough187 = extend p 23809 128 rough186 refl

  rough188 : 24066 Rough p
  rough188 = extend p 23937 128 rough187 refl

  rough189 : 24194 Rough p
  rough189 = extend p 24065 128 rough188 refl

  rough190 : 24322 Rough p
  rough190 = extend p 24193 128 rough189 refl

  rough191 : 24450 Rough p
  rough191 = extend p 24321 128 rough190 refl

  rough192 : 24578 Rough p
  rough192 = extend p 24449 128 rough191 refl

  rough193 : 24706 Rough p
  rough193 = extend p 24577 128 rough192 refl

  rough194 : 24834 Rough p
  rough194 = extend p 24705 128 rough193 refl

  rough195 : 24962 Rough p
  rough195 = extend p 24833 128 rough194 refl

  rough196 : 25090 Rough p
  rough196 = extend p 24961 128 rough195 refl

  rough197 : 25218 Rough p
  rough197 = extend p 25089 128 rough196 refl

  rough198 : 25346 Rough p
  rough198 = extend p 25217 128 rough197 refl

  rough199 : 25474 Rough p
  rough199 = extend p 25345 128 rough198 refl

  rough200 : 25602 Rough p
  rough200 = extend p 25473 128 rough199 refl

  rough201 : 25730 Rough p
  rough201 = extend p 25601 128 rough200 refl

  rough202 : 25858 Rough p
  rough202 = extend p 25729 128 rough201 refl

  rough203 : 25986 Rough p
  rough203 = extend p 25857 128 rough202 refl

  rough204 : 26114 Rough p
  rough204 = extend p 25985 128 rough203 refl

  rough205 : 26242 Rough p
  rough205 = extend p 26113 128 rough204 refl

  rough206 : 26370 Rough p
  rough206 = extend p 26241 128 rough205 refl

  rough207 : 26498 Rough p
  rough207 = extend p 26369 128 rough206 refl

  rough208 : 26626 Rough p
  rough208 = extend p 26497 128 rough207 refl

  rough209 : 26754 Rough p
  rough209 = extend p 26625 128 rough208 refl

  rough210 : 26882 Rough p
  rough210 = extend p 26753 128 rough209 refl

  rough211 : 27010 Rough p
  rough211 = extend p 26881 128 rough210 refl

  rough212 : 27138 Rough p
  rough212 = extend p 27009 128 rough211 refl

  rough213 : 27266 Rough p
  rough213 = extend p 27137 128 rough212 refl

  rough214 : 27394 Rough p
  rough214 = extend p 27265 128 rough213 refl

  rough215 : 27522 Rough p
  rough215 = extend p 27393 128 rough214 refl

  rough216 : 27650 Rough p
  rough216 = extend p 27521 128 rough215 refl

  rough217 : 27778 Rough p
  rough217 = extend p 27649 128 rough216 refl

  rough218 : 27906 Rough p
  rough218 = extend p 27777 128 rough217 refl

  rough219 : 28034 Rough p
  rough219 = extend p 27905 128 rough218 refl

  rough220 : 28162 Rough p
  rough220 = extend p 28033 128 rough219 refl

  rough221 : 28290 Rough p
  rough221 = extend p 28161 128 rough220 refl

  rough222 : 28418 Rough p
  rough222 = extend p 28289 128 rough221 refl

  rough223 : 28546 Rough p
  rough223 = extend p 28417 128 rough222 refl

  rough224 : 28674 Rough p
  rough224 = extend p 28545 128 rough223 refl

  rough225 : 28802 Rough p
  rough225 = extend p 28673 128 rough224 refl

  rough226 : 28930 Rough p
  rough226 = extend p 28801 128 rough225 refl

  rough227 : 29058 Rough p
  rough227 = extend p 28929 128 rough226 refl

  rough228 : 29186 Rough p
  rough228 = extend p 29057 128 rough227 refl

  rough229 : 29314 Rough p
  rough229 = extend p 29185 128 rough228 refl

  rough230 : 29442 Rough p
  rough230 = extend p 29313 128 rough229 refl

  rough231 : 29570 Rough p
  rough231 = extend p 29441 128 rough230 refl

  rough232 : 29698 Rough p
  rough232 = extend p 29569 128 rough231 refl

  rough233 : 29826 Rough p
  rough233 = extend p 29697 128 rough232 refl

  rough234 : 29954 Rough p
  rough234 = extend p 29825 128 rough233 refl

  rough235 : 30082 Rough p
  rough235 = extend p 29953 128 rough234 refl

  rough236 : 30210 Rough p
  rough236 = extend p 30081 128 rough235 refl

  rough237 : 30338 Rough p
  rough237 = extend p 30209 128 rough236 refl

  rough238 : 30466 Rough p
  rough238 = extend p 30337 128 rough237 refl

  rough239 : 30594 Rough p
  rough239 = extend p 30465 128 rough238 refl

  rough240 : 30722 Rough p
  rough240 = extend p 30593 128 rough239 refl

  rough241 : 30850 Rough p
  rough241 = extend p 30721 128 rough240 refl

  rough242 : 30978 Rough p
  rough242 = extend p 30849 128 rough241 refl

  rough243 : 31106 Rough p
  rough243 = extend p 30977 128 rough242 refl

  rough244 : 31234 Rough p
  rough244 = extend p 31105 128 rough243 refl

  rough245 : 31362 Rough p
  rough245 = extend p 31233 128 rough244 refl

  rough246 : 31490 Rough p
  rough246 = extend p 31361 128 rough245 refl

  rough247 : 31596 Rough p
  rough247 = extend p 31489 106 rough246 refl

  prime : Prime p
  prime = rough∧square>⇒prime rough247 (from-yes (p <? (31596 * 31596)))

  module R = F.Field 998244351 prime
  open R

  root1 : Residue
  root1 = decode 998244352

  generator1 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 1) ≡ root1
  generator1 = certPow (decode 3) (decode 998244352) 499122176 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half1 : NTT.pow root1 (NTT.D 0) ≡ decode 998244352
  half1 = certPow (decode 998244352) (decode 998244352) 1 (true ∷ []) refl refl

  stage1 : Stage 1
  stage1 = record
    { root = root1
    ; inverse = decode 998244352
    ; normalizer = decode 499122177
    ; rootOrder = NTT.double (certPow (decode 998244352) (decode 1) 2 (false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half1) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 1 (decode 499122177) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root2 : Residue
  root2 = decode 911660635

  generator2 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 2) ≡ root2
  generator2 = certPow (decode 3) (decode 911660635) 249561088 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half2 : NTT.pow root2 (NTT.D 1) ≡ decode 998244352
  half2 = certPow (decode 911660635) (decode 998244352) 2 (false ∷ true ∷ []) refl refl

  stage2 : Stage 2
  stage2 = record
    { root = root2
    ; inverse = decode 86583718
    ; normalizer = decode 748683265
    ; rootOrder = NTT.double (certPow (decode 911660635) (decode 1) 4 (false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half2) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 2 (decode 748683265) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root3 : Residue
  root3 = decode 372528824

  generator3 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 3) ≡ root3
  generator3 = certPow (decode 3) (decode 372528824) 124780544 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half3 : NTT.pow root3 (NTT.D 2) ≡ decode 998244352
  half3 = certPow (decode 372528824) (decode 998244352) 4 (false ∷ false ∷ true ∷ []) refl refl

  stage3 : Stage 3
  stage3 = record
    { root = root3
    ; inverse = decode 509520358
    ; normalizer = decode 873463809
    ; rootOrder = NTT.double (certPow (decode 372528824) (decode 1) 8 (false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half3) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 3 (decode 873463809) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root4 : Residue
  root4 = decode 929031873

  generator4 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 4) ≡ root4
  generator4 = certPow (decode 3) (decode 929031873) 62390272 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half4 : NTT.pow root4 (NTT.D 3) ≡ decode 998244352
  half4 = certPow (decode 929031873) (decode 998244352) 8 (false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage4 : Stage 4
  stage4 = record
    { root = root4
    ; inverse = decode 337190230
    ; normalizer = decode 935854081
    ; rootOrder = NTT.double (certPow (decode 929031873) (decode 1) 16 (false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half4) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 4 (decode 935854081) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root5 : Residue
  root5 = decode 452798380

  generator5 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 5) ≡ root5
  generator5 = certPow (decode 3) (decode 452798380) 31195136 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half5 : NTT.pow root5 (NTT.D 4) ≡ decode 998244352
  half5 = certPow (decode 452798380) (decode 998244352) 16 (false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage5 : Stage 5
  stage5 = record
    { root = root5
    ; inverse = decode 87557064
    ; normalizer = decode 967049217
    ; rootOrder = NTT.double (certPow (decode 452798380) (decode 1) 32 (false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half5) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 5 (decode 967049217) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root6 : Residue
  root6 = decode 922799308

  generator6 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 6) ≡ root6
  generator6 = certPow (decode 3) (decode 922799308) 15597568 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half6 : NTT.pow root6 (NTT.D 5) ≡ decode 998244352
  half6 = certPow (decode 922799308) (decode 998244352) 32 (false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage6 : Stage 6
  stage6 = record
    { root = root6
    ; inverse = decode 609441965
    ; normalizer = decode 982646785
    ; rootOrder = NTT.double (certPow (decode 922799308) (decode 1) 64 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half6) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 6 (decode 982646785) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root7 : Residue
  root7 = decode 781712469

  generator7 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 7) ≡ root7
  generator7 = certPow (decode 3) (decode 781712469) 7798784 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half7 : NTT.pow root7 (NTT.D 6) ≡ decode 998244352
  half7 = certPow (decode 781712469) (decode 998244352) 64 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage7 : Stage 7
  stage7 = record
    { root = root7
    ; inverse = decode 135236158
    ; normalizer = decode 990445569
    ; rootOrder = NTT.double (certPow (decode 781712469) (decode 1) 128 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half7) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 7 (decode 990445569) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root8 : Residue
  root8 = decode 476477967

  generator8 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 8) ≡ root8
  generator8 = certPow (decode 3) (decode 476477967) 3899392 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half8 : NTT.pow root8 (NTT.D 7) ≡ decode 998244352
  half8 = certPow (decode 476477967) (decode 998244352) 128 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage8 : Stage 8
  stage8 = record
    { root = root8
    ; inverse = decode 304459705
    ; normalizer = decode 994344961
    ; rootOrder = NTT.double (certPow (decode 476477967) (decode 1) 256 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half8) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 8 (decode 994344961) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root9 : Residue
  root9 = decode 166035806

  generator9 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 9) ≡ root9
  generator9 = certPow (decode 3) (decode 166035806) 1949696 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half9 : NTT.pow root9 (NTT.D 8) ≡ decode 998244352
  half9 = certPow (decode 166035806) (decode 998244352) 256 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage9 : Stage 9
  stage9 = record
    { root = root9
    ; inverse = decode 685443576
    ; normalizer = decode 996294657
    ; rootOrder = NTT.double (certPow (decode 166035806) (decode 1) 512 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half9) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 9 (decode 996294657) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root10 : Residue
  root10 = decode 258648936

  generator10 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 10) ≡ root10
  generator10 = certPow (decode 3) (decode 258648936) 974848 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half10 : NTT.pow root10 (NTT.D 9) ≡ decode 998244352
  half10 = certPow (decode 258648936) (decode 998244352) 512 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage10 : Stage 10
  stage10 = record
    { root = root10
    ; inverse = decode 381598368
    ; normalizer = decode 997269505
    ; rootOrder = NTT.double (certPow (decode 258648936) (decode 1) 1024 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half10) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 10 (decode 997269505) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root11 : Residue
  root11 = decode 584193783

  generator11 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 11) ≡ root11
  generator11 = certPow (decode 3) (decode 584193783) 487424 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half11 : NTT.pow root11 (NTT.D 10) ≡ decode 998244352
  half11 = certPow (decode 584193783) (decode 998244352) 1024 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage11 : Stage 11
  stage11 = record
    { root = root11
    ; inverse = decode 335559352
    ; normalizer = decode 997756929
    ; rootOrder = NTT.double (certPow (decode 584193783) (decode 1) 2048 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half11) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 11 (decode 997756929) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root12 : Residue
  root12 = decode 63912897

  generator12 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 12) ≡ root12
  generator12 = certPow (decode 3) (decode 63912897) 243712 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half12 : NTT.pow root12 (NTT.D 11) ≡ decode 998244352
  half12 = certPow (decode 63912897) (decode 998244352) 2048 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage12 : Stage 12
  stage12 = record
    { root = root12
    ; inverse = decode 129292727
    ; normalizer = decode 998000641
    ; rootOrder = NTT.double (certPow (decode 63912897) (decode 1) 4096 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half12) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 12 (decode 998000641) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root13 : Residue
  root13 = decode 350007156

  generator13 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 13) ≡ root13
  generator13 = certPow (decode 3) (decode 350007156) 121856 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half13 : NTT.pow root13 (NTT.D 12) ≡ decode 998244352
  half13 = certPow (decode 350007156) (decode 998244352) 4096 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage13 : Stage 13
  stage13 = record
    { root = root13
    ; inverse = decode 358024708
    ; normalizer = decode 998122497
    ; rootOrder = NTT.double (certPow (decode 350007156) (decode 1) 8192 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half13) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 13 (decode 998122497) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root14 : Residue
  root14 = decode 666702199

  generator14 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 14) ≡ root14
  generator14 = certPow (decode 3) (decode 666702199) 60928 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half14 : NTT.pow root14 (NTT.D 13) ≡ decode 998244352
  half14 = certPow (decode 666702199) (decode 998244352) 8192 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage14 : Stage 14
  stage14 = record
    { root = root14
    ; inverse = decode 814576206
    ; normalizer = decode 998183425
    ; rootOrder = NTT.double (certPow (decode 666702199) (decode 1) 16384 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half14) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 14 (decode 998183425) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root15 : Residue
  root15 = decode 968855178

  generator15 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 15) ≡ root15
  generator15 = certPow (decode 3) (decode 968855178) 30464 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half15 : NTT.pow root15 (NTT.D 14) ≡ decode 998244352
  half15 = certPow (decode 968855178) (decode 998244352) 16384 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage15 : Stage 15
  stage15 = record
    { root = root15
    ; inverse = decode 708402881
    ; normalizer = decode 998213889
    ; rootOrder = NTT.double (certPow (decode 968855178) (decode 1) 32768 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half15) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 15 (decode 998213889) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root16 : Residue
  root16 = decode 629671588

  generator16 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 16) ≡ root16
  generator16 = certPow (decode 3) (decode 629671588) 15232 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half16 : NTT.pow root16 (NTT.D 15) ≡ decode 998244352
  half16 = certPow (decode 629671588) (decode 998244352) 32768 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage16 : Stage 16
  stage16 = record
    { root = root16
    ; inverse = decode 283043518
    ; normalizer = decode 998229121
    ; rootOrder = NTT.double (certPow (decode 629671588) (decode 1) 65536 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half16) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 16 (decode 998229121) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root17 : Residue
  root17 = decode 24514907

  generator17 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 17) ≡ root17
  generator17 = certPow (decode 3) (decode 24514907) 7616 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half17 : NTT.pow root17 (NTT.D 16) ≡ decode 998244352
  half17 = certPow (decode 24514907) (decode 998244352) 65536 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage17 : Stage 17
  stage17 = record
    { root = root17
    ; inverse = decode 3707709
    ; normalizer = decode 998236737
    ; rootOrder = NTT.double (certPow (decode 24514907) (decode 1) 131072 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half17) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 17 (decode 998236737) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root18 : Residue
  root18 = decode 996173970

  generator18 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 18) ≡ root18
  generator18 = certPow (decode 3) (decode 996173970) 3808 (false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half18 : NTT.pow root18 (NTT.D 17) ≡ decode 998244352
  half18 = certPow (decode 996173970) (decode 998244352) 131072 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage18 : Stage 18
  stage18 = record
    { root = root18
    ; inverse = decode 121392023
    ; normalizer = decode 998240545
    ; rootOrder = NTT.double (certPow (decode 996173970) (decode 1) 262144 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half18) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 18 (decode 998240545) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root19 : Residue
  root19 = decode 363395222

  generator19 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 19) ≡ root19
  generator19 = certPow (decode 3) (decode 363395222) 1904 (false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half19 : NTT.pow root19 (NTT.D 18) ≡ decode 998244352
  half19 = certPow (decode 363395222) (decode 998244352) 262144 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage19 : Stage 19
  stage19 = record
    { root = root19
    ; inverse = decode 704923114
    ; normalizer = decode 998242449
    ; rootOrder = NTT.double (certPow (decode 363395222) (decode 1) 524288 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half19) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 19 (decode 998242449) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root20 : Residue
  root20 = decode 565042129

  generator20 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 20) ≡ root20
  generator20 = certPow (decode 3) (decode 565042129) 952 (false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half20 : NTT.pow root20 (NTT.D 19) ≡ decode 998244352
  half20 = certPow (decode 565042129) (decode 998244352) 524288 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage20 : Stage 20
  stage20 = record
    { root = root20
    ; inverse = decode 950391366
    ; normalizer = decode 998243401
    ; rootOrder = NTT.double (certPow (decode 565042129) (decode 1) 1048576 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half20) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 20 (decode 998243401) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()

  root21 : Residue
  root21 = decode 733596141

  generator21 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 21) ≡ root21
  generator21 = certPow (decode 3) (decode 733596141) 476 (false ∷ false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half21 : NTT.pow root21 (NTT.D 20) ≡ decode 998244352
  half21 = certPow (decode 733596141) (decode 998244352) 1048576 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage21 : Stage 21
  stage21 = record
    { root = root21
    ; inverse = decode 428961804
    ; normalizer = decode 998243877
    ; rootOrder = NTT.double (certPow (decode 733596141) (decode 1) 2097152 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half21) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 21 (decode 998243877) refl
    }
    where
    different : raw (decode 998244352) ≡ raw oneR → ⊥
    different ()


  -- Concrete atlas stage roots are the squares of the next larger roots.
  squareStage2 : mulR root2 root2 ≡ root1
  squareStage2 = ext refl

  squareInverse2 : mulR (inverse stage2) (inverse stage2) ≡ inverse stage1
  squareInverse2 = ext refl

  squareStage3 : mulR root3 root3 ≡ root2
  squareStage3 = ext refl

  squareInverse3 : mulR (inverse stage3) (inverse stage3) ≡ inverse stage2
  squareInverse3 = ext refl

  squareStage4 : mulR root4 root4 ≡ root3
  squareStage4 = ext refl

  squareInverse4 : mulR (inverse stage4) (inverse stage4) ≡ inverse stage3
  squareInverse4 = ext refl

  squareStage5 : mulR root5 root5 ≡ root4
  squareStage5 = ext refl

  squareInverse5 : mulR (inverse stage5) (inverse stage5) ≡ inverse stage4
  squareInverse5 = ext refl

  squareStage6 : mulR root6 root6 ≡ root5
  squareStage6 = ext refl

  squareInverse6 : mulR (inverse stage6) (inverse stage6) ≡ inverse stage5
  squareInverse6 = ext refl

  squareStage7 : mulR root7 root7 ≡ root6
  squareStage7 = ext refl

  squareInverse7 : mulR (inverse stage7) (inverse stage7) ≡ inverse stage6
  squareInverse7 = ext refl

  squareStage8 : mulR root8 root8 ≡ root7
  squareStage8 = ext refl

  squareInverse8 : mulR (inverse stage8) (inverse stage8) ≡ inverse stage7
  squareInverse8 = ext refl

  squareStage9 : mulR root9 root9 ≡ root8
  squareStage9 = ext refl

  squareInverse9 : mulR (inverse stage9) (inverse stage9) ≡ inverse stage8
  squareInverse9 = ext refl

  squareStage10 : mulR root10 root10 ≡ root9
  squareStage10 = ext refl

  squareInverse10 : mulR (inverse stage10) (inverse stage10) ≡ inverse stage9
  squareInverse10 = ext refl

  squareStage11 : mulR root11 root11 ≡ root10
  squareStage11 = ext refl

  squareInverse11 : mulR (inverse stage11) (inverse stage11) ≡ inverse stage10
  squareInverse11 = ext refl

  squareStage12 : mulR root12 root12 ≡ root11
  squareStage12 = ext refl

  squareInverse12 : mulR (inverse stage12) (inverse stage12) ≡ inverse stage11
  squareInverse12 = ext refl

  squareStage13 : mulR root13 root13 ≡ root12
  squareStage13 = ext refl

  squareInverse13 : mulR (inverse stage13) (inverse stage13) ≡ inverse stage12
  squareInverse13 = ext refl

  squareStage14 : mulR root14 root14 ≡ root13
  squareStage14 = ext refl

  squareInverse14 : mulR (inverse stage14) (inverse stage14) ≡ inverse stage13
  squareInverse14 = ext refl

  squareStage15 : mulR root15 root15 ≡ root14
  squareStage15 = ext refl

  squareInverse15 : mulR (inverse stage15) (inverse stage15) ≡ inverse stage14
  squareInverse15 = ext refl

  squareStage16 : mulR root16 root16 ≡ root15
  squareStage16 = ext refl

  squareInverse16 : mulR (inverse stage16) (inverse stage16) ≡ inverse stage15
  squareInverse16 = ext refl

  squareStage17 : mulR root17 root17 ≡ root16
  squareStage17 = ext refl

  squareInverse17 : mulR (inverse stage17) (inverse stage17) ≡ inverse stage16
  squareInverse17 = ext refl

  squareStage18 : mulR root18 root18 ≡ root17
  squareStage18 = ext refl

  squareInverse18 : mulR (inverse stage18) (inverse stage18) ≡ inverse stage17
  squareInverse18 = ext refl

  squareStage19 : mulR root19 root19 ≡ root18
  squareStage19 = ext refl

  squareInverse19 : mulR (inverse stage19) (inverse stage19) ≡ inverse stage18
  squareInverse19 = ext refl

  squareStage20 : mulR root20 root20 ≡ root19
  squareStage20 = ext refl

  squareInverse20 : mulR (inverse stage20) (inverse stage20) ≡ inverse stage19
  squareInverse20 = ext refl

  squareStage21 : mulR root21 root21 ≡ root20
  squareStage21 = ext refl

  squareInverse21 : mulR (inverse stage21) (inverse stage21) ≡ inverse stage20
  squareInverse21 = ext refl

  halfActs1 : (a : Residue) → mulR (NTT.pow root1 (NTT.D 0)) a ≡ neg a
  halfActs1 a = trans (cong (λ x → mulR x a) half1)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs2 : (a : Residue) → mulR (NTT.pow root2 (NTT.D 1)) a ≡ neg a
  halfActs2 a = trans (cong (λ x → mulR x a) half2)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs3 : (a : Residue) → mulR (NTT.pow root3 (NTT.D 2)) a ≡ neg a
  halfActs3 a = trans (cong (λ x → mulR x a) half3)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs4 : (a : Residue) → mulR (NTT.pow root4 (NTT.D 3)) a ≡ neg a
  halfActs4 a = trans (cong (λ x → mulR x a) half4)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs5 : (a : Residue) → mulR (NTT.pow root5 (NTT.D 4)) a ≡ neg a
  halfActs5 a = trans (cong (λ x → mulR x a) half5)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs6 : (a : Residue) → mulR (NTT.pow root6 (NTT.D 5)) a ≡ neg a
  halfActs6 a = trans (cong (λ x → mulR x a) half6)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs7 : (a : Residue) → mulR (NTT.pow root7 (NTT.D 6)) a ≡ neg a
  halfActs7 a = trans (cong (λ x → mulR x a) half7)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs8 : (a : Residue) → mulR (NTT.pow root8 (NTT.D 7)) a ≡ neg a
  halfActs8 a = trans (cong (λ x → mulR x a) half8)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs9 : (a : Residue) → mulR (NTT.pow root9 (NTT.D 8)) a ≡ neg a
  halfActs9 a = trans (cong (λ x → mulR x a) half9)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs10 : (a : Residue) → mulR (NTT.pow root10 (NTT.D 9)) a ≡ neg a
  halfActs10 a = trans (cong (λ x → mulR x a) half10)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs11 : (a : Residue) → mulR (NTT.pow root11 (NTT.D 10)) a ≡ neg a
  halfActs11 a = trans (cong (λ x → mulR x a) half11)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs12 : (a : Residue) → mulR (NTT.pow root12 (NTT.D 11)) a ≡ neg a
  halfActs12 a = trans (cong (λ x → mulR x a) half12)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs13 : (a : Residue) → mulR (NTT.pow root13 (NTT.D 12)) a ≡ neg a
  halfActs13 a = trans (cong (λ x → mulR x a) half13)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs14 : (a : Residue) → mulR (NTT.pow root14 (NTT.D 13)) a ≡ neg a
  halfActs14 a = trans (cong (λ x → mulR x a) half14)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs15 : (a : Residue) → mulR (NTT.pow root15 (NTT.D 14)) a ≡ neg a
  halfActs15 a = trans (cong (λ x → mulR x a) half15)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs16 : (a : Residue) → mulR (NTT.pow root16 (NTT.D 15)) a ≡ neg a
  halfActs16 a = trans (cong (λ x → mulR x a) half16)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs17 : (a : Residue) → mulR (NTT.pow root17 (NTT.D 16)) a ≡ neg a
  halfActs17 a = trans (cong (λ x → mulR x a) half17)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs18 : (a : Residue) → mulR (NTT.pow root18 (NTT.D 17)) a ≡ neg a
  halfActs18 a = trans (cong (λ x → mulR x a) half18)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs19 : (a : Residue) → mulR (NTT.pow root19 (NTT.D 18)) a ≡ neg a
  halfActs19 a = trans (cong (λ x → mulR x a) half19)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs20 : (a : Residue) → mulR (NTT.pow root20 (NTT.D 19)) a ≡ neg a
  halfActs20 a = trans (cong (λ x → mulR x a) half20)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  halfActs21 : (a : Residue) → mulR (NTT.pow root21 (NTT.D 20)) a ≡ neg a
  halfActs21 a = trans (cong (λ x → mulR x a) half21)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 998244352 ≡ neg oneR
    minusOne = ext refl

  stageFor : (b : Nat) → Maybe (Stage b)
  stageFor 1 = just stage1
  stageFor 2 = just stage2
  stageFor 3 = just stage3
  stageFor 4 = just stage4
  stageFor 5 = just stage5
  stageFor 6 = just stage6
  stageFor 7 = just stage7
  stageFor 8 = just stage8
  stageFor 9 = just stage9
  stageFor 10 = just stage10
  stageFor 11 = just stage11
  stageFor 12 = just stage12
  stageFor 13 = just stage13
  stageFor 14 = just stage14
  stageFor 15 = just stage15
  stageFor 16 = just stage16
  stageFor 17 = just stage17
  stageFor 18 = just stage18
  stageFor 19 = just stage19
  stageFor 20 = just stage20
  stageFor 21 = just stage21
  stageFor _ = nothing

module Lane1 where
  p : Nat
  p = 1004535809

  rough0 : 2 Rough p
  rough0 = 2-rough

  rough1 : 130 Rough p
  rough1 = extend p 1 128 rough0 refl

  rough2 : 258 Rough p
  rough2 = extend p 129 128 rough1 refl

  rough3 : 386 Rough p
  rough3 = extend p 257 128 rough2 refl

  rough4 : 514 Rough p
  rough4 = extend p 385 128 rough3 refl

  rough5 : 642 Rough p
  rough5 = extend p 513 128 rough4 refl

  rough6 : 770 Rough p
  rough6 = extend p 641 128 rough5 refl

  rough7 : 898 Rough p
  rough7 = extend p 769 128 rough6 refl

  rough8 : 1026 Rough p
  rough8 = extend p 897 128 rough7 refl

  rough9 : 1154 Rough p
  rough9 = extend p 1025 128 rough8 refl

  rough10 : 1282 Rough p
  rough10 = extend p 1153 128 rough9 refl

  rough11 : 1410 Rough p
  rough11 = extend p 1281 128 rough10 refl

  rough12 : 1538 Rough p
  rough12 = extend p 1409 128 rough11 refl

  rough13 : 1666 Rough p
  rough13 = extend p 1537 128 rough12 refl

  rough14 : 1794 Rough p
  rough14 = extend p 1665 128 rough13 refl

  rough15 : 1922 Rough p
  rough15 = extend p 1793 128 rough14 refl

  rough16 : 2050 Rough p
  rough16 = extend p 1921 128 rough15 refl

  rough17 : 2178 Rough p
  rough17 = extend p 2049 128 rough16 refl

  rough18 : 2306 Rough p
  rough18 = extend p 2177 128 rough17 refl

  rough19 : 2434 Rough p
  rough19 = extend p 2305 128 rough18 refl

  rough20 : 2562 Rough p
  rough20 = extend p 2433 128 rough19 refl

  rough21 : 2690 Rough p
  rough21 = extend p 2561 128 rough20 refl

  rough22 : 2818 Rough p
  rough22 = extend p 2689 128 rough21 refl

  rough23 : 2946 Rough p
  rough23 = extend p 2817 128 rough22 refl

  rough24 : 3074 Rough p
  rough24 = extend p 2945 128 rough23 refl

  rough25 : 3202 Rough p
  rough25 = extend p 3073 128 rough24 refl

  rough26 : 3330 Rough p
  rough26 = extend p 3201 128 rough25 refl

  rough27 : 3458 Rough p
  rough27 = extend p 3329 128 rough26 refl

  rough28 : 3586 Rough p
  rough28 = extend p 3457 128 rough27 refl

  rough29 : 3714 Rough p
  rough29 = extend p 3585 128 rough28 refl

  rough30 : 3842 Rough p
  rough30 = extend p 3713 128 rough29 refl

  rough31 : 3970 Rough p
  rough31 = extend p 3841 128 rough30 refl

  rough32 : 4098 Rough p
  rough32 = extend p 3969 128 rough31 refl

  rough33 : 4226 Rough p
  rough33 = extend p 4097 128 rough32 refl

  rough34 : 4354 Rough p
  rough34 = extend p 4225 128 rough33 refl

  rough35 : 4482 Rough p
  rough35 = extend p 4353 128 rough34 refl

  rough36 : 4610 Rough p
  rough36 = extend p 4481 128 rough35 refl

  rough37 : 4738 Rough p
  rough37 = extend p 4609 128 rough36 refl

  rough38 : 4866 Rough p
  rough38 = extend p 4737 128 rough37 refl

  rough39 : 4994 Rough p
  rough39 = extend p 4865 128 rough38 refl

  rough40 : 5122 Rough p
  rough40 = extend p 4993 128 rough39 refl

  rough41 : 5250 Rough p
  rough41 = extend p 5121 128 rough40 refl

  rough42 : 5378 Rough p
  rough42 = extend p 5249 128 rough41 refl

  rough43 : 5506 Rough p
  rough43 = extend p 5377 128 rough42 refl

  rough44 : 5634 Rough p
  rough44 = extend p 5505 128 rough43 refl

  rough45 : 5762 Rough p
  rough45 = extend p 5633 128 rough44 refl

  rough46 : 5890 Rough p
  rough46 = extend p 5761 128 rough45 refl

  rough47 : 6018 Rough p
  rough47 = extend p 5889 128 rough46 refl

  rough48 : 6146 Rough p
  rough48 = extend p 6017 128 rough47 refl

  rough49 : 6274 Rough p
  rough49 = extend p 6145 128 rough48 refl

  rough50 : 6402 Rough p
  rough50 = extend p 6273 128 rough49 refl

  rough51 : 6530 Rough p
  rough51 = extend p 6401 128 rough50 refl

  rough52 : 6658 Rough p
  rough52 = extend p 6529 128 rough51 refl

  rough53 : 6786 Rough p
  rough53 = extend p 6657 128 rough52 refl

  rough54 : 6914 Rough p
  rough54 = extend p 6785 128 rough53 refl

  rough55 : 7042 Rough p
  rough55 = extend p 6913 128 rough54 refl

  rough56 : 7170 Rough p
  rough56 = extend p 7041 128 rough55 refl

  rough57 : 7298 Rough p
  rough57 = extend p 7169 128 rough56 refl

  rough58 : 7426 Rough p
  rough58 = extend p 7297 128 rough57 refl

  rough59 : 7554 Rough p
  rough59 = extend p 7425 128 rough58 refl

  rough60 : 7682 Rough p
  rough60 = extend p 7553 128 rough59 refl

  rough61 : 7810 Rough p
  rough61 = extend p 7681 128 rough60 refl

  rough62 : 7938 Rough p
  rough62 = extend p 7809 128 rough61 refl

  rough63 : 8066 Rough p
  rough63 = extend p 7937 128 rough62 refl

  rough64 : 8194 Rough p
  rough64 = extend p 8065 128 rough63 refl

  rough65 : 8322 Rough p
  rough65 = extend p 8193 128 rough64 refl

  rough66 : 8450 Rough p
  rough66 = extend p 8321 128 rough65 refl

  rough67 : 8578 Rough p
  rough67 = extend p 8449 128 rough66 refl

  rough68 : 8706 Rough p
  rough68 = extend p 8577 128 rough67 refl

  rough69 : 8834 Rough p
  rough69 = extend p 8705 128 rough68 refl

  rough70 : 8962 Rough p
  rough70 = extend p 8833 128 rough69 refl

  rough71 : 9090 Rough p
  rough71 = extend p 8961 128 rough70 refl

  rough72 : 9218 Rough p
  rough72 = extend p 9089 128 rough71 refl

  rough73 : 9346 Rough p
  rough73 = extend p 9217 128 rough72 refl

  rough74 : 9474 Rough p
  rough74 = extend p 9345 128 rough73 refl

  rough75 : 9602 Rough p
  rough75 = extend p 9473 128 rough74 refl

  rough76 : 9730 Rough p
  rough76 = extend p 9601 128 rough75 refl

  rough77 : 9858 Rough p
  rough77 = extend p 9729 128 rough76 refl

  rough78 : 9986 Rough p
  rough78 = extend p 9857 128 rough77 refl

  rough79 : 10114 Rough p
  rough79 = extend p 9985 128 rough78 refl

  rough80 : 10242 Rough p
  rough80 = extend p 10113 128 rough79 refl

  rough81 : 10370 Rough p
  rough81 = extend p 10241 128 rough80 refl

  rough82 : 10498 Rough p
  rough82 = extend p 10369 128 rough81 refl

  rough83 : 10626 Rough p
  rough83 = extend p 10497 128 rough82 refl

  rough84 : 10754 Rough p
  rough84 = extend p 10625 128 rough83 refl

  rough85 : 10882 Rough p
  rough85 = extend p 10753 128 rough84 refl

  rough86 : 11010 Rough p
  rough86 = extend p 10881 128 rough85 refl

  rough87 : 11138 Rough p
  rough87 = extend p 11009 128 rough86 refl

  rough88 : 11266 Rough p
  rough88 = extend p 11137 128 rough87 refl

  rough89 : 11394 Rough p
  rough89 = extend p 11265 128 rough88 refl

  rough90 : 11522 Rough p
  rough90 = extend p 11393 128 rough89 refl

  rough91 : 11650 Rough p
  rough91 = extend p 11521 128 rough90 refl

  rough92 : 11778 Rough p
  rough92 = extend p 11649 128 rough91 refl

  rough93 : 11906 Rough p
  rough93 = extend p 11777 128 rough92 refl

  rough94 : 12034 Rough p
  rough94 = extend p 11905 128 rough93 refl

  rough95 : 12162 Rough p
  rough95 = extend p 12033 128 rough94 refl

  rough96 : 12290 Rough p
  rough96 = extend p 12161 128 rough95 refl

  rough97 : 12418 Rough p
  rough97 = extend p 12289 128 rough96 refl

  rough98 : 12546 Rough p
  rough98 = extend p 12417 128 rough97 refl

  rough99 : 12674 Rough p
  rough99 = extend p 12545 128 rough98 refl

  rough100 : 12802 Rough p
  rough100 = extend p 12673 128 rough99 refl

  rough101 : 12930 Rough p
  rough101 = extend p 12801 128 rough100 refl

  rough102 : 13058 Rough p
  rough102 = extend p 12929 128 rough101 refl

  rough103 : 13186 Rough p
  rough103 = extend p 13057 128 rough102 refl

  rough104 : 13314 Rough p
  rough104 = extend p 13185 128 rough103 refl

  rough105 : 13442 Rough p
  rough105 = extend p 13313 128 rough104 refl

  rough106 : 13570 Rough p
  rough106 = extend p 13441 128 rough105 refl

  rough107 : 13698 Rough p
  rough107 = extend p 13569 128 rough106 refl

  rough108 : 13826 Rough p
  rough108 = extend p 13697 128 rough107 refl

  rough109 : 13954 Rough p
  rough109 = extend p 13825 128 rough108 refl

  rough110 : 14082 Rough p
  rough110 = extend p 13953 128 rough109 refl

  rough111 : 14210 Rough p
  rough111 = extend p 14081 128 rough110 refl

  rough112 : 14338 Rough p
  rough112 = extend p 14209 128 rough111 refl

  rough113 : 14466 Rough p
  rough113 = extend p 14337 128 rough112 refl

  rough114 : 14594 Rough p
  rough114 = extend p 14465 128 rough113 refl

  rough115 : 14722 Rough p
  rough115 = extend p 14593 128 rough114 refl

  rough116 : 14850 Rough p
  rough116 = extend p 14721 128 rough115 refl

  rough117 : 14978 Rough p
  rough117 = extend p 14849 128 rough116 refl

  rough118 : 15106 Rough p
  rough118 = extend p 14977 128 rough117 refl

  rough119 : 15234 Rough p
  rough119 = extend p 15105 128 rough118 refl

  rough120 : 15362 Rough p
  rough120 = extend p 15233 128 rough119 refl

  rough121 : 15490 Rough p
  rough121 = extend p 15361 128 rough120 refl

  rough122 : 15618 Rough p
  rough122 = extend p 15489 128 rough121 refl

  rough123 : 15746 Rough p
  rough123 = extend p 15617 128 rough122 refl

  rough124 : 15874 Rough p
  rough124 = extend p 15745 128 rough123 refl

  rough125 : 16002 Rough p
  rough125 = extend p 15873 128 rough124 refl

  rough126 : 16130 Rough p
  rough126 = extend p 16001 128 rough125 refl

  rough127 : 16258 Rough p
  rough127 = extend p 16129 128 rough126 refl

  rough128 : 16386 Rough p
  rough128 = extend p 16257 128 rough127 refl

  rough129 : 16514 Rough p
  rough129 = extend p 16385 128 rough128 refl

  rough130 : 16642 Rough p
  rough130 = extend p 16513 128 rough129 refl

  rough131 : 16770 Rough p
  rough131 = extend p 16641 128 rough130 refl

  rough132 : 16898 Rough p
  rough132 = extend p 16769 128 rough131 refl

  rough133 : 17026 Rough p
  rough133 = extend p 16897 128 rough132 refl

  rough134 : 17154 Rough p
  rough134 = extend p 17025 128 rough133 refl

  rough135 : 17282 Rough p
  rough135 = extend p 17153 128 rough134 refl

  rough136 : 17410 Rough p
  rough136 = extend p 17281 128 rough135 refl

  rough137 : 17538 Rough p
  rough137 = extend p 17409 128 rough136 refl

  rough138 : 17666 Rough p
  rough138 = extend p 17537 128 rough137 refl

  rough139 : 17794 Rough p
  rough139 = extend p 17665 128 rough138 refl

  rough140 : 17922 Rough p
  rough140 = extend p 17793 128 rough139 refl

  rough141 : 18050 Rough p
  rough141 = extend p 17921 128 rough140 refl

  rough142 : 18178 Rough p
  rough142 = extend p 18049 128 rough141 refl

  rough143 : 18306 Rough p
  rough143 = extend p 18177 128 rough142 refl

  rough144 : 18434 Rough p
  rough144 = extend p 18305 128 rough143 refl

  rough145 : 18562 Rough p
  rough145 = extend p 18433 128 rough144 refl

  rough146 : 18690 Rough p
  rough146 = extend p 18561 128 rough145 refl

  rough147 : 18818 Rough p
  rough147 = extend p 18689 128 rough146 refl

  rough148 : 18946 Rough p
  rough148 = extend p 18817 128 rough147 refl

  rough149 : 19074 Rough p
  rough149 = extend p 18945 128 rough148 refl

  rough150 : 19202 Rough p
  rough150 = extend p 19073 128 rough149 refl

  rough151 : 19330 Rough p
  rough151 = extend p 19201 128 rough150 refl

  rough152 : 19458 Rough p
  rough152 = extend p 19329 128 rough151 refl

  rough153 : 19586 Rough p
  rough153 = extend p 19457 128 rough152 refl

  rough154 : 19714 Rough p
  rough154 = extend p 19585 128 rough153 refl

  rough155 : 19842 Rough p
  rough155 = extend p 19713 128 rough154 refl

  rough156 : 19970 Rough p
  rough156 = extend p 19841 128 rough155 refl

  rough157 : 20098 Rough p
  rough157 = extend p 19969 128 rough156 refl

  rough158 : 20226 Rough p
  rough158 = extend p 20097 128 rough157 refl

  rough159 : 20354 Rough p
  rough159 = extend p 20225 128 rough158 refl

  rough160 : 20482 Rough p
  rough160 = extend p 20353 128 rough159 refl

  rough161 : 20610 Rough p
  rough161 = extend p 20481 128 rough160 refl

  rough162 : 20738 Rough p
  rough162 = extend p 20609 128 rough161 refl

  rough163 : 20866 Rough p
  rough163 = extend p 20737 128 rough162 refl

  rough164 : 20994 Rough p
  rough164 = extend p 20865 128 rough163 refl

  rough165 : 21122 Rough p
  rough165 = extend p 20993 128 rough164 refl

  rough166 : 21250 Rough p
  rough166 = extend p 21121 128 rough165 refl

  rough167 : 21378 Rough p
  rough167 = extend p 21249 128 rough166 refl

  rough168 : 21506 Rough p
  rough168 = extend p 21377 128 rough167 refl

  rough169 : 21634 Rough p
  rough169 = extend p 21505 128 rough168 refl

  rough170 : 21762 Rough p
  rough170 = extend p 21633 128 rough169 refl

  rough171 : 21890 Rough p
  rough171 = extend p 21761 128 rough170 refl

  rough172 : 22018 Rough p
  rough172 = extend p 21889 128 rough171 refl

  rough173 : 22146 Rough p
  rough173 = extend p 22017 128 rough172 refl

  rough174 : 22274 Rough p
  rough174 = extend p 22145 128 rough173 refl

  rough175 : 22402 Rough p
  rough175 = extend p 22273 128 rough174 refl

  rough176 : 22530 Rough p
  rough176 = extend p 22401 128 rough175 refl

  rough177 : 22658 Rough p
  rough177 = extend p 22529 128 rough176 refl

  rough178 : 22786 Rough p
  rough178 = extend p 22657 128 rough177 refl

  rough179 : 22914 Rough p
  rough179 = extend p 22785 128 rough178 refl

  rough180 : 23042 Rough p
  rough180 = extend p 22913 128 rough179 refl

  rough181 : 23170 Rough p
  rough181 = extend p 23041 128 rough180 refl

  rough182 : 23298 Rough p
  rough182 = extend p 23169 128 rough181 refl

  rough183 : 23426 Rough p
  rough183 = extend p 23297 128 rough182 refl

  rough184 : 23554 Rough p
  rough184 = extend p 23425 128 rough183 refl

  rough185 : 23682 Rough p
  rough185 = extend p 23553 128 rough184 refl

  rough186 : 23810 Rough p
  rough186 = extend p 23681 128 rough185 refl

  rough187 : 23938 Rough p
  rough187 = extend p 23809 128 rough186 refl

  rough188 : 24066 Rough p
  rough188 = extend p 23937 128 rough187 refl

  rough189 : 24194 Rough p
  rough189 = extend p 24065 128 rough188 refl

  rough190 : 24322 Rough p
  rough190 = extend p 24193 128 rough189 refl

  rough191 : 24450 Rough p
  rough191 = extend p 24321 128 rough190 refl

  rough192 : 24578 Rough p
  rough192 = extend p 24449 128 rough191 refl

  rough193 : 24706 Rough p
  rough193 = extend p 24577 128 rough192 refl

  rough194 : 24834 Rough p
  rough194 = extend p 24705 128 rough193 refl

  rough195 : 24962 Rough p
  rough195 = extend p 24833 128 rough194 refl

  rough196 : 25090 Rough p
  rough196 = extend p 24961 128 rough195 refl

  rough197 : 25218 Rough p
  rough197 = extend p 25089 128 rough196 refl

  rough198 : 25346 Rough p
  rough198 = extend p 25217 128 rough197 refl

  rough199 : 25474 Rough p
  rough199 = extend p 25345 128 rough198 refl

  rough200 : 25602 Rough p
  rough200 = extend p 25473 128 rough199 refl

  rough201 : 25730 Rough p
  rough201 = extend p 25601 128 rough200 refl

  rough202 : 25858 Rough p
  rough202 = extend p 25729 128 rough201 refl

  rough203 : 25986 Rough p
  rough203 = extend p 25857 128 rough202 refl

  rough204 : 26114 Rough p
  rough204 = extend p 25985 128 rough203 refl

  rough205 : 26242 Rough p
  rough205 = extend p 26113 128 rough204 refl

  rough206 : 26370 Rough p
  rough206 = extend p 26241 128 rough205 refl

  rough207 : 26498 Rough p
  rough207 = extend p 26369 128 rough206 refl

  rough208 : 26626 Rough p
  rough208 = extend p 26497 128 rough207 refl

  rough209 : 26754 Rough p
  rough209 = extend p 26625 128 rough208 refl

  rough210 : 26882 Rough p
  rough210 = extend p 26753 128 rough209 refl

  rough211 : 27010 Rough p
  rough211 = extend p 26881 128 rough210 refl

  rough212 : 27138 Rough p
  rough212 = extend p 27009 128 rough211 refl

  rough213 : 27266 Rough p
  rough213 = extend p 27137 128 rough212 refl

  rough214 : 27394 Rough p
  rough214 = extend p 27265 128 rough213 refl

  rough215 : 27522 Rough p
  rough215 = extend p 27393 128 rough214 refl

  rough216 : 27650 Rough p
  rough216 = extend p 27521 128 rough215 refl

  rough217 : 27778 Rough p
  rough217 = extend p 27649 128 rough216 refl

  rough218 : 27906 Rough p
  rough218 = extend p 27777 128 rough217 refl

  rough219 : 28034 Rough p
  rough219 = extend p 27905 128 rough218 refl

  rough220 : 28162 Rough p
  rough220 = extend p 28033 128 rough219 refl

  rough221 : 28290 Rough p
  rough221 = extend p 28161 128 rough220 refl

  rough222 : 28418 Rough p
  rough222 = extend p 28289 128 rough221 refl

  rough223 : 28546 Rough p
  rough223 = extend p 28417 128 rough222 refl

  rough224 : 28674 Rough p
  rough224 = extend p 28545 128 rough223 refl

  rough225 : 28802 Rough p
  rough225 = extend p 28673 128 rough224 refl

  rough226 : 28930 Rough p
  rough226 = extend p 28801 128 rough225 refl

  rough227 : 29058 Rough p
  rough227 = extend p 28929 128 rough226 refl

  rough228 : 29186 Rough p
  rough228 = extend p 29057 128 rough227 refl

  rough229 : 29314 Rough p
  rough229 = extend p 29185 128 rough228 refl

  rough230 : 29442 Rough p
  rough230 = extend p 29313 128 rough229 refl

  rough231 : 29570 Rough p
  rough231 = extend p 29441 128 rough230 refl

  rough232 : 29698 Rough p
  rough232 = extend p 29569 128 rough231 refl

  rough233 : 29826 Rough p
  rough233 = extend p 29697 128 rough232 refl

  rough234 : 29954 Rough p
  rough234 = extend p 29825 128 rough233 refl

  rough235 : 30082 Rough p
  rough235 = extend p 29953 128 rough234 refl

  rough236 : 30210 Rough p
  rough236 = extend p 30081 128 rough235 refl

  rough237 : 30338 Rough p
  rough237 = extend p 30209 128 rough236 refl

  rough238 : 30466 Rough p
  rough238 = extend p 30337 128 rough237 refl

  rough239 : 30594 Rough p
  rough239 = extend p 30465 128 rough238 refl

  rough240 : 30722 Rough p
  rough240 = extend p 30593 128 rough239 refl

  rough241 : 30850 Rough p
  rough241 = extend p 30721 128 rough240 refl

  rough242 : 30978 Rough p
  rough242 = extend p 30849 128 rough241 refl

  rough243 : 31106 Rough p
  rough243 = extend p 30977 128 rough242 refl

  rough244 : 31234 Rough p
  rough244 = extend p 31105 128 rough243 refl

  rough245 : 31362 Rough p
  rough245 = extend p 31233 128 rough244 refl

  rough246 : 31490 Rough p
  rough246 = extend p 31361 128 rough245 refl

  rough247 : 31618 Rough p
  rough247 = extend p 31489 128 rough246 refl

  rough248 : 31695 Rough p
  rough248 = extend p 31617 77 rough247 refl

  prime : Prime p
  prime = rough∧square>⇒prime rough248 (from-yes (p <? (31695 * 31695)))

  module R = F.Field 1004535807 prime
  open R

  root1 : Residue
  root1 = decode 1004535808

  generator1 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 1) ≡ root1
  generator1 = certPow (decode 3) (decode 1004535808) 502267904 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half1 : NTT.pow root1 (NTT.D 0) ≡ decode 1004535808
  half1 = certPow (decode 1004535808) (decode 1004535808) 1 (true ∷ []) refl refl

  stage1 : Stage 1
  stage1 = record
    { root = root1
    ; inverse = decode 1004535808
    ; normalizer = decode 502267905
    ; rootOrder = NTT.double (certPow (decode 1004535808) (decode 1) 2 (false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half1) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 1 (decode 502267905) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root2 : Residue
  root2 = decode 483363861

  generator2 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 2) ≡ root2
  generator2 = certPow (decode 3) (decode 483363861) 251133952 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half2 : NTT.pow root2 (NTT.D 1) ≡ decode 1004535808
  half2 = certPow (decode 483363861) (decode 1004535808) 2 (false ∷ true ∷ []) refl refl

  stage2 : Stage 2
  stage2 = record
    { root = root2
    ; inverse = decode 521171948
    ; normalizer = decode 753401857
    ; rootOrder = NTT.double (certPow (decode 483363861) (decode 1) 4 (false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half2) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 2 (decode 753401857) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root3 : Residue
  root3 = decode 395918948

  generator3 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 3) ≡ root3
  generator3 = certPow (decode 3) (decode 395918948) 125566976 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half3 : NTT.pow root3 (NTT.D 2) ≡ decode 1004535808
  half3 = certPow (decode 395918948) (decode 1004535808) 4 (false ∷ false ∷ true ∷ []) refl refl

  stage3 : Stage 3
  stage3 = record
    { root = root3
    ; inverse = decode 181280972
    ; normalizer = decode 878968833
    ; rootOrder = NTT.double (certPow (decode 395918948) (decode 1) 8 (false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half3) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 3 (decode 878968833) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root4 : Residue
  root4 = decode 691095095

  generator4 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 4) ≡ root4
  generator4 = certPow (decode 3) (decode 691095095) 62783488 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half4 : NTT.pow root4 (NTT.D 3) ≡ decode 1004535808
  half4 = certPow (decode 691095095) (decode 1004535808) 8 (false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage4 : Stage 4
  stage4 = record
    { root = root4
    ; inverse = decode 440257849
    ; normalizer = decode 941752321
    ; rootOrder = NTT.double (certPow (decode 691095095) (decode 1) 16 (false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half4) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 4 (decode 941752321) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root5 : Residue
  root5 = decode 67253981

  generator5 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 5) ≡ root5
  generator5 = certPow (decode 3) (decode 67253981) 31391744 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half5 : NTT.pow root5 (NTT.D 4) ≡ decode 1004535808
  half5 = certPow (decode 67253981) (decode 1004535808) 16 (false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage5 : Stage 5
  stage5 = record
    { root = root5
    ; inverse = decode 236219887
    ; normalizer = decode 973144065
    ; rootOrder = NTT.double (certPow (decode 67253981) (decode 1) 32 (false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half5) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 5 (decode 973144065) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root6 : Residue
  root6 = decode 89059135

  generator6 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 6) ≡ root6
  generator6 = certPow (decode 3) (decode 89059135) 15695872 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half6 : NTT.pow root6 (NTT.D 5) ≡ decode 1004535808
  half6 = certPow (decode 89059135) (decode 1004535808) 32 (false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage6 : Stage 6
  stage6 = record
    { root = root6
    ; inverse = decode 412852222
    ; normalizer = decode 988839937
    ; rootOrder = NTT.double (certPow (decode 89059135) (decode 1) 64 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half6) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 6 (decode 988839937) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root7 : Residue
  root7 = decode 337291080

  generator7 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 7) ≡ root7
  generator7 = certPow (decode 3) (decode 337291080) 7847936 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half7 : NTT.pow root7 (NTT.D 6) ≡ decode 1004535808
  half7 = certPow (decode 337291080) (decode 1004535808) 64 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage7 : Stage 7
  stage7 = record
    { root = root7
    ; inverse = decode 174881506
    ; normalizer = decode 996687873
    ; rootOrder = NTT.double (certPow (decode 337291080) (decode 1) 128 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half7) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 7 (decode 996687873) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root8 : Residue
  root8 = decode 317143553

  generator8 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 8) ≡ root8
  generator8 = certPow (decode 3) (decode 317143553) 3923968 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half8 : NTT.pow root8 (NTT.D 7) ≡ decode 1004535808
  half8 = certPow (decode 317143553) (decode 1004535808) 128 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage8 : Stage 8
  stage8 = record
    { root = root8
    ; inverse = decode 581383828
    ; normalizer = decode 1000611841
    ; rootOrder = NTT.double (certPow (decode 317143553) (decode 1) 256 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half8) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 8 (decode 1000611841) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root9 : Residue
  root9 = decode 8295483

  generator9 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 9) ≡ root9
  generator9 = certPow (decode 3) (decode 8295483) 1961984 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half9 : NTT.pow root9 (NTT.D 8) ≡ decode 1004535808
  half9 = certPow (decode 8295483) (decode 1004535808) 256 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage9 : Stage 9
  stage9 = record
    { root = root9
    ; inverse = decode 870703586
    ; normalizer = decode 1002573825
    ; rootOrder = NTT.double (certPow (decode 8295483) (decode 1) 512 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half9) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 9 (decode 1002573825) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root10 : Residue
  root10 = decode 327081633

  generator10 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 10) ≡ root10
  generator10 = certPow (decode 3) (decode 327081633) 980992 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half10 : NTT.pow root10 (NTT.D 9) ≡ decode 1004535808
  half10 = certPow (decode 327081633) (decode 1004535808) 512 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage10 : Stage 10
  stage10 = record
    { root = root10
    ; inverse = decode 216733913
    ; normalizer = decode 1003554817
    ; rootOrder = NTT.double (certPow (decode 327081633) (decode 1) 1024 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half10) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 10 (decode 1003554817) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root11 : Residue
  root11 = decode 714163887

  generator11 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 11) ≡ root11
  generator11 = certPow (decode 3) (decode 714163887) 490496 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half11 : NTT.pow root11 (NTT.D 10) ≡ decode 1004535808
  half11 = certPow (decode 714163887) (decode 1004535808) 1024 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage11 : Stage 11
  stage11 = record
    { root = root11
    ; inverse = decode 278605116
    ; normalizer = decode 1004045313
    ; rootOrder = NTT.double (certPow (decode 714163887) (decode 1) 2048 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half11) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 11 (decode 1004045313) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root12 : Residue
  root12 = decode 295244910

  generator12 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 12) ≡ root12
  generator12 = certPow (decode 3) (decode 295244910) 245248 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half12 : NTT.pow root12 (NTT.D 11) ≡ decode 1004535808
  half12 = certPow (decode 295244910) (decode 1004535808) 2048 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage12 : Stage 12
  stage12 = record
    { root = root12
    ; inverse = decode 200320826
    ; normalizer = decode 1004290561
    ; rootOrder = NTT.double (certPow (decode 295244910) (decode 1) 4096 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half12) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 12 (decode 1004290561) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root13 : Residue
  root13 = decode 2062645

  generator13 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 13) ≡ root13
  generator13 = certPow (decode 3) (decode 2062645) 122624 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half13 : NTT.pow root13 (NTT.D 12) ≡ decode 1004535808
  half13 = certPow (decode 2062645) (decode 1004535808) 4096 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage13 : Stage 13
  stage13 = record
    { root = root13
    ; inverse = decode 58507845
    ; normalizer = decode 1004413185
    ; rootOrder = NTT.double (certPow (decode 2062645) (decode 1) 8192 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half13) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 13 (decode 1004413185) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root14 : Residue
  root14 = decode 524615618

  generator14 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 14) ≡ root14
  generator14 = certPow (decode 3) (decode 524615618) 61312 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half14 : NTT.pow root14 (NTT.D 13) ≡ decode 1004535808
  half14 = certPow (decode 524615618) (decode 1004535808) 8192 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage14 : Stage 14
  stage14 = record
    { root = root14
    ; inverse = decode 191870395
    ; normalizer = decode 1004474497
    ; rootOrder = NTT.double (certPow (decode 524615618) (decode 1) 16384 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half14) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 14 (decode 1004474497) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root15 : Residue
  root15 = decode 333849333

  generator15 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 15) ≡ root15
  generator15 = certPow (decode 3) (decode 333849333) 30656 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half15 : NTT.pow root15 (NTT.D 14) ≡ decode 1004535808
  half15 = certPow (decode 333849333) (decode 1004535808) 16384 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage15 : Stage 15
  stage15 = record
    { root = root15
    ; inverse = decode 411091405
    ; normalizer = decode 1004505153
    ; rootOrder = NTT.double (certPow (decode 333849333) (decode 1) 32768 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half15) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 15 (decode 1004505153) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root16 : Residue
  root16 = decode 50393163

  generator16 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 16) ≡ root16
  generator16 = certPow (decode 3) (decode 50393163) 15328 (false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half16 : NTT.pow root16 (NTT.D 15) ≡ decode 1004535808
  half16 = certPow (decode 50393163) (decode 1004535808) 32768 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage16 : Stage 16
  stage16 = record
    { root = root16
    ; inverse = decode 755911120
    ; normalizer = decode 1004520481
    ; rootOrder = NTT.double (certPow (decode 50393163) (decode 1) 65536 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half16) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 16 (decode 1004520481) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root17 : Residue
  root17 = decode 925609281

  generator17 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 17) ≡ root17
  generator17 = certPow (decode 3) (decode 925609281) 7664 (false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half17 : NTT.pow root17 (NTT.D 16) ≡ decode 1004535808
  half17 = certPow (decode 925609281) (decode 1004535808) 65536 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage17 : Stage 17
  stage17 = record
    { root = root17
    ; inverse = decode 816727090
    ; normalizer = decode 1004528145
    ; rootOrder = NTT.double (certPow (decode 925609281) (decode 1) 131072 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half17) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 17 (decode 1004528145) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root18 : Residue
  root18 = decode 615614863

  generator18 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 18) ≡ root18
  generator18 = certPow (decode 3) (decode 615614863) 3832 (false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half18 : NTT.pow root18 (NTT.D 17) ≡ decode 1004535808
  half18 = certPow (decode 615614863) (decode 1004535808) 131072 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage18 : Stage 18
  stage18 = record
    { root = root18
    ; inverse = decode 689146186
    ; normalizer = decode 1004531977
    ; rootOrder = NTT.double (certPow (decode 615614863) (decode 1) 262144 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half18) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 18 (decode 1004531977) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root19 : Residue
  root19 = decode 862977694

  generator19 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 19) ≡ root19
  generator19 = certPow (decode 3) (decode 862977694) 1916 (false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half19 : NTT.pow root19 (NTT.D 18) ≡ decode 1004535808
  half19 = certPow (decode 862977694) (decode 1004535808) 262144 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage19 : Stage 19
  stage19 = record
    { root = root19
    ; inverse = decode 353531124
    ; normalizer = decode 1004533893
    ; rootOrder = NTT.double (certPow (decode 862977694) (decode 1) 524288 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half19) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 19 (decode 1004533893) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root20 : Residue
  root20 = decode 848723745

  generator20 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 20) ≡ root20
  generator20 = certPow (decode 3) (decode 848723745) 958 (false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half20 : NTT.pow root20 (NTT.D 19) ≡ decode 1004535808
  half20 = certPow (decode 848723745) (decode 1004535808) 524288 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage20 : Stage 20
  stage20 = record
    { root = root20
    ; inverse = decode 97543274
    ; normalizer = decode 1004534851
    ; rootOrder = NTT.double (certPow (decode 848723745) (decode 1) 1048576 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half20) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 20 (decode 1004534851) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()

  root21 : Residue
  root21 = decode 702606812

  generator21 : NTT.pow (decode 3) ((p ∸ 1) / NTT.D 21) ≡ root21
  generator21 = certPow (decode 3) (decode 702606812) 479 (true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []) refl refl

  half21 : NTT.pow root21 (NTT.D 20) ≡ decode 1004535808
  half21 = certPow (decode 702606812) (decode 1004535808) 1048576 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl

  stage21 : Stage 21
  stage21 = record
    { root = root21
    ; inverse = decode 700146880
    ; normalizer = decode 1004535330
    ; rootOrder = NTT.double (certPow (decode 702606812) (decode 1) 2097152 (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) refl refl)
        (λ eq → different (cong raw (trans (sym half21) eq)))
    ; rootInverse = ext refl
    ; normalized = normalizeCertificate 21 (decode 1004535330) refl
    }
    where
    different : raw (decode 1004535808) ≡ raw oneR → ⊥
    different ()


  -- Concrete atlas stage roots are the squares of the next larger roots.
  squareStage2 : mulR root2 root2 ≡ root1
  squareStage2 = ext refl

  squareInverse2 : mulR (inverse stage2) (inverse stage2) ≡ inverse stage1
  squareInverse2 = ext refl

  squareStage3 : mulR root3 root3 ≡ root2
  squareStage3 = ext refl

  squareInverse3 : mulR (inverse stage3) (inverse stage3) ≡ inverse stage2
  squareInverse3 = ext refl

  squareStage4 : mulR root4 root4 ≡ root3
  squareStage4 = ext refl

  squareInverse4 : mulR (inverse stage4) (inverse stage4) ≡ inverse stage3
  squareInverse4 = ext refl

  squareStage5 : mulR root5 root5 ≡ root4
  squareStage5 = ext refl

  squareInverse5 : mulR (inverse stage5) (inverse stage5) ≡ inverse stage4
  squareInverse5 = ext refl

  squareStage6 : mulR root6 root6 ≡ root5
  squareStage6 = ext refl

  squareInverse6 : mulR (inverse stage6) (inverse stage6) ≡ inverse stage5
  squareInverse6 = ext refl

  squareStage7 : mulR root7 root7 ≡ root6
  squareStage7 = ext refl

  squareInverse7 : mulR (inverse stage7) (inverse stage7) ≡ inverse stage6
  squareInverse7 = ext refl

  squareStage8 : mulR root8 root8 ≡ root7
  squareStage8 = ext refl

  squareInverse8 : mulR (inverse stage8) (inverse stage8) ≡ inverse stage7
  squareInverse8 = ext refl

  squareStage9 : mulR root9 root9 ≡ root8
  squareStage9 = ext refl

  squareInverse9 : mulR (inverse stage9) (inverse stage9) ≡ inverse stage8
  squareInverse9 = ext refl

  squareStage10 : mulR root10 root10 ≡ root9
  squareStage10 = ext refl

  squareInverse10 : mulR (inverse stage10) (inverse stage10) ≡ inverse stage9
  squareInverse10 = ext refl

  squareStage11 : mulR root11 root11 ≡ root10
  squareStage11 = ext refl

  squareInverse11 : mulR (inverse stage11) (inverse stage11) ≡ inverse stage10
  squareInverse11 = ext refl

  squareStage12 : mulR root12 root12 ≡ root11
  squareStage12 = ext refl

  squareInverse12 : mulR (inverse stage12) (inverse stage12) ≡ inverse stage11
  squareInverse12 = ext refl

  squareStage13 : mulR root13 root13 ≡ root12
  squareStage13 = ext refl

  squareInverse13 : mulR (inverse stage13) (inverse stage13) ≡ inverse stage12
  squareInverse13 = ext refl

  squareStage14 : mulR root14 root14 ≡ root13
  squareStage14 = ext refl

  squareInverse14 : mulR (inverse stage14) (inverse stage14) ≡ inverse stage13
  squareInverse14 = ext refl

  squareStage15 : mulR root15 root15 ≡ root14
  squareStage15 = ext refl

  squareInverse15 : mulR (inverse stage15) (inverse stage15) ≡ inverse stage14
  squareInverse15 = ext refl

  squareStage16 : mulR root16 root16 ≡ root15
  squareStage16 = ext refl

  squareInverse16 : mulR (inverse stage16) (inverse stage16) ≡ inverse stage15
  squareInverse16 = ext refl

  squareStage17 : mulR root17 root17 ≡ root16
  squareStage17 = ext refl

  squareInverse17 : mulR (inverse stage17) (inverse stage17) ≡ inverse stage16
  squareInverse17 = ext refl

  squareStage18 : mulR root18 root18 ≡ root17
  squareStage18 = ext refl

  squareInverse18 : mulR (inverse stage18) (inverse stage18) ≡ inverse stage17
  squareInverse18 = ext refl

  squareStage19 : mulR root19 root19 ≡ root18
  squareStage19 = ext refl

  squareInverse19 : mulR (inverse stage19) (inverse stage19) ≡ inverse stage18
  squareInverse19 = ext refl

  squareStage20 : mulR root20 root20 ≡ root19
  squareStage20 = ext refl

  squareInverse20 : mulR (inverse stage20) (inverse stage20) ≡ inverse stage19
  squareInverse20 = ext refl

  squareStage21 : mulR root21 root21 ≡ root20
  squareStage21 = ext refl

  squareInverse21 : mulR (inverse stage21) (inverse stage21) ≡ inverse stage20
  squareInverse21 = ext refl

  halfActs1 : (a : Residue) → mulR (NTT.pow root1 (NTT.D 0)) a ≡ neg a
  halfActs1 a = trans (cong (λ x → mulR x a) half1)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs2 : (a : Residue) → mulR (NTT.pow root2 (NTT.D 1)) a ≡ neg a
  halfActs2 a = trans (cong (λ x → mulR x a) half2)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs3 : (a : Residue) → mulR (NTT.pow root3 (NTT.D 2)) a ≡ neg a
  halfActs3 a = trans (cong (λ x → mulR x a) half3)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs4 : (a : Residue) → mulR (NTT.pow root4 (NTT.D 3)) a ≡ neg a
  halfActs4 a = trans (cong (λ x → mulR x a) half4)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs5 : (a : Residue) → mulR (NTT.pow root5 (NTT.D 4)) a ≡ neg a
  halfActs5 a = trans (cong (λ x → mulR x a) half5)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs6 : (a : Residue) → mulR (NTT.pow root6 (NTT.D 5)) a ≡ neg a
  halfActs6 a = trans (cong (λ x → mulR x a) half6)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs7 : (a : Residue) → mulR (NTT.pow root7 (NTT.D 6)) a ≡ neg a
  halfActs7 a = trans (cong (λ x → mulR x a) half7)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs8 : (a : Residue) → mulR (NTT.pow root8 (NTT.D 7)) a ≡ neg a
  halfActs8 a = trans (cong (λ x → mulR x a) half8)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs9 : (a : Residue) → mulR (NTT.pow root9 (NTT.D 8)) a ≡ neg a
  halfActs9 a = trans (cong (λ x → mulR x a) half9)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs10 : (a : Residue) → mulR (NTT.pow root10 (NTT.D 9)) a ≡ neg a
  halfActs10 a = trans (cong (λ x → mulR x a) half10)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs11 : (a : Residue) → mulR (NTT.pow root11 (NTT.D 10)) a ≡ neg a
  halfActs11 a = trans (cong (λ x → mulR x a) half11)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs12 : (a : Residue) → mulR (NTT.pow root12 (NTT.D 11)) a ≡ neg a
  halfActs12 a = trans (cong (λ x → mulR x a) half12)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs13 : (a : Residue) → mulR (NTT.pow root13 (NTT.D 12)) a ≡ neg a
  halfActs13 a = trans (cong (λ x → mulR x a) half13)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs14 : (a : Residue) → mulR (NTT.pow root14 (NTT.D 13)) a ≡ neg a
  halfActs14 a = trans (cong (λ x → mulR x a) half14)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs15 : (a : Residue) → mulR (NTT.pow root15 (NTT.D 14)) a ≡ neg a
  halfActs15 a = trans (cong (λ x → mulR x a) half15)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs16 : (a : Residue) → mulR (NTT.pow root16 (NTT.D 15)) a ≡ neg a
  halfActs16 a = trans (cong (λ x → mulR x a) half16)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs17 : (a : Residue) → mulR (NTT.pow root17 (NTT.D 16)) a ≡ neg a
  halfActs17 a = trans (cong (λ x → mulR x a) half17)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs18 : (a : Residue) → mulR (NTT.pow root18 (NTT.D 17)) a ≡ neg a
  halfActs18 a = trans (cong (λ x → mulR x a) half18)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs19 : (a : Residue) → mulR (NTT.pow root19 (NTT.D 18)) a ≡ neg a
  halfActs19 a = trans (cong (λ x → mulR x a) half19)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs20 : (a : Residue) → mulR (NTT.pow root20 (NTT.D 19)) a ≡ neg a
  halfActs20 a = trans (cong (λ x → mulR x a) half20)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  halfActs21 : (a : Residue) → mulR (NTT.pow root21 (NTT.D 20)) a ≡ neg a
  halfActs21 a = trans (cong (λ x → mulR x a) half21)
    (trans (cong (λ x → mulR x a) minusOne) (minusOneActs a))
    where
    minusOne : decode 1004535808 ≡ neg oneR
    minusOne = ext refl

  stageFor : (b : Nat) → Maybe (Stage b)
  stageFor 1 = just stage1
  stageFor 2 = just stage2
  stageFor 3 = just stage3
  stageFor 4 = just stage4
  stageFor 5 = just stage5
  stageFor 6 = just stage6
  stageFor 7 = just stage7
  stageFor 8 = just stage8
  stageFor 9 = just stage9
  stageFor 10 = just stage10
  stageFor 11 = just stage11
  stageFor 12 = just stage12
  stageFor 13 = just stage13
  stageFor 14 = just stage14
  stageFor 15 = just stage15
  stageFor 16 = just stage16
  stageFor 17 = just stage17
  stageFor 18 = just stage18
  stageFor 19 = just stage19
  stageFor 20 = just stage20
  stageFor 21 = just stage21
  stageFor _ = nothing

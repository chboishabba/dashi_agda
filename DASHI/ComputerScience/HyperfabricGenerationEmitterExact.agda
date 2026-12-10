module DASHI.ComputerScience.HyperfabricGenerationEmitterExact where

-- Full source-inspected wide call/halt/ret table, dense, one register,
-- no memory, epochs on. Original ordinals include all surrounding rows.
-- Exact C++ parity must be run before claiming native extraction.
open import DASHI.Core.Prelude
open import Data.List.Base using (_++_)
open import Data.Vec.Base using (Vec) renaming ([] to v[]; _∷_ to _v∷_)
import Data.Fin.Base as F
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.ComputerScience.HyperfabricWideAffineRadixExact as A
import DASHI.ComputerScience.HyperfabricVariableClockSimulationExact as V

module Fixture (reg wrap effect stack arg nextGen : Nat) where
  module N = V.NumericTable 14
  rules : List N.Rule
  rules =
    N.row 3 6 ([]) ([]) ∷
    N.row 6 5 ([]) ([]) ∷
    N.row 5 7 ([]) ([]) ∷
    N.row 7 2 ([]) ([]) ∷
    N.row 4 9 ([]) ([]) ∷
    N.row 9 8 ([]) ([]) ∷
    N.row 8 10 ([]) ([]) ∷
    N.row 10 1 ([]) ([]) ∷
    N.row 11 13 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 256) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) ∷
    N.row 13 11 ([]) ([]) ∷
    N.row 11 14 ([]) ([]) ∷
    N.row 14 12 ([]) ([]) ∷
    N.row 12 16 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 1) ∷ []) ((F.zero , 1) ∷ []) ∷
    N.row 16 12 ([]) ([]) ∷
    N.row 12 17 ([]) ([]) ∷
    N.row 17 15 ([]) ([]) ∷
    N.row 15 19 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 1) ∷ []) ∷
    N.row 19 15 ([]) ([]) ∷
    N.row 15 20 ([]) ([]) ∷
    N.row 20 18 ([]) ([]) ∷
    N.row 18 22 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))) , 1) ∷ []) ([]) ∷
    N.row 22 21 ([]) ([]) ∷
    N.row 18 24 ([]) ([]) ∷
    N.row 24 23 ([]) ([]) ∷
    N.row 23 26 ((F.zero , 1) ∷ []) ([]) ∷
    N.row 26 23 ([]) ([]) ∷
    N.row 23 27 ([]) ([]) ∷
    N.row 27 25 ([]) ([]) ∷
    N.row 25 29 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))) , 1) ∷ []) ((F.zero , 1) ∷ []) ∷
    N.row 29 25 ([]) ([]) ∷
    N.row 25 30 ([]) ([]) ∷
    N.row 30 28 ([]) ([]) ∷
    N.row 28 31 ([]) ([]) ∷
    N.row 31 4 ([]) ([]) ∷
    N.row 0 33 ([]) ([]) ∷
    N.row 33 32 ([]) ([]) ∷
    N.row 32 35 ((F.zero , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ ((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))) , 1) ∷ []) ∷
    N.row 35 32 ([]) ([]) ∷
    N.row 32 36 ([]) ([]) ∷
    N.row 36 34 ([]) ([]) ∷
    N.row 34 38 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) ((F.zero , 1) ∷ []) ∷
    N.row 38 34 ([]) ([]) ∷
    N.row 34 39 ([]) ([]) ∷
    N.row 39 37 ([]) ([]) ∷
    N.row 37 41 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 3) ∷ []) ∷
    N.row 41 37 ([]) ([]) ∷
    N.row 37 42 ([]) ([]) ∷
    N.row 42 40 ([]) ([]) ∷
    N.row 40 44 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))))) , 1) ∷ []) ∷
    N.row 44 40 ([]) ([]) ∷
    N.row 40 45 ([]) ([]) ∷
    N.row 45 43 ([]) ([]) ∷
    N.row 43 49 ([]) ([]) ∷
    N.row 49 46 ([]) ([]) ∷
    N.row 46 50 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))) , 1) ∷ []) ([]) ∷
    N.row 50 47 ([]) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))) , 1) ∷ []) ∷
    N.row 46 51 ([]) ([]) ∷
    N.row 51 48 ([]) ([]) ∷
    N.row 47 53 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))) , 2) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) ∷
    N.row 53 47 ([]) ([]) ∷
    N.row 47 54 ([]) ([]) ∷
    N.row 54 52 ([]) ([]) ∷
    N.row 52 56 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))))) , 1) ∷ []) ∷
    N.row 56 52 ([]) ([]) ∷
    N.row 52 57 ([]) ([]) ∷
    N.row 57 55 ([]) ([]) ∷
    N.row 55 59 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))) , 1) ∷ []) ∷
    N.row 59 55 ([]) ([]) ∷
    N.row 55 60 ([]) ([]) ∷
    N.row 60 58 ([]) ([]) ∷
    N.row 58 62 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 3) ∷ []) ∷
    N.row 62 58 ([]) ([]) ∷
    N.row 58 63 ([]) ([]) ∷
    N.row 63 61 ([]) ([]) ∷
    N.row 61 65 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))))) , 1) ∷ []) ∷
    N.row 65 61 ([]) ([]) ∷
    N.row 61 66 ([]) ([]) ∷
    N.row 66 64 ([]) ([]) ∷
    N.row 64 68 ([]) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))))) , 1) ∷ []) ∷
    N.row 68 67 ([]) ([]) ∷
    N.row 67 70 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))))) , 1) ∷ []) ∷
    N.row 70 67 ([]) ([]) ∷
    N.row 67 71 ([]) ([]) ∷
    N.row 71 69 ([]) ([]) ∷
    N.row 69 72 ([]) ([]) ∷
    N.row 72 46 ([]) ([]) ∷
    N.row 48 74 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ ((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))) , 1) ∷ []) ∷
    N.row 74 48 ([]) ([]) ∷
    N.row 48 75 ([]) ([]) ∷
    N.row 75 73 ([]) ([]) ∷
    N.row 73 77 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))) , 1) ∷ []) ∷
    N.row 77 73 ([]) ([]) ∷
    N.row 73 78 ([]) ([]) ∷
    N.row 78 76 ([]) ([]) ∷
    N.row 76 80 ([]) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))) , 1) ∷ []) ∷
    N.row 80 79 ([]) ([]) ∷
    N.row 79 82 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 256) ∷ []) ∷
    N.row 82 79 ([]) ([]) ∷
    N.row 79 83 ([]) ([]) ∷
    N.row 83 81 ([]) ([]) ∷
    N.row 81 85 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 1) ∷ []) ∷
    N.row 85 81 ([]) ([]) ∷
    N.row 81 86 ([]) ([]) ∷
    N.row 86 84 ([]) ([]) ∷
    N.row 84 88 ((F.zero , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 1) ∷ []) ∷
    N.row 88 84 ([]) ([]) ∷
    N.row 84 89 ([]) ([]) ∷
    N.row 89 87 ([]) ([]) ∷
    N.row 87 91 ([]) ([]) ∷
    N.row 91 90 ([]) ([]) ∷
    N.row 90 93 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))) , 1) ∷ []) ((F.zero , 1) ∷ []) ∷
    N.row 93 90 ([]) ([]) ∷
    N.row 90 94 ([]) ([]) ∷
    N.row 94 92 ([]) ([]) ∷
    N.row 92 95 ([]) ([]) ∷
    N.row 95 3 ([]) ([]) ∷
    N.row 1 97 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 3) ∷ []) ([]) ∷
    N.row 97 96 ([]) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 3) ∷ []) ∷
    N.row 2 100 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 3) ∷ []) ([]) ∷
    N.row 100 98 ([]) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 3) ∷ []) ∷
    N.row 2 101 ([]) ([]) ∷
    N.row 101 99 ([]) ([]) ∷
    N.row 98 103 ((F.zero , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))) , 1) ∷ []) ∷
    N.row 103 98 ([]) ([]) ∷
    N.row 98 104 ([]) ([]) ∷
    N.row 104 102 ([]) ([]) ∷
    N.row 102 106 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))) , 1) ∷ []) ([]) ∷
    N.row 106 102 ([]) ([]) ∷
    N.row 102 107 ([]) ([]) ∷
    N.row 107 105 ([]) ([]) ∷
    N.row 105 112 ([]) ([]) ∷
    N.row 112 108 ([]) ([]) ∷
    N.row 108 114 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))))) , 3) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) ∷
    N.row 114 108 ([]) ([]) ∷
    N.row 108 115 ([]) ([]) ∷
    N.row 115 113 ([]) ([]) ∷
    N.row 113 117 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))))) , 1) ∷ []) ∷
    N.row 117 113 ([]) ([]) ∷
    N.row 113 118 ([]) ([]) ∷
    N.row 118 116 ([]) ([]) ∷
    N.row 116 120 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))))) , 1) ∷ []) ∷
    N.row 120 116 ([]) ([]) ∷
    N.row 116 121 ([]) ([]) ∷
    N.row 121 119 ([]) ([]) ∷
    N.row 119 122 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))))) , 2) ∷ []) ([]) ∷
    N.row 122 110 ([]) ([]) ∷
    N.row 119 123 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))))) , 1) ∷ []) ([]) ∷
    N.row 123 111 ([]) ([]) ∷
    N.row 119 124 ([]) ([]) ∷
    N.row 124 109 ([]) ([]) ∷
    N.row 110 126 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 2) ∷ []) ∷
    N.row 126 110 ([]) ([]) ∷
    N.row 110 127 ([]) ([]) ∷
    N.row 127 125 ([]) ([]) ∷
    N.row 125 129 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))) , 1) ∷ []) ∷
    N.row 129 125 ([]) ([]) ∷
    N.row 125 130 ([]) ([]) ∷
    N.row 130 128 ([]) ([]) ∷
    N.row 128 131 ([]) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))) , 1) ∷ []) ∷
    N.row 131 108 ([]) ([]) ∷
    N.row 111 133 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 2) ∷ []) ∷
    N.row 133 111 ([]) ([]) ∷
    N.row 111 134 ([]) ([]) ∷
    N.row 134 132 ([]) ([]) ∷
    N.row 132 136 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))) , 1) ∷ []) ∷
    N.row 136 132 ([]) ([]) ∷
    N.row 132 137 ([]) ([]) ∷
    N.row 137 135 ([]) ([]) ∷
    N.row 135 138 ([]) ([]) ∷
    N.row 138 108 ([]) ([]) ∷
    N.row 109 140 ((F.zero , 1) ∷ []) ([]) ∷
    N.row 140 109 ([]) ([]) ∷
    N.row 109 141 ([]) ([]) ∷
    N.row 141 139 ([]) ([]) ∷
    N.row 139 142 ([]) ([]) ∷
    N.row 142 11 ([]) ([]) ∷
    []

  boundary : N.State → Bool
  boundary (0 , xs) = true
  boundary (1 , xs) = true
  boundary (2 , xs) = true
  boundary (96 , xs) = true
  boundary (99 , xs) = true
  boundary _ = false

  module G = A.GenerationWord
  module Ambient = V.GenerationAmbient N.State N.Rule N.apply N.sameControl N.miss rules boundary
  module E = Ambient.E
  open Ambient using (Path; joinPath; emptyPath)

  st : Nat → Nat → Nat → Nat → Nat → N.State
  st pc c r d w = pc , (reg v∷ wrap v∷ effect v∷ zero v∷ zero v∷ zero v∷
    stack v∷ w v∷ arg v∷ zero v∷ c v∷ nextGen v∷ r v∷ d v∷ v[])

  ords : Nat → Nat → List Nat
  ords i zero = suc (suc i) ∷ suc (suc (suc i)) ∷ []
  ords i (suc n) = i ∷ suc i ∷ ords i n

  swapAccum : (a b c : Nat) → (a + b) + c ≡ b + (a + c)
  swapAccum a b c = trans (cong (_+ c) (+-comm a b)) (+-assoc b a c)

  pushDelimiterOutTake : (x c d w : Nat) →
    N.P.global rules (st 37 c (1 + x) d w) ≡ just (44 , (st 41 c x d (3 + w)))
  pushDelimiterOutTake x c d w rewrite N.K.consumePlus 1 x = refl

  pushDelimiterOutFallback : (rem c d w : Nat) → rem < 1 →
    N.P.global rules (st 37 c rem d w) ≡ just (46 , (st 42 c rem d w))
  pushDelimiterOutFallback rem c d w small rewrite N.K.consumeBelow 1 rem small = refl

  pushDelimiterOutRaw : (m rem c d w : Nat) → rem < 1 →
    E.Interior (st 37 c (m * 1 + rem) d w) (A.double (suc m)) (ords 44 m) (st 40 c rem d (m * 3 + w))
  pushDelimiterOutRaw zero rem c d w small =
    E.tick refl (pushDelimiterOutFallback rem c d w small) (E.tick refl refl (E.end _))
  pushDelimiterOutRaw (suc m) rem c d w small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 3 (m * 3) w =
    E.tick refl (pushDelimiterOutTake (m * 1 + rem) c d w)
      (E.tick refl refl (pushDelimiterOutRaw m rem c d (3 + w) small))

  pushDelimiterOut : (m c d w : Nat) → Path (st 37 c m d w) (st 40 c zero d (m * 3 + w))
  pushDelimiterOut m c d w = A.double (suc m) , (ords 44 m ,
    (subst (λ v → E.Interior v (A.double (suc m)) (ords 44 m) (st 40 c zero d (m * 3 + w)))
        (cong (λ x → (st 37 c x d w)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (pushDelimiterOutRaw m zero c d w (s≤s z≤n))))

  pushDelimiterBackTake : (x c r d : Nat) →
    N.P.global rules (st 40 c r d (1 + x)) ≡ just (48 , (st 44 c (1 + r) d x))
  pushDelimiterBackTake x c r d rewrite N.K.consumePlus 1 x = refl

  pushDelimiterBackFallback : (rem c r d : Nat) → rem < 1 →
    N.P.global rules (st 40 c r d rem) ≡ just (50 , (st 45 c r d rem))
  pushDelimiterBackFallback rem c r d small rewrite N.K.consumeBelow 1 rem small = refl

  pushDelimiterBackRaw : (m rem c r d : Nat) → rem < 1 →
    E.Interior (st 40 c r d (m * 1 + rem)) (A.double (suc m)) (ords 48 m) (st 43 c (m * 1 + r) d rem)
  pushDelimiterBackRaw zero rem c r d small =
    E.tick refl (pushDelimiterBackFallback rem c r d small) (E.tick refl refl (E.end _))
  pushDelimiterBackRaw (suc m) rem c r d small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) r =
    E.tick refl (pushDelimiterBackTake (m * 1 + rem) c r d)
      (E.tick refl refl (pushDelimiterBackRaw m rem c (1 + r) d small))

  pushDelimiterBack : (m c r d : Nat) → Path (st 40 c r d m) (st 43 c (m + r) d zero)
  pushDelimiterBack m c r d = A.double (suc m) , (ords 48 m ,
    (subst (λ t → E.Interior (st 40 c r d m) (A.double (suc m)) (ords 48 m) t)
        (cong (λ x → (st 43 c (x + r) d zero)) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 48 m) (st 43 c (m * 1 + r) d zero))
        (cong (λ x → (st 40 c r d x)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (pushDelimiterBackRaw m zero c r d (s≤s z≤n)))))

  pushDigitQuotTake : (x r d w : Nat) →
    N.P.global rules (st 47 (2 + x) r d w) ≡ just (58 , (st 53 x r d (1 + w)))
  pushDigitQuotTake x r d w rewrite N.K.consumePlus 2 x = refl

  pushDigitQuotFallback : (rem r d w : Nat) → rem < 2 →
    N.P.global rules (st 47 rem r d w) ≡ just (60 , (st 54 rem r d w))
  pushDigitQuotFallback rem r d w small rewrite N.K.consumeBelow 2 rem small = refl

  pushDigitQuotRaw : (m rem r d w : Nat) → rem < 2 →
    E.Interior (st 47 (m * 2 + rem) r d w) (A.double (suc m)) (ords 58 m) (st 52 rem r d (m * 1 + w))
  pushDigitQuotRaw zero rem r d w small =
    E.tick refl (pushDigitQuotFallback rem r d w small) (E.tick refl refl (E.end _))
  pushDigitQuotRaw (suc m) rem r d w small
    rewrite +-assoc 2 (m * 2) rem | swapAccum 1 (m * 1) w =
    E.tick refl (pushDigitQuotTake (m * 2 + rem) r d w)
      (E.tick refl refl (pushDigitQuotRaw m rem r d (1 + w) small))

  pushDigitRemTake : (x r d w : Nat) →
    N.P.global rules (st 52 (1 + x) r d w) ≡ just (62 , (st 56 x r (1 + d) w))
  pushDigitRemTake x r d w rewrite N.K.consumePlus 1 x = refl

  pushDigitRemFallback : (rem r d w : Nat) → rem < 1 →
    N.P.global rules (st 52 rem r d w) ≡ just (64 , (st 57 rem r d w))
  pushDigitRemFallback rem r d w small rewrite N.K.consumeBelow 1 rem small = refl

  pushDigitRemRaw : (m rem r d w : Nat) → rem < 1 →
    E.Interior (st 52 (m * 1 + rem) r d w) (A.double (suc m)) (ords 62 m) (st 55 rem r (m * 1 + d) w)
  pushDigitRemRaw zero rem r d w small =
    E.tick refl (pushDigitRemFallback rem r d w small) (E.tick refl refl (E.end _))
  pushDigitRemRaw (suc m) rem r d w small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) d =
    E.tick refl (pushDigitRemTake (m * 1 + rem) r d w)
      (E.tick refl refl (pushDigitRemRaw m rem r (1 + d) w small))

  pushDigitRem : (m r d w : Nat) → Path (st 52 m r d w) (st 55 zero r (m + d) w)
  pushDigitRem m r d w = A.double (suc m) , (ords 62 m ,
    (subst (λ t → E.Interior (st 52 m r d w) (A.double (suc m)) (ords 62 m) t)
        (cong (λ x → (st 55 zero r (x + d) w)) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 62 m) (st 55 zero r (m * 1 + d) w))
        (cong (λ x → (st 52 x r d w)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (pushDigitRemRaw m zero r d w (s≤s z≤n)))))

  pushDigitBackTake : (x c r d : Nat) →
    N.P.global rules (st 55 c r d (1 + x)) ≡ just (66 , (st 59 (1 + c) r d x))
  pushDigitBackTake x c r d rewrite N.K.consumePlus 1 x = refl

  pushDigitBackFallback : (rem c r d : Nat) → rem < 1 →
    N.P.global rules (st 55 c r d rem) ≡ just (68 , (st 60 c r d rem))
  pushDigitBackFallback rem c r d small rewrite N.K.consumeBelow 1 rem small = refl

  pushDigitBackRaw : (m rem c r d : Nat) → rem < 1 →
    E.Interior (st 55 c r d (m * 1 + rem)) (A.double (suc m)) (ords 66 m) (st 58 (m * 1 + c) r d rem)
  pushDigitBackRaw zero rem c r d small =
    E.tick refl (pushDigitBackFallback rem c r d small) (E.tick refl refl (E.end _))
  pushDigitBackRaw (suc m) rem c r d small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) c =
    E.tick refl (pushDigitBackTake (m * 1 + rem) c r d)
      (E.tick refl refl (pushDigitBackRaw m rem (1 + c) r d small))

  pushDigitBack : (m c r d : Nat) → Path (st 55 c r d m) (st 58 (m + c) r d zero)
  pushDigitBack m c r d = A.double (suc m) , (ords 66 m ,
    (subst (λ t → E.Interior (st 55 c r d m) (A.double (suc m)) (ords 66 m) t)
        (cong (λ x → (st 58 (x + c) r d zero)) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 66 m) (st 58 (m * 1 + c) r d zero))
        (cong (λ x → (st 55 c r d x)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (pushDigitBackRaw m zero c r d (s≤s z≤n)))))

  pushScaleOutTake : (x c d w : Nat) →
    N.P.global rules (st 58 c (1 + x) d w) ≡ just (70 , (st 62 c x d (3 + w)))
  pushScaleOutTake x c d w rewrite N.K.consumePlus 1 x = refl

  pushScaleOutFallback : (rem c d w : Nat) → rem < 1 →
    N.P.global rules (st 58 c rem d w) ≡ just (72 , (st 63 c rem d w))
  pushScaleOutFallback rem c d w small rewrite N.K.consumeBelow 1 rem small = refl

  pushScaleOutRaw : (m rem c d w : Nat) → rem < 1 →
    E.Interior (st 58 c (m * 1 + rem) d w) (A.double (suc m)) (ords 70 m) (st 61 c rem d (m * 3 + w))
  pushScaleOutRaw zero rem c d w small =
    E.tick refl (pushScaleOutFallback rem c d w small) (E.tick refl refl (E.end _))
  pushScaleOutRaw (suc m) rem c d w small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 3 (m * 3) w =
    E.tick refl (pushScaleOutTake (m * 1 + rem) c d w)
      (E.tick refl refl (pushScaleOutRaw m rem c d (3 + w) small))

  pushScaleOut : (m c d w : Nat) → Path (st 58 c m d w) (st 61 c zero d (m * 3 + w))
  pushScaleOut m c d w = A.double (suc m) , (ords 70 m ,
    (subst (λ v → E.Interior v (A.double (suc m)) (ords 70 m) (st 61 c zero d (m * 3 + w)))
        (cong (λ x → (st 58 c x d w)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (pushScaleOutRaw m zero c d w (s≤s z≤n))))

  pushScaleBackTake : (x c r d : Nat) →
    N.P.global rules (st 61 c r d (1 + x)) ≡ just (74 , (st 65 c (1 + r) d x))
  pushScaleBackTake x c r d rewrite N.K.consumePlus 1 x = refl

  pushScaleBackFallback : (rem c r d : Nat) → rem < 1 →
    N.P.global rules (st 61 c r d rem) ≡ just (76 , (st 66 c r d rem))
  pushScaleBackFallback rem c r d small rewrite N.K.consumeBelow 1 rem small = refl

  pushScaleBackRaw : (m rem c r d : Nat) → rem < 1 →
    E.Interior (st 61 c r d (m * 1 + rem)) (A.double (suc m)) (ords 74 m) (st 64 c (m * 1 + r) d rem)
  pushScaleBackRaw zero rem c r d small =
    E.tick refl (pushScaleBackFallback rem c r d small) (E.tick refl refl (E.end _))
  pushScaleBackRaw (suc m) rem c r d small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) r =
    E.tick refl (pushScaleBackTake (m * 1 + rem) c r d)
      (E.tick refl refl (pushScaleBackRaw m rem c (1 + r) d small))

  pushScaleBack : (m c r d : Nat) → Path (st 61 c r d m) (st 64 c (m + r) d zero)
  pushScaleBack m c r d = A.double (suc m) , (ords 74 m ,
    (subst (λ t → E.Interior (st 61 c r d m) (A.double (suc m)) (ords 74 m) t)
        (cong (λ x → (st 64 c (x + r) d zero)) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 74 m) (st 64 c (m * 1 + r) d zero))
        (cong (λ x → (st 61 c r d x)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (pushScaleBackRaw m zero c r d (s≤s z≤n)))))

  pushMoveTake : (x c r w : Nat) →
    N.P.global rules (st 67 c r (1 + x) w) ≡ just (80 , (st 70 c (1 + r) x w))
  pushMoveTake x c r w rewrite N.K.consumePlus 1 x = refl

  pushMoveFallback : (rem c r w : Nat) → rem < 1 →
    N.P.global rules (st 67 c r rem w) ≡ just (82 , (st 71 c r rem w))
  pushMoveFallback rem c r w small rewrite N.K.consumeBelow 1 rem small = refl

  pushMoveRaw : (m rem c r w : Nat) → rem < 1 →
    E.Interior (st 67 c r (m * 1 + rem) w) (A.double (suc m)) (ords 80 m) (st 69 c (m * 1 + r) rem w)
  pushMoveRaw zero rem c r w small =
    E.tick refl (pushMoveFallback rem c r w small) (E.tick refl refl (E.end _))
  pushMoveRaw (suc m) rem c r w small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) r =
    E.tick refl (pushMoveTake (m * 1 + rem) c r w)
      (E.tick refl refl (pushMoveRaw m rem c (1 + r) w small))

  pushMove : (m c r w : Nat) → Path (st 67 c r m w) (st 69 c (m + r) zero w)
  pushMove m c r w = A.double (suc m) , (ords 80 m ,
    (subst (λ t → E.Interior (st 67 c r m w) (A.double (suc m)) (ords 80 m) t)
        (cong (λ x → (st 69 c (x + r) zero w)) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 80 m) (st 69 c (m * 1 + r) zero w))
        (cong (λ x → (st 67 c r x w)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (pushMoveRaw m zero c r w (s≤s z≤n)))))

  clearCurrentTake : (x r d w : Nat) →
    N.P.global rules (st 102 (1 + x) r d w) ≡ just (126 , (st 106 x r d w))
  clearCurrentTake x r d w rewrite N.K.consumePlus 1 x = refl

  clearCurrentFallback : (rem r d w : Nat) → rem < 1 →
    N.P.global rules (st 102 rem r d w) ≡ just (128 , (st 107 rem r d w))
  clearCurrentFallback rem r d w small rewrite N.K.consumeBelow 1 rem small = refl

  clearCurrentRaw : (m rem r d w : Nat) → rem < 1 →
    E.Interior (st 102 (m * 1 + rem) r d w) (A.double (suc m)) (ords 126 m) (st 105 rem r d w)
  clearCurrentRaw zero rem r d w small =
    E.tick refl (clearCurrentFallback rem r d w small) (E.tick refl refl (E.end _))
  clearCurrentRaw (suc m) rem r d w small
    rewrite +-assoc 1 (m * 1) rem =
    E.tick refl (clearCurrentTake (m * 1 + rem) r d w)
      (E.tick refl refl (clearCurrentRaw m rem r d w small))

  clearCurrent : (m r d w : Nat) → Path (st 102 m r d w) (st 105 zero r d w)
  clearCurrent m r d w = A.double (suc m) , (ords 126 m ,
    (subst (λ v → E.Interior v (A.double (suc m)) (ords 126 m) (st 105 zero r d w))
        (cong (λ x → (st 102 x r d w)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (clearCurrentRaw m zero r d w (s≤s z≤n))))

  popQuotTake : (x c d w : Nat) →
    N.P.global rules (st 108 c (3 + x) d w) ≡ just (132 , (st 114 c x d (1 + w)))
  popQuotTake x c d w rewrite N.K.consumePlus 3 x = refl

  popQuotFallback : (rem c d w : Nat) → rem < 3 →
    N.P.global rules (st 108 c rem d w) ≡ just (134 , (st 115 c rem d w))
  popQuotFallback rem c d w small rewrite N.K.consumeBelow 3 rem small = refl

  popQuotRaw : (m rem c d w : Nat) → rem < 3 →
    E.Interior (st 108 c (m * 3 + rem) d w) (A.double (suc m)) (ords 132 m) (st 113 c rem d (m * 1 + w))
  popQuotRaw zero rem c d w small =
    E.tick refl (popQuotFallback rem c d w small) (E.tick refl refl (E.end _))
  popQuotRaw (suc m) rem c d w small
    rewrite +-assoc 3 (m * 3) rem | swapAccum 1 (m * 1) w =
    E.tick refl (popQuotTake (m * 3 + rem) c d w)
      (E.tick refl refl (popQuotRaw m rem c d (1 + w) small))

  popRemTake : (x c d w : Nat) →
    N.P.global rules (st 113 c (1 + x) d w) ≡ just (136 , (st 117 c x (1 + d) w))
  popRemTake x c d w rewrite N.K.consumePlus 1 x = refl

  popRemFallback : (rem c d w : Nat) → rem < 1 →
    N.P.global rules (st 113 c rem d w) ≡ just (138 , (st 118 c rem d w))
  popRemFallback rem c d w small rewrite N.K.consumeBelow 1 rem small = refl

  popRemRaw : (m rem c d w : Nat) → rem < 1 →
    E.Interior (st 113 c (m * 1 + rem) d w) (A.double (suc m)) (ords 136 m) (st 116 c rem (m * 1 + d) w)
  popRemRaw zero rem c d w small =
    E.tick refl (popRemFallback rem c d w small) (E.tick refl refl (E.end _))
  popRemRaw (suc m) rem c d w small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) d =
    E.tick refl (popRemTake (m * 1 + rem) c d w)
      (E.tick refl refl (popRemRaw m rem c (1 + d) w small))

  popRem : (m c d w : Nat) → Path (st 113 c m d w) (st 116 c zero (m + d) w)
  popRem m c d w = A.double (suc m) , (ords 136 m ,
    (subst (λ t → E.Interior (st 113 c m d w) (A.double (suc m)) (ords 136 m) t)
        (cong (λ x → (st 116 c zero (x + d) w)) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 136 m) (st 116 c zero (m * 1 + d) w))
        (cong (λ x → (st 113 c x d w)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (popRemRaw m zero c d w (s≤s z≤n)))))

  popBackTake : (x c r d : Nat) →
    N.P.global rules (st 116 c r d (1 + x)) ≡ just (140 , (st 120 c (1 + r) d x))
  popBackTake x c r d rewrite N.K.consumePlus 1 x = refl

  popBackFallback : (rem c r d : Nat) → rem < 1 →
    N.P.global rules (st 116 c r d rem) ≡ just (142 , (st 121 c r d rem))
  popBackFallback rem c r d small rewrite N.K.consumeBelow 1 rem small = refl

  popBackRaw : (m rem c r d : Nat) → rem < 1 →
    E.Interior (st 116 c r d (m * 1 + rem)) (A.double (suc m)) (ords 140 m) (st 119 c (m * 1 + r) d rem)
  popBackRaw zero rem c r d small =
    E.tick refl (popBackFallback rem c r d small) (E.tick refl refl (E.end _))
  popBackRaw (suc m) rem c r d small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) r =
    E.tick refl (popBackTake (m * 1 + rem) c r d)
      (E.tick refl refl (popBackRaw m rem c (1 + r) d small))

  popBack : (m c r d : Nat) → Path (st 116 c r d m) (st 119 c (m + r) d zero)
  popBack m c r d = A.double (suc m) , (ords 140 m ,
    (subst (λ t → E.Interior (st 116 c r d m) (A.double (suc m)) (ords 140 m) t)
        (cong (λ x → (st 119 c (x + r) d zero)) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 140 m) (st 119 c (m * 1 + r) d zero))
        (cong (λ x → (st 116 c r d x)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (popBackRaw m zero c r d (s≤s z≤n)))))

  oneScaleOutTake : (x r d w : Nat) →
    N.P.global rules (st 110 (1 + x) r d w) ≡ just (150 , (st 126 x r d (2 + w)))
  oneScaleOutTake x r d w rewrite N.K.consumePlus 1 x = refl

  oneScaleOutFallback : (rem r d w : Nat) → rem < 1 →
    N.P.global rules (st 110 rem r d w) ≡ just (152 , (st 127 rem r d w))
  oneScaleOutFallback rem r d w small rewrite N.K.consumeBelow 1 rem small = refl

  oneScaleOutRaw : (m rem r d w : Nat) → rem < 1 →
    E.Interior (st 110 (m * 1 + rem) r d w) (A.double (suc m)) (ords 150 m) (st 125 rem r d (m * 2 + w))
  oneScaleOutRaw zero rem r d w small =
    E.tick refl (oneScaleOutFallback rem r d w small) (E.tick refl refl (E.end _))
  oneScaleOutRaw (suc m) rem r d w small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 2 (m * 2) w =
    E.tick refl (oneScaleOutTake (m * 1 + rem) r d w)
      (E.tick refl refl (oneScaleOutRaw m rem r d (2 + w) small))

  oneScaleOut : (m r d w : Nat) → Path (st 110 m r d w) (st 125 zero r d (m * 2 + w))
  oneScaleOut m r d w = A.double (suc m) , (ords 150 m ,
    (subst (λ v → E.Interior v (A.double (suc m)) (ords 150 m) (st 125 zero r d (m * 2 + w)))
        (cong (λ x → (st 110 x r d w)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (oneScaleOutRaw m zero r d w (s≤s z≤n))))

  oneScaleBackTake : (x c r d : Nat) →
    N.P.global rules (st 125 c r d (1 + x)) ≡ just (154 , (st 129 (1 + c) r d x))
  oneScaleBackTake x c r d rewrite N.K.consumePlus 1 x = refl

  oneScaleBackFallback : (rem c r d : Nat) → rem < 1 →
    N.P.global rules (st 125 c r d rem) ≡ just (156 , (st 130 c r d rem))
  oneScaleBackFallback rem c r d small rewrite N.K.consumeBelow 1 rem small = refl

  oneScaleBackRaw : (m rem c r d : Nat) → rem < 1 →
    E.Interior (st 125 c r d (m * 1 + rem)) (A.double (suc m)) (ords 154 m) (st 128 (m * 1 + c) r d rem)
  oneScaleBackRaw zero rem c r d small =
    E.tick refl (oneScaleBackFallback rem c r d small) (E.tick refl refl (E.end _))
  oneScaleBackRaw (suc m) rem c r d small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) c =
    E.tick refl (oneScaleBackTake (m * 1 + rem) c r d)
      (E.tick refl refl (oneScaleBackRaw m rem (1 + c) r d small))

  oneScaleBack : (m c r d : Nat) → Path (st 125 c r d m) (st 128 (m + c) r d zero)
  oneScaleBack m c r d = A.double (suc m) , (ords 154 m ,
    (subst (λ t → E.Interior (st 125 c r d m) (A.double (suc m)) (ords 154 m) t)
        (cong (λ x → (st 128 (x + c) r d zero)) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 154 m) (st 128 (m * 1 + c) r d zero))
        (cong (λ x → (st 125 c r d x)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (oneScaleBackRaw m zero c r d (s≤s z≤n)))))

  zeroScaleOutTake : (x r d w : Nat) →
    N.P.global rules (st 111 (1 + x) r d w) ≡ just (160 , (st 133 x r d (2 + w)))
  zeroScaleOutTake x r d w rewrite N.K.consumePlus 1 x = refl

  zeroScaleOutFallback : (rem r d w : Nat) → rem < 1 →
    N.P.global rules (st 111 rem r d w) ≡ just (162 , (st 134 rem r d w))
  zeroScaleOutFallback rem r d w small rewrite N.K.consumeBelow 1 rem small = refl

  zeroScaleOutRaw : (m rem r d w : Nat) → rem < 1 →
    E.Interior (st 111 (m * 1 + rem) r d w) (A.double (suc m)) (ords 160 m) (st 132 rem r d (m * 2 + w))
  zeroScaleOutRaw zero rem r d w small =
    E.tick refl (zeroScaleOutFallback rem r d w small) (E.tick refl refl (E.end _))
  zeroScaleOutRaw (suc m) rem r d w small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 2 (m * 2) w =
    E.tick refl (zeroScaleOutTake (m * 1 + rem) r d w)
      (E.tick refl refl (zeroScaleOutRaw m rem r d (2 + w) small))

  zeroScaleOut : (m r d w : Nat) → Path (st 111 m r d w) (st 132 zero r d (m * 2 + w))
  zeroScaleOut m r d w = A.double (suc m) , (ords 160 m ,
    (subst (λ v → E.Interior v (A.double (suc m)) (ords 160 m) (st 132 zero r d (m * 2 + w)))
        (cong (λ x → (st 111 x r d w)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (zeroScaleOutRaw m zero r d w (s≤s z≤n))))

  zeroScaleBackTake : (x c r d : Nat) →
    N.P.global rules (st 132 c r d (1 + x)) ≡ just (164 , (st 136 (1 + c) r d x))
  zeroScaleBackTake x c r d rewrite N.K.consumePlus 1 x = refl

  zeroScaleBackFallback : (rem c r d : Nat) → rem < 1 →
    N.P.global rules (st 132 c r d rem) ≡ just (166 , (st 137 c r d rem))
  zeroScaleBackFallback rem c r d small rewrite N.K.consumeBelow 1 rem small = refl

  zeroScaleBackRaw : (m rem c r d : Nat) → rem < 1 →
    E.Interior (st 132 c r d (m * 1 + rem)) (A.double (suc m)) (ords 164 m) (st 135 (m * 1 + c) r d rem)
  zeroScaleBackRaw zero rem c r d small =
    E.tick refl (zeroScaleBackFallback rem c r d small) (E.tick refl refl (E.end _))
  zeroScaleBackRaw (suc m) rem c r d small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) c =
    E.tick refl (zeroScaleBackTake (m * 1 + rem) c r d)
      (E.tick refl refl (zeroScaleBackRaw m rem (1 + c) r d small))

  zeroScaleBack : (m c r d : Nat) → Path (st 132 c r d m) (st 135 (m + c) r d zero)
  zeroScaleBack m c r d = A.double (suc m) , (ords 164 m ,
    (subst (λ t → E.Interior (st 132 c r d m) (A.double (suc m)) (ords 164 m) t)
        (cong (λ x → (st 135 (x + c) r d zero)) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 164 m) (st 135 (m * 1 + c) r d zero))
        (cong (λ x → (st 132 c r d x)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (zeroScaleBackRaw m zero c r d (s≤s z≤n)))))

  -- The loop control is revisited during the quotient drain. Only
  -- the full state with work/digit zero is a semantic iteration head.
  rankSplit : (rank q t : Nat) → G.T.pop rank ≡ (q , t) → rank ≡ q * 3 + t
  rankSplit rank q t eq =
    trans (sym (G.T.pushPop rank))
      (trans (cong (λ x → G.T.push (proj₁ x) (proj₂ x)) eq) (+-comm t (q * 3)))

  quotient : (q t c : Nat) → t < 3 →
    Path (st 108 c (q * 3 + t) zero zero) (st 113 c t zero q)
  quotient q t c small = A.double (suc q) , (ords 132 q ,
    subst (λ v → E.Interior (st 108 c (q * 3 + t) zero zero)
      (A.double (suc q)) (ords 132 q) v)
      (cong (λ x → st 113 c t zero x)
        (trans (+-identityʳ (q * 1)) (*-identityʳ q)))
      (popQuotRaw q t c zero zero small))

  division : (rank q t c : Nat) → t < 3 →
    G.T.pop rank ≡ (q , t) →
    Path (st 108 c rank zero zero) (st 119 c q t zero)
  division rank q t c small eq =
    subst (λ x → Path (st 108 c x zero zero) (st 119 c q t zero))
      (sym (rankSplit rank q t eq))
      (joinPath (quotient q t c small)
        (joinPath
          (subst (λ x → Path (st 113 c t zero q) (st 116 c zero x q))
            (+-identityʳ t) (popRem t c zero q))
          (subst (λ x → Path (st 116 c zero t q) (st 119 c x t zero))
            (+-identityʳ q) (popBack q c zero t))))

  oneBranch : (q c : Nat) →
    Path (st 119 c q 2 zero) (st 108 (G.B.push c 1) q zero zero)
  oneBranch q c =
    joinPath (2 , (144 ∷ 145 ∷ [], E.tick refl refl (E.tick refl refl (E.end _))))
      (joinPath
        (subst (λ x → Path (st 110 c q zero zero) (st 125 zero q zero x))
          (+-identityʳ (c * 2)) (oneScaleOut c q zero zero))
        (joinPath
          (subst (λ x → Path (st 125 zero q zero (c * 2)) (st 128 x q zero zero))
            (+-identityʳ (c * 2)) (oneScaleBack (c * 2) zero q zero))
          (2 , (158 ∷ 159 ∷ [], E.tick refl refl (E.tick refl refl (E.end _))))))

  zeroBranch : (q c : Nat) →
    Path (st 119 c q 1 zero) (st 108 (G.B.push c 0) q zero zero)
  zeroBranch q c =
    joinPath (2 , (146 ∷ 147 ∷ [], E.tick refl refl (E.tick refl refl (E.end _))))
      (joinPath
        (subst (λ x → Path (st 111 c q zero zero) (st 132 zero q zero x))
          (+-identityʳ (c * 2)) (zeroScaleOut c q zero zero))
        (joinPath
          (subst (λ x → Path (st 132 zero q zero (c * 2)) (st 135 x q zero zero))
            (+-identityʳ (c * 2)) (zeroScaleBack (c * 2) zero q zero))
          (2 , (168 ∷ 169 ∷ [], E.tick refl refl (E.tick refl refl (E.end _))))))

  loopState : Nat → Nat → N.State
  loopState rank acc = st 108 acc rank zero zero

  exitState : Nat → Nat → N.State
  exitState rank acc = st 109 acc rank zero zero

  bitStage : (rank acc rest : Nat) (b : G.Bit) →
    G.T.pop rank ≡ (rest , G.trit b) →
    Path (loopState rank acc) (loopState rest (G.B.push acc (G.bit b)))
  bitStage rank acc rest G.bit0 eq =
    joinPath (division rank rest 1 acc (G.tritBound G.bit0) eq) (zeroBranch rest acc)
  bitStage rank acc rest G.bit1 eq =
    joinPath (division rank rest 2 acc (G.tritBound G.bit1) eq) (oneBranch rest acc)

  delimiterStage : (rank acc rest : Nat) → G.T.pop rank ≡ (rest , zero) →
    Path (loopState rank acc) (exitState rest acc)
  delimiterStage rank acc rest eq =
    joinPath (division rank rest zero acc (s≤s z≤n) eq)
      (2 , (148 ∷ 149 ∷ [], E.tick refl refl (E.tick refl refl (E.end _))))

  module Actual = Ambient.Pop loopState exitState bitStage delimiterStage

  popLoop : (rank generation : Nat) →
    Path (loopState (G.packNatural rank generation) zero) (exitState rank generation)
  popLoop = Actual.exactNatural

  popGeneration : (current rank generation : Nat) →
    Path (st 102 current (G.packNatural rank generation) zero zero)
      (exitState rank generation)
  popGeneration current rank generation =
    joinPath (clearCurrent current (G.packNatural rank generation) zero zero)
      (joinPath
        (2 , (130 ∷ 131 ∷ [], E.tick refl refl (E.tick refl refl (E.end _))))
        (popLoop rank generation))


  -- Push digit: retain the entire current generation during the
  -- positive guard, then divide by two through the actual three drains.
  binarySplit : (g q t : Nat) → G.B.pop g ≡ (q , t) → g ≡ q * 2 + t
  binarySplit g q t eq =
    trans (sym (G.B.pushPop g))
      (trans (cong (λ x → G.B.push (proj₁ x) (proj₂ x)) eq) (+-comm t (q * 2)))

  pushGuard : (rank g : Nat) → (Σ Nat (λ n → g ≡ suc n)) →
    Path (st 46 g rank zero zero) (st 47 g rank zero zero)
  pushGuard rank .(suc n) (n , refl) =
    2 , (54 ∷ 55 ∷ [], E.tick refl refl (E.tick refl refl (E.end _)))

  binaryQuotient : (q t rank : Nat) → t < 2 →
    Path (st 47 (q * 2 + t) rank zero zero) (st 52 t rank zero q)
  binaryQuotient q t rank small = A.double (suc q) , (ords 58 q ,
    subst (λ v → E.Interior (st 47 (q * 2 + t) rank zero zero)
      (A.double (suc q)) (ords 58 q) v)
      (cong (λ x → st 52 t rank zero x)
        (trans (+-identityʳ (q * 1)) (*-identityʳ q)))
      (pushDigitQuotRaw q t rank zero zero small))

  binaryDivision : (g q t rank : Nat) → t < 2 →
    G.B.pop g ≡ (q , t) →
    Path (st 47 g rank zero zero) (st 58 q rank t zero)
  binaryDivision g q t rank small eq =
    subst (λ x → Path (st 47 x rank zero zero) (st 58 q rank t zero))
      (sym (binarySplit g q t eq))
      (joinPath (binaryQuotient q t rank small)
        (joinPath
          (subst (λ x → Path (st 52 t rank zero q) (st 55 zero rank x q))
            (+-identityʳ t) (pushDigitRem t rank zero q))
          (subst (λ x → Path (st 55 zero rank t q) (st 58 x rank t zero))
            (+-identityʳ q) (pushDigitBack q zero rank t))))

  -- Scale rank by three, append one, then move the actual remainder
  -- bit. The final pair returns to a clean semantic iteration head.
  appendDigit : (rank q t : Nat) →
    Path (st 58 q rank t zero) (st 46 q (G.T.push rank (suc t)) zero zero)
  appendDigit rank q t =
    joinPath
      (subst (λ x → Path (st 58 q rank t zero) (st 61 q zero t x))
        (+-identityʳ (rank * 3)) (pushScaleOut rank q t zero))
      (joinPath
        (subst (λ x → Path (st 61 q zero t (rank * 3)) (st 64 q x t zero))
          (+-identityʳ (rank * 3)) (pushScaleBack (rank * 3) q zero t))
        (joinPath
          (2 , (78 ∷ 79 ∷ [], E.tick refl refl (E.tick refl refl (E.end _))))
          (joinPath
            (subst (λ x → Path (st 67 q (suc (rank * 3)) t zero) (st 69 q x zero zero))
              (+-suc t (rank * 3)) (pushMove t q (suc (rank * 3)) zero))
            (2 , (84 ∷ 85 ∷ [], E.tick refl refl (E.tick refl refl (E.end _)))))))

  pushLoopState : Nat → Nat → N.State
  pushLoopState rank g = st 46 g rank zero zero

  pushExitState : Nat → N.State
  pushExitState rank = st 48 zero rank zero zero

  pushBitStage : (rank g rest : Nat) (b : G.Bit) →
    (Σ Nat (λ n → g ≡ suc n)) →
    G.B.pop g ≡ (rest , G.bit b) →
    Path (pushLoopState rank g) (pushLoopState (G.T.push rank (G.trit b)) rest)
  pushBitStage rank g rest b positive eq =
    joinPath (pushGuard rank g positive)
      (joinPath (binaryDivision g rest (G.bit b) rank (G.bitBound b) eq)
        (appendDigit rank rest (G.bit b)))

  pushZeroStage : (rank : Nat) →
    Path (pushLoopState rank zero) (pushExitState rank)
  pushZeroStage rank =
    2 , (56 ∷ 57 ∷ [], E.tick refl refl (E.tick refl refl (E.end _)))

  module ActualPush = Ambient.Push pushLoopState pushExitState pushBitStage pushZeroStage

  pushLoop : (rank generation : Nat) →
    Path (pushLoopState (G.T.push rank zero) generation)
      (pushExitState (G.packNatural rank generation))
  pushLoop = ActualPush.exactNatural

  pushDelimiter : (rank generation : Nat) →
    Path (st 37 generation rank zero zero)
      (pushLoopState (G.T.push rank zero) generation)
  pushDelimiter rank generation =
    joinPath
      (subst (λ x → Path (st 37 generation rank zero zero) (st 40 generation zero zero x))
        (+-identityʳ (rank * 3)) (pushDelimiterOut rank generation zero zero))
      (joinPath
        (subst (λ x → Path (st 40 generation zero zero (rank * 3)) (st 43 generation x zero zero))
          (+-identityʳ (rank * 3)) (pushDelimiterBack (rank * 3) generation zero zero))
        (2 , (52 ∷ 53 ∷ [], E.tick refl refl (E.tick refl refl (E.end _)))))

  -- Fresh issuance uses the actual copyAdd and monotone increment.
  -- Its next-generation lane is explicitly varying, unlike the
  -- preceding digit loops, which preserve it definitionally.
  issueState : Nat → Nat → Nat → Nat → Nat → N.State
  issueState pc c r w n = pc , (reg v∷ wrap v∷ effect v∷ zero v∷ zero v∷ zero v∷
    stack v∷ w v∷ arg v∷ zero v∷ c v∷ n v∷ r v∷ zero v∷ v[])

  issueCapture : (n c r w : Nat) →
    E.Interior (issueState 48 c r w n) (A.double (suc n)) (ords 86 n)
      (issueState 73 (n + c) r (n + w) zero)
  issueCapture zero c r w = E.tick refl refl (E.tick refl refl (E.end _))
  issueCapture (suc n) c r w =
    E.tick refl refl (E.tick refl refl
      (subst (λ t → E.Interior (issueState 48 (suc c) r (suc w) n)
        (A.double (suc n)) (ords 86 n) t)
        (cong₂ (λ x y → issueState 73 x r y zero) (+-suc n c) (+-suc n w))
        (issueCapture n (suc c) r (suc w))))

  issueRestore : (w c r n : Nat) →
    E.Interior (issueState 73 c r w n) (A.double (suc w)) (ords 90 w)
      (issueState 76 c r zero (w + n))
  issueRestore zero c r n = E.tick refl refl (E.tick refl refl (E.end _))
  issueRestore (suc w) c r n =
    E.tick refl refl (E.tick refl refl
      (subst (λ t → E.Interior (issueState 73 c r w (suc n))
        (A.double (suc w)) (ords 90 w) t)
        (cong (λ x → issueState 76 c r zero x) (+-suc w n))
        (issueRestore w c r (suc n))))

  issueFresh : (rank : Nat) →
    Path (pushExitState rank) (issueState 79 nextGen rank zero (suc nextGen))
  issueFresh rank =
    joinPath
      (A.double (suc nextGen) , (ords 86 nextGen ,
        subst (λ t → E.Interior (issueState 48 zero rank zero nextGen)
          (A.double (suc nextGen)) (ords 86 nextGen) t)
          (cong₂ (λ c w → issueState 73 c rank w zero)
            (+-identityʳ nextGen) (+-identityʳ nextGen))
          (issueCapture nextGen zero rank zero)))
      (joinPath
        (A.double (suc nextGen) , (ords 90 nextGen ,
          subst (λ t → E.Interior (issueState 73 nextGen rank nextGen zero)
            (A.double (suc nextGen)) (ords 90 nextGen) t)
            (cong (λ n → issueState 76 nextGen rank zero n) (+-identityʳ nextGen))
            (issueRestore nextGen nextGen rank zero)))
        (2 , (94 ∷ 95 ∷ [], E.tick refl refl (E.tick refl refl (E.end _)))))

  -- Complete actual pushGeneration submacro, including delimiter and
  -- issuance. The ordinary frame rank and all public lanes are carried.
  pushGeneration : (rank generation : Nat) →
    Path (st 37 generation rank zero zero)
      (issueState 79 nextGen (G.packNatural rank generation) zero (suc nextGen))
  pushGeneration rank generation =
    joinPath (pushDelimiter rank generation)
      (joinPath (pushLoop rank generation) (issueFresh (G.packNatural rank generation)))

  -- Direct original-clock witness and ordinal word are retained by
  -- Path, with no separate assumed loop endpoint.
  pathRun : ∀ {v t} → Path v t →
    Σ Nat (λ n → A.run n E.scan v ≡ just t)
  pathRun (n , (os , p)) = n , interiorRun p
    where
    interiorRun : ∀ {v t n os} → E.Interior v n os t → A.run n E.scan v ≡ just t
    interiorRun (E.end v) = refl
    interiorRun (E.tick {v = v} inside chosen rest) rewrite chosen = interiorRun rest


-- Whole source admission / frame / epoch / return path on the SAME
-- 176-row numeric table. The variable chart carries every lane;
-- only the two public observation lanes are module parameters.
module Whole (wrap effect : Nat) where
  module Base = Fixture zero wrap effect zero zero zero
  module N = Base.N
  module E = Base.E
  module APath = Base.Ambient
  module G = A.GenerationWord
  module R = A.Radix 255
  open APath using (Path; joinPath)
  open Base using (ords; swapAccum)

  st : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → N.State
  st pc x s w a c n r = pc , (x v∷ wrap v∷ effect v∷ zero v∷ zero v∷ zero v∷
    s v∷ w v∷ a v∷ zero v∷ c v∷ n v∷ r v∷ zero v∷ v[])

  captureArgTake : (j s w a c n r : Nat) →
    N.P.global Base.rules (st 32 (1 + j) s w a c n r) ≡ just (36 , (st 35 j s (1 + w) (1 + a) c n r))
  captureArgTake j s w a c n r rewrite N.K.consumePlus 1 j = refl

  captureArgLeave : (rem s w a c n r : Nat) → rem < 1 →
    N.P.global Base.rules (st 32 rem s w a c n r) ≡ just (38 , (st 36 rem s w a c n r))
  captureArgLeave rem s w a c n r small rewrite N.K.consumeBelow 1 rem small = refl

  captureArgRaw : (m rem s w a c n r : Nat) → rem < 1 →
    E.Interior (st 32 (m * 1 + rem) s w a c n r)
      (A.double (suc m)) (ords 36 m) (st 34 rem s (m * 1 + w) (m * 1 + a) c n r)
  captureArgRaw zero rem s w a c n r small =
    E.tick refl (captureArgLeave rem s w a c n r small) (E.tick refl refl (E.end _))
  captureArgRaw (suc m) rem s w a c n r small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) w | swapAccum 1 (m * 1) a =
    E.tick refl (captureArgTake (m * 1 + rem) s w a c n r)
      (E.tick refl refl (captureArgRaw m rem s (1 + w) (1 + a) c n r small))

  captureArg : (m s w a c n r : Nat) → Path (st 32 m s w a c n r) (st 34 zero s (m + w) (m + a) c n r)
  captureArg m s w a c n r = A.double (suc m) , (ords 36 m ,
    (subst (λ t → E.Interior (st 32 m s w a c n r) (A.double (suc m)) (ords 36 m) t)
        (cong₂ (λ u v → (st 34 zero s (u + w) (v + a) c n r)) (*-identityʳ m) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 36 m) (st 34 zero s (m * 1 + w) (m * 1 + a) c n r))
        (cong (λ j → (st 32 j s w a c n r)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (captureArgRaw m zero s w a c n r (s≤s z≤n)))))

  restoreArgTake : (j x s a c n r : Nat) →
    N.P.global Base.rules (st 34 x s (1 + j) a c n r) ≡ just (40 , (st 38 (1 + x) s j a c n r))
  restoreArgTake j x s a c n r rewrite N.K.consumePlus 1 j = refl

  restoreArgLeave : (rem x s a c n r : Nat) → rem < 1 →
    N.P.global Base.rules (st 34 x s rem a c n r) ≡ just (42 , (st 39 x s rem a c n r))
  restoreArgLeave rem x s a c n r small rewrite N.K.consumeBelow 1 rem small = refl

  restoreArgRaw : (m rem x s a c n r : Nat) → rem < 1 →
    E.Interior (st 34 x s (m * 1 + rem) a c n r)
      (A.double (suc m)) (ords 40 m) (st 37 (m * 1 + x) s rem a c n r)
  restoreArgRaw zero rem x s a c n r small =
    E.tick refl (restoreArgLeave rem x s a c n r small) (E.tick refl refl (E.end _))
  restoreArgRaw (suc m) rem x s a c n r small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) x =
    E.tick refl (restoreArgTake (m * 1 + rem) x s a c n r)
      (E.tick refl refl (restoreArgRaw m rem (1 + x) s a c n r small))

  restoreArg : (m x s a c n r : Nat) → Path (st 34 x s m a c n r) (st 37 (m + x) s zero a c n r)
  restoreArg m x s a c n r = A.double (suc m) , (ords 40 m ,
    (subst (λ t → E.Interior (st 34 x s m a c n r) (A.double (suc m)) (ords 40 m) t)
        (cong (λ u → (st 37 (u + x) s zero a c n r)) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 40 m) (st 37 (m * 1 + x) s zero a c n r))
        (cong (λ j → (st 34 x s j a c n r)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (restoreArgRaw m zero x s a c n r (s≤s z≤n)))))

  scaleFrameOutTake : (j x w a c n r : Nat) →
    N.P.global Base.rules (st 79 x (1 + j) w a c n r) ≡ just (96 , (st 82 x j (256 + w) a c n r))
  scaleFrameOutTake j x w a c n r rewrite N.K.consumePlus 1 j = refl

  scaleFrameOutLeave : (rem x w a c n r : Nat) → rem < 1 →
    N.P.global Base.rules (st 79 x rem w a c n r) ≡ just (98 , (st 83 x rem w a c n r))
  scaleFrameOutLeave rem x w a c n r small rewrite N.K.consumeBelow 1 rem small = refl

  scaleFrameOutRaw : (m rem x w a c n r : Nat) → rem < 1 →
    E.Interior (st 79 x (m * 1 + rem) w a c n r)
      (A.double (suc m)) (ords 96 m) (st 81 x rem (m * 256 + w) a c n r)
  scaleFrameOutRaw zero rem x w a c n r small =
    E.tick refl (scaleFrameOutLeave rem x w a c n r small) (E.tick refl refl (E.end _))
  scaleFrameOutRaw (suc m) rem x w a c n r small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 256 (m * 256) w =
    E.tick refl (scaleFrameOutTake (m * 1 + rem) x w a c n r)
      (E.tick refl refl (scaleFrameOutRaw m rem x (256 + w) a c n r small))

  scaleFrameOut : (m x w a c n r : Nat) → Path (st 79 x m w a c n r) (st 81 x zero (m * 256 + w) a c n r)
  scaleFrameOut m x w a c n r = A.double (suc m) , (ords 96 m ,
    (subst (λ v → E.Interior v (A.double (suc m)) (ords 96 m) (st 81 x zero (m * 256 + w) a c n r))
        (cong (λ j → (st 79 x j w a c n r)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (scaleFrameOutRaw m zero x w a c n r (s≤s z≤n))))

  scaleFrameBackTake : (j x s a c n r : Nat) →
    N.P.global Base.rules (st 81 x s (1 + j) a c n r) ≡ just (100 , (st 85 x (1 + s) j a c n r))
  scaleFrameBackTake j x s a c n r rewrite N.K.consumePlus 1 j = refl

  scaleFrameBackLeave : (rem x s a c n r : Nat) → rem < 1 →
    N.P.global Base.rules (st 81 x s rem a c n r) ≡ just (102 , (st 86 x s rem a c n r))
  scaleFrameBackLeave rem x s a c n r small rewrite N.K.consumeBelow 1 rem small = refl

  scaleFrameBackRaw : (m rem x s a c n r : Nat) → rem < 1 →
    E.Interior (st 81 x s (m * 1 + rem) a c n r)
      (A.double (suc m)) (ords 100 m) (st 84 x (m * 1 + s) rem a c n r)
  scaleFrameBackRaw zero rem x s a c n r small =
    E.tick refl (scaleFrameBackLeave rem x s a c n r small) (E.tick refl refl (E.end _))
  scaleFrameBackRaw (suc m) rem x s a c n r small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) s =
    E.tick refl (scaleFrameBackTake (m * 1 + rem) x s a c n r)
      (E.tick refl refl (scaleFrameBackRaw m rem x (1 + s) a c n r small))

  scaleFrameBack : (m x s a c n r : Nat) → Path (st 81 x s m a c n r) (st 84 x (m + s) zero a c n r)
  scaleFrameBack m x s a c n r = A.double (suc m) , (ords 100 m ,
    (subst (λ t → E.Interior (st 81 x s m a c n r) (A.double (suc m)) (ords 100 m) t)
        (cong (λ u → (st 84 x (u + s) zero a c n r)) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 100 m) (st 84 x (m * 1 + s) zero a c n r))
        (cong (λ j → (st 81 x s j a c n r)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (scaleFrameBackRaw m zero x s a c n r (s≤s z≤n)))))

  saveRegisterTake : (j s w a c n r : Nat) →
    N.P.global Base.rules (st 84 (1 + j) s w a c n r) ≡ just (104 , (st 88 j (1 + s) w a c n r))
  saveRegisterTake j s w a c n r rewrite N.K.consumePlus 1 j = refl

  saveRegisterLeave : (rem s w a c n r : Nat) → rem < 1 →
    N.P.global Base.rules (st 84 rem s w a c n r) ≡ just (106 , (st 89 rem s w a c n r))
  saveRegisterLeave rem s w a c n r small rewrite N.K.consumeBelow 1 rem small = refl

  saveRegisterRaw : (m rem s w a c n r : Nat) → rem < 1 →
    E.Interior (st 84 (m * 1 + rem) s w a c n r)
      (A.double (suc m)) (ords 104 m) (st 87 rem (m * 1 + s) w a c n r)
  saveRegisterRaw zero rem s w a c n r small =
    E.tick refl (saveRegisterLeave rem s w a c n r small) (E.tick refl refl (E.end _))
  saveRegisterRaw (suc m) rem s w a c n r small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) s =
    E.tick refl (saveRegisterTake (m * 1 + rem) s w a c n r)
      (E.tick refl refl (saveRegisterRaw m rem (1 + s) w a c n r small))

  saveRegister : (m s w a c n r : Nat) → Path (st 84 m s w a c n r) (st 87 zero (m + s) w a c n r)
  saveRegister m s w a c n r = A.double (suc m) , (ords 104 m ,
    (subst (λ t → E.Interior (st 84 m s w a c n r) (A.double (suc m)) (ords 104 m) t)
        (cong (λ u → (st 87 zero (u + s) w a c n r)) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 104 m) (st 87 zero (m * 1 + s) w a c n r))
        (cong (λ j → (st 84 j s w a c n r)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (saveRegisterRaw m zero s w a c n r (s≤s z≤n)))))

  installArgTake : (j x s w c n r : Nat) →
    N.P.global Base.rules (st 90 x s w (1 + j) c n r) ≡ just (110 , (st 93 (1 + x) s w j c n r))
  installArgTake j x s w c n r rewrite N.K.consumePlus 1 j = refl

  installArgLeave : (rem x s w c n r : Nat) → rem < 1 →
    N.P.global Base.rules (st 90 x s w rem c n r) ≡ just (112 , (st 94 x s w rem c n r))
  installArgLeave rem x s w c n r small rewrite N.K.consumeBelow 1 rem small = refl

  installArgRaw : (m rem x s w c n r : Nat) → rem < 1 →
    E.Interior (st 90 x s w (m * 1 + rem) c n r)
      (A.double (suc m)) (ords 110 m) (st 92 (m * 1 + x) s w rem c n r)
  installArgRaw zero rem x s w c n r small =
    E.tick refl (installArgLeave rem x s w c n r small) (E.tick refl refl (E.end _))
  installArgRaw (suc m) rem x s w c n r small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) x =
    E.tick refl (installArgTake (m * 1 + rem) x s w c n r)
      (E.tick refl refl (installArgRaw m rem (1 + x) s w c n r small))

  installArg : (m x s w c n r : Nat) → Path (st 90 x s w m c n r) (st 92 (m + x) s w zero c n r)
  installArg m x s w c n r = A.double (suc m) , (ords 110 m ,
    (subst (λ t → E.Interior (st 90 x s w m c n r) (A.double (suc m)) (ords 110 m) t)
        (cong (λ u → (st 92 (u + x) s w zero c n r)) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 110 m) (st 92 (m * 1 + x) s w zero c n r))
        (cong (λ j → (st 90 x s w j c n r)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (installArgRaw m zero x s w c n r (s≤s z≤n)))))

  captureResultTake : (j s w a c n r : Nat) →
    N.P.global Base.rules (st 98 (1 + j) s w a c n r) ≡ just (122 , (st 103 j s w (1 + a) c n r))
  captureResultTake j s w a c n r rewrite N.K.consumePlus 1 j = refl

  captureResultLeave : (rem s w a c n r : Nat) → rem < 1 →
    N.P.global Base.rules (st 98 rem s w a c n r) ≡ just (124 , (st 104 rem s w a c n r))
  captureResultLeave rem s w a c n r small rewrite N.K.consumeBelow 1 rem small = refl

  captureResultRaw : (m rem s w a c n r : Nat) → rem < 1 →
    E.Interior (st 98 (m * 1 + rem) s w a c n r)
      (A.double (suc m)) (ords 122 m) (st 102 rem s w (m * 1 + a) c n r)
  captureResultRaw zero rem s w a c n r small =
    E.tick refl (captureResultLeave rem s w a c n r small) (E.tick refl refl (E.end _))
  captureResultRaw (suc m) rem s w a c n r small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) a =
    E.tick refl (captureResultTake (m * 1 + rem) s w a c n r)
      (E.tick refl refl (captureResultRaw m rem s w (1 + a) c n r small))

  captureResult : (m s w a c n r : Nat) → Path (st 98 m s w a c n r) (st 102 zero s w (m + a) c n r)
  captureResult m s w a c n r = A.double (suc m) , (ords 122 m ,
    (subst (λ t → E.Interior (st 98 m s w a c n r) (A.double (suc m)) (ords 122 m) t)
        (cong (λ u → (st 102 zero s w (u + a) c n r)) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 122 m) (st 102 zero s w (m * 1 + a) c n r))
        (cong (λ j → (st 98 j s w a c n r)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (captureResultRaw m zero s w a c n r (s≤s z≤n)))))

  clearCalleeTake : (j s w a c n r : Nat) →
    N.P.global Base.rules (st 109 (1 + j) s w a c n r) ≡ just (170 , (st 140 j s w a c n r))
  clearCalleeTake j s w a c n r rewrite N.K.consumePlus 1 j = refl

  clearCalleeLeave : (rem s w a c n r : Nat) → rem < 1 →
    N.P.global Base.rules (st 109 rem s w a c n r) ≡ just (172 , (st 141 rem s w a c n r))
  clearCalleeLeave rem s w a c n r small rewrite N.K.consumeBelow 1 rem small = refl

  clearCalleeRaw : (m rem s w a c n r : Nat) → rem < 1 →
    E.Interior (st 109 (m * 1 + rem) s w a c n r)
      (A.double (suc m)) (ords 170 m) (st 139 rem s w a c n r)
  clearCalleeRaw zero rem s w a c n r small =
    E.tick refl (clearCalleeLeave rem s w a c n r small) (E.tick refl refl (E.end _))
  clearCalleeRaw (suc m) rem s w a c n r small
    rewrite +-assoc 1 (m * 1) rem =
    E.tick refl (clearCalleeTake (m * 1 + rem) s w a c n r)
      (E.tick refl refl (clearCalleeRaw m rem s w a c n r small))

  clearCallee : (m s w a c n r : Nat) → Path (st 109 m s w a c n r) (st 139 zero s w a c n r)
  clearCallee m s w a c n r = A.double (suc m) , (ords 170 m ,
    (subst (λ v → E.Interior v (A.double (suc m)) (ords 170 m) (st 139 zero s w a c n r))
        (cong (λ j → (st 109 j s w a c n r)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (clearCalleeRaw m zero s w a c n r (s≤s z≤n))))

  frameQuotientTake : (j x w a c n r : Nat) →
    N.P.global Base.rules (st 11 x (256 + j) w a c n r) ≡ just (8 , (st 13 x j (1 + w) a c n r))
  frameQuotientTake j x w a c n r rewrite N.K.consumePlus 256 j = refl

  frameQuotientLeave : (rem x w a c n r : Nat) → rem < 256 →
    N.P.global Base.rules (st 11 x rem w a c n r) ≡ just (10 , (st 14 x rem w a c n r))
  frameQuotientLeave rem x w a c n r small rewrite N.K.consumeBelow 256 rem small = refl

  frameQuotientRaw : (m rem x w a c n r : Nat) → rem < 256 →
    E.Interior (st 11 x (m * 256 + rem) w a c n r)
      (A.double (suc m)) (ords 8 m) (st 12 x rem (m * 1 + w) a c n r)
  frameQuotientRaw zero rem x w a c n r small =
    E.tick refl (frameQuotientLeave rem x w a c n r small) (E.tick refl refl (E.end _))
  frameQuotientRaw (suc m) rem x w a c n r small
    rewrite +-assoc 256 (m * 256) rem | swapAccum 1 (m * 1) w =
    E.tick refl (frameQuotientTake (m * 256 + rem) x w a c n r)
      (E.tick refl refl (frameQuotientRaw m rem x (1 + w) a c n r small))

  frameRemainderTake : (j x w a c n r : Nat) →
    N.P.global Base.rules (st 12 x (1 + j) w a c n r) ≡ just (12 , (st 16 (1 + x) j w a c n r))
  frameRemainderTake j x w a c n r rewrite N.K.consumePlus 1 j = refl

  frameRemainderLeave : (rem x w a c n r : Nat) → rem < 1 →
    N.P.global Base.rules (st 12 x rem w a c n r) ≡ just (14 , (st 17 x rem w a c n r))
  frameRemainderLeave rem x w a c n r small rewrite N.K.consumeBelow 1 rem small = refl

  frameRemainderRaw : (m rem x w a c n r : Nat) → rem < 1 →
    E.Interior (st 12 x (m * 1 + rem) w a c n r)
      (A.double (suc m)) (ords 12 m) (st 15 (m * 1 + x) rem w a c n r)
  frameRemainderRaw zero rem x w a c n r small =
    E.tick refl (frameRemainderLeave rem x w a c n r small) (E.tick refl refl (E.end _))
  frameRemainderRaw (suc m) rem x w a c n r small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) x =
    E.tick refl (frameRemainderTake (m * 1 + rem) x w a c n r)
      (E.tick refl refl (frameRemainderRaw m rem (1 + x) w a c n r small))

  frameRemainder : (m x w a c n r : Nat) → Path (st 12 x m w a c n r) (st 15 (m + x) zero w a c n r)
  frameRemainder m x w a c n r = A.double (suc m) , (ords 12 m ,
    (subst (λ t → E.Interior (st 12 x m w a c n r) (A.double (suc m)) (ords 12 m) t)
        (cong (λ u → (st 15 (u + x) zero w a c n r)) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 12 m) (st 15 (m * 1 + x) zero w a c n r))
        (cong (λ j → (st 12 x j w a c n r)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (frameRemainderRaw m zero x w a c n r (s≤s z≤n)))))

  frameRestoreTake : (j x s a c n r : Nat) →
    N.P.global Base.rules (st 15 x s (1 + j) a c n r) ≡ just (16 , (st 19 x (1 + s) j a c n r))
  frameRestoreTake j x s a c n r rewrite N.K.consumePlus 1 j = refl

  frameRestoreLeave : (rem x s a c n r : Nat) → rem < 1 →
    N.P.global Base.rules (st 15 x s rem a c n r) ≡ just (18 , (st 20 x s rem a c n r))
  frameRestoreLeave rem x s a c n r small rewrite N.K.consumeBelow 1 rem small = refl

  frameRestoreRaw : (m rem x s a c n r : Nat) → rem < 1 →
    E.Interior (st 15 x s (m * 1 + rem) a c n r)
      (A.double (suc m)) (ords 16 m) (st 18 x (m * 1 + s) rem a c n r)
  frameRestoreRaw zero rem x s a c n r small =
    E.tick refl (frameRestoreLeave rem x s a c n r small) (E.tick refl refl (E.end _))
  frameRestoreRaw (suc m) rem x s a c n r small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) s =
    E.tick refl (frameRestoreTake (m * 1 + rem) x s a c n r)
      (E.tick refl refl (frameRestoreRaw m rem x (1 + s) a c n r small))

  frameRestore : (m x s a c n r : Nat) → Path (st 15 x s m a c n r) (st 18 x (m + s) zero a c n r)
  frameRestore m x s a c n r = A.double (suc m) , (ords 16 m ,
    (subst (λ t → E.Interior (st 15 x s m a c n r) (A.double (suc m)) (ords 16 m) t)
        (cong (λ u → (st 18 x (u + s) zero a c n r)) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 16 m) (st 18 x (m * 1 + s) zero a c n r))
        (cong (λ j → (st 15 x s j a c n r)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (frameRestoreRaw m zero x s a c n r (s≤s z≤n)))))

  clearCallerDstTake : (j s w a c n r : Nat) →
    N.P.global Base.rules (st 23 (1 + j) s w a c n r) ≡ just (24 , (st 26 j s w a c n r))
  clearCallerDstTake j s w a c n r rewrite N.K.consumePlus 1 j = refl

  clearCallerDstLeave : (rem s w a c n r : Nat) → rem < 1 →
    N.P.global Base.rules (st 23 rem s w a c n r) ≡ just (26 , (st 27 rem s w a c n r))
  clearCallerDstLeave rem s w a c n r small rewrite N.K.consumeBelow 1 rem small = refl

  clearCallerDstRaw : (m rem s w a c n r : Nat) → rem < 1 →
    E.Interior (st 23 (m * 1 + rem) s w a c n r)
      (A.double (suc m)) (ords 24 m) (st 25 rem s w a c n r)
  clearCallerDstRaw zero rem s w a c n r small =
    E.tick refl (clearCallerDstLeave rem s w a c n r small) (E.tick refl refl (E.end _))
  clearCallerDstRaw (suc m) rem s w a c n r small
    rewrite +-assoc 1 (m * 1) rem =
    E.tick refl (clearCallerDstTake (m * 1 + rem) s w a c n r)
      (E.tick refl refl (clearCallerDstRaw m rem s w a c n r small))

  clearCallerDst : (m s w a c n r : Nat) → Path (st 23 m s w a c n r) (st 25 zero s w a c n r)
  clearCallerDst m s w a c n r = A.double (suc m) , (ords 24 m ,
    (subst (λ v → E.Interior v (A.double (suc m)) (ords 24 m) (st 25 zero s w a c n r))
        (cong (λ j → (st 23 j s w a c n r)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (clearCallerDstRaw m zero s w a c n r (s≤s z≤n))))

  installResultTake : (j x s w c n r : Nat) →
    N.P.global Base.rules (st 25 x s w (1 + j) c n r) ≡ just (28 , (st 29 (1 + x) s w j c n r))
  installResultTake j x s w c n r rewrite N.K.consumePlus 1 j = refl

  installResultLeave : (rem x s w c n r : Nat) → rem < 1 →
    N.P.global Base.rules (st 25 x s w rem c n r) ≡ just (30 , (st 30 x s w rem c n r))
  installResultLeave rem x s w c n r small rewrite N.K.consumeBelow 1 rem small = refl

  installResultRaw : (m rem x s w c n r : Nat) → rem < 1 →
    E.Interior (st 25 x s w (m * 1 + rem) c n r)
      (A.double (suc m)) (ords 28 m) (st 28 (m * 1 + x) s w rem c n r)
  installResultRaw zero rem x s w c n r small =
    E.tick refl (installResultLeave rem x s w c n r small) (E.tick refl refl (E.end _))
  installResultRaw (suc m) rem x s w c n r small
    rewrite +-assoc 1 (m * 1) rem | swapAccum 1 (m * 1) x =
    E.tick refl (installResultTake (m * 1 + rem) x s w c n r)
      (E.tick refl refl (installResultRaw m rem (1 + x) s w c n r small))

  installResult : (m x s w c n r : Nat) → Path (st 25 x s w m c n r) (st 28 (m + x) s w zero c n r)
  installResult m x s w c n r = A.double (suc m) , (ords 28 m ,
    (subst (λ t → E.Interior (st 25 x s w m c n r) (A.double (suc m)) (ords 28 m) t)
        (cong (λ u → (st 28 (u + x) s w zero c n r)) (*-identityʳ m))
        (subst (λ v → E.Interior v (A.double (suc m)) (ords 28 m) (st 28 (m * 1 + x) s w zero c n r))
        (cong (λ j → (st 25 x s w j c n r)) (trans (+-identityʳ (m * 1)) (*-identityʳ m)))
        (installResultRaw m zero x s w c n r (s≤s z≤n)))))

  -- Argument capture precedes activation generation issuance.
  callArgument : (x s c n r : Nat) →
    Path (st 32 x s zero zero c n r) (st 37 x s zero x c n r)
  callArgument x s c n r =
    joinPath
      (subst (λ p → Path (st 32 x s zero zero c n r) (st 34 zero s p p c n r))
        (+-identityʳ x) (captureArg x s zero zero c n r))
      (subst (λ p → Path (st 34 zero s x x c n r) (st 37 p s zero x c n r))
        (+-identityʳ x) (restoreArg x zero s x c n r))

  callFrame : (x s c n r : Nat) →
    Path (st 79 x s zero x c n r) (st 87 zero (R.push s x) zero x c n r)
  callFrame x s c n r =
    joinPath
      (subst (λ p → Path (st 79 x s zero x c n r) (st 81 x zero p x c n r))
        (+-identityʳ (s * 256)) (scaleFrameOut s x zero x c n r))
      (joinPath
        (subst (λ p → Path (st 81 x zero (s * 256) x c n r) (st 84 x p zero x c n r))
          (+-identityʳ (s * 256)) (scaleFrameBack (s * 256) x zero x c n r))
        (saveRegister x (s * 256) zero x c n r))

  callExit : (x s c n r : Nat) →
    Path (st 87 zero s zero x c n r) (st 2 x s zero zero c n r)
  callExit x s c n r =
    joinPath (2 , (108 ∷ 109 ∷ [], E.tick refl refl (E.tick refl refl (E.end _))))
      (joinPath
        (subst (λ p → Path (st 90 zero s zero x c n r) (st 92 p s zero zero c n r))
          (+-identityʳ x) (installArg x zero s zero c n r))
        (6 , (114 ∷ 115 ∷ 0 ∷ 1 ∷ 2 ∷ 3 ∷ [],
          E.tick refl refl (E.tick refl refl (E.tick refl refl
            (E.tick refl refl (E.tick refl refl (E.tick refl refl (E.end _)))))))))

  -- Generation witness is reused definitionally on the same rows.
  callBody : (x s c n r : Nat) →
    Path (st 32 x s zero zero c n r)
      (st 2 x (R.push s x) zero zero n (suc n) (G.packNatural r c))
  callBody x s c n r =
    joinPath (callArgument x s c n r)
      (joinPath (F.pushGeneration r c)
        (joinPath (callFrame x s n (suc n) (G.packNatural r c))
          (callExit x (R.push s x) n (suc n) (G.packNatural r c))))
    where
    module F = Fixture x wrap effect s x n

  callMacro : (x s c n r : Nat) →
    Σ Nat (λ k → Σ (List Nat) (λ os →
      E.LocalMacro (st 0 x s zero zero c n r) k os
        (st 2 x (R.push s x) zero zero n (suc n) (G.packNatural r c))))
  callMacro x s c n r with callBody x s c n r
  ... | k , (os , p) = suc (suc k) , (34 ∷ 35 ∷ os ,
    E.enterInterior refl refl (E.tick refl refl p) refl)

  -- Return guard requires a genuinely nonempty rank. The old caller
  -- word is restored by division, then the callee result replaces it.
  returnCapture : (x s c n r : Nat) →
    Path (st 98 x s zero zero c n r) (st 102 zero s zero x c n r)
  returnCapture x s c n r =
    subst (λ p → Path (st 98 x s zero zero c n r) (st 102 zero s zero p c n r))
      (+-identityʳ x) (captureResult x s zero zero c n r)

  returnFrame : (saved s result c n r : Nat) → saved < 256 →
    Path (st 11 zero (R.push s saved) zero result c n r)
      (st 18 saved s zero result c n r)
  returnFrame saved s result c n r small =
    subst (λ q → Path (st 11 zero q zero result c n r) (st 18 saved s zero result c n r))
      (+-comm (s * 256) saved)
      (joinPath
        (A.double (suc s) , (ords 8 s ,
          subst (λ t → E.Interior (st 11 zero (s * 256 + saved) zero result c n r)
            (A.double (suc s)) (ords 8 s) t)
            (cong (λ p → st 12 zero saved p result c n r)
              (trans (+-identityʳ (s * 1)) (*-identityʳ s)))
            (frameQuotientRaw s saved zero zero result c n r small)))
        (joinPath
          (subst (λ p → Path (st 12 zero saved s result c n r) (st 15 p zero s result c n r))
            (+-identityʳ saved) (frameRemainder saved zero s result c n r))
          (subst (λ p → Path (st 15 saved zero s result c n r) (st 18 saved p zero result c n r))
            (+-identityʳ s) (frameRestore s saved zero result c n r))))

  returnExit : (saved s result c n r : Nat) →
    Path (st 18 saved s zero result c n r) (st 1 result s zero zero c n r)
  returnExit saved s result c n r =
    joinPath (2 , (22 ∷ 23 ∷ [], E.tick refl refl (E.tick refl refl (E.end _))))
      (joinPath (clearCallerDst saved s zero result c n r)
        (joinPath
          (subst (λ p → Path (st 25 zero s zero result c n r) (st 28 p s zero zero c n r))
            (+-identityʳ result) (installResult result zero s zero c n r))
          (6 , (32 ∷ 33 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ [],
            E.tick refl refl (E.tick refl refl (E.tick refl refl
              (E.tick refl refl (E.tick refl refl (E.tick refl refl (E.end _))))))))))

  returnBody : (result saved s current next rank caller : Nat) → saved < 256 →
    Path (st 98 result (R.push s saved) zero zero current next (G.packNatural rank caller))
      (st 1 result s zero zero caller next rank)
  returnBody result saved s current next rank caller small =
    joinPath (returnCapture result (R.push s saved) current next (G.packNatural rank caller))
      (joinPath (F.popGeneration current rank caller)
        (joinPath (clearCallee zero (R.push s saved) zero result caller next rank)
          (joinPath (2 , (174 ∷ 175 ∷ [], E.tick refl refl (E.tick refl refl (E.end _))))
            (joinPath (returnFrame saved s result caller next rank small)
              (returnExit saved s result caller next rank)))))
    where
    module F = Fixture zero wrap effect (R.push s saved) result next

  -- Explicit nonempty stack guard decomposition. The relation below
  -- uses the root sentinel, so every saved byte yields rank >= 256.
  returnMacro : (result saved s current next rank caller extra : Nat) →
    saved < 256 → R.push s saved ≡ 3 + extra →
    Σ Nat (λ k → Σ (List Nat) (λ os →
      E.LocalMacro (st 2 result (R.push s saved) zero zero current next (G.packNatural rank caller)) k os
        (st 1 result s zero zero caller next rank)))
  returnMacro result saved s current next rank caller extra small eq
    with returnBody result saved s current next rank caller small
  ... | k , (os , p) = suc (suc k) , (118 ∷ 119 ∷ os ,
    E.enterInterior refl first (E.tick refl second p) refl)
    where
    first : N.P.global Base.rules
      (st 2 result (R.push s saved) zero zero current next (G.packNatural rank caller)) ≡
      just (118 , st 100 result extra zero zero current next (G.packNatural rank caller))
    first rewrite eq | N.K.consumePlus 3 extra = refl
    second : N.P.global Base.rules
      (st 100 result extra zero zero current next (G.packNatural rank caller)) ≡
      just (119 , st 98 result (R.push s saved) zero zero current next (G.packNatural rank caller))
    second rewrite eq = refl

  haltMacro : (x c n r : Nat) →
    E.LocalMacro (st 1 x 1 zero zero c n r) zero [] (st 1 x 1 zero zero c n r)
  haltMacro x c n r = E.zeroBoundary refl refl

  -- The actual three-source-instruction fixture, rooted at sentinel 1.
  -- The complete source state distinguishes live halt from completed
  -- halt, carries the caller byte and generation across return, and
  -- retains the monotone issued counter in the final observation.
  data Source : Set where
    beforeCall : Nat → Source
    insideCall : Nat → Source
    beforeHalt : Nat → Source
    completed : Nat → Source

  status : Source → V.Status
  status (beforeCall x) = V.live
  status (insideCall x) = V.live
  status (beforeHalt x) = V.live
  status (completed x) = V.halted

  step : Source → Source
  step (beforeCall x) = insideCall x
  step (insideCall x) = beforeHalt x
  step (beforeHalt x) = completed x
  step (completed x) = completed x

  chart : Source → N.State
  chart (beforeCall x) = st 0 x 1 zero zero zero 1 1
  chart (insideCall x) = st 2 x (R.push 1 x) zero zero 1 2 (G.packNatural 1 zero)
  chart (beforeHalt x) = st 1 x 1 zero zero zero 2 1
  chart (completed x) = st 1 x 1 zero zero zero 2 1

  byte : Source → Nat
  byte (beforeCall x) = x
  byte (insideCall x) = x
  byte (beforeHalt x) = x
  byte (completed x) = x

  Rel : Source → N.State → Set
  Rel s v = (byte s < 256) × (v ≡ chart s)

  module C = V.Compose Source N.State step E.scan status Rel

  rootRank : (x : Nat) → R.push 1 x ≡ 3 + (253 + x)
  rootRank x = trans (+-comm x 256) (+-assoc 3 253 x)

  pay : (s : Source) (v : N.State) → status s ≡ V.live → Rel s v → C.Macro s v
  pay (beforeCall x) .(chart (beforeCall x)) gate (small , refl) with callMacro x 1 zero 1 1
  ... | k , (os , path) = C.macro k (chart (insideCall x)) (E.runMacro path) (small , refl)
  pay (insideCall x) .(chart (insideCall x)) gate (small , refl)
    with returnMacro x x 1 1 2 1 zero (253 + x) small (rootRank x)
  ... | k , (os , path) = C.macro k (chart (beforeHalt x)) (E.runMacro path) (small , refl)
  pay (beforeHalt x) .(chart (beforeHalt x)) gate (small , refl) =
    C.macro zero (chart (completed x)) (E.runMacro (haltMacro x zero 2 1)) (small , refl)
  pay (completed x) v () related

  module History = C.WithLocal pay

-- Every actual drain block in the inspected Generation table has an
-- inhabited uniform certificate. No per-valuation selection premise.
module GenerationUniformStages where
  module Base = Fixture zero zero zero zero zero zero
  module N = Base.N
  anchor : Vec Nat 14
  anchor = proj₂ (Base.st zero zero zero zero zero)
  privatePort : Nat → Bool
  privatePort q = Base.boundary (q , anchor)

  module D8 = V.UniformNumericDrain 14 255 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))
  module B8 = D8.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) (N.more (λ ()) N.none) 11 13 14 12 8
    Base.rules privatePort anchor
  certificate8 : B8.Certificate
  certificate8 = B8.certificate refl refl refl refl refl refl
  module Stage8 = B8.Checked certificate8

  module D12 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))
  module B12 = D12.Block ((F.zero , 1) ∷ []) (N.more (λ ()) N.none) 12 16 17 15 12
    Base.rules privatePort anchor
  certificate12 : B12.Certificate
  certificate12 = B12.certificate refl refl refl refl refl refl
  module Stage12 = B12.Checked certificate12

  module D16 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))
  module B16 = D16.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 1) ∷ []) (N.more (λ ()) N.none) 15 19 20 18 16
    Base.rules privatePort anchor
  certificate16 : B16.Certificate
  certificate16 = B16.certificate refl refl refl refl refl refl
  module Stage16 = B16.Checked certificate16

  module D24 = V.UniformNumericDrain 14 0 F.zero
  module B24 = D24.Block ([]) N.none 23 26 27 25 24
    Base.rules privatePort anchor
  certificate24 : B24.Certificate
  certificate24 = B24.certificate refl refl refl refl refl refl
  module Stage24 = B24.Checked certificate24

  module D28 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))
  module B28 = D28.Block ((F.zero , 1) ∷ []) (N.more (λ ()) N.none) 25 29 30 28 28
    Base.rules privatePort anchor
  certificate28 : B28.Certificate
  certificate28 = B28.certificate refl refl refl refl refl refl
  module Stage28 = B28.Checked certificate28

  module D36 = V.UniformNumericDrain 14 0 F.zero
  module B36 = D36.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ ((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))) , 1) ∷ []) (N.more (λ ()) (N.more (λ ()) N.none)) 32 35 36 34 36
    Base.rules privatePort anchor
  certificate36 : B36.Certificate
  certificate36 = B36.certificate refl refl refl refl refl refl
  module Stage36 = B36.Checked certificate36

  module D40 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))
  module B40 = D40.Block ((F.zero , 1) ∷ []) (N.more (λ ()) N.none) 34 38 39 37 40
    Base.rules privatePort anchor
  certificate40 : B40.Certificate
  certificate40 = B40.certificate refl refl refl refl refl refl
  module Stage40 = B40.Checked certificate40

  module D44 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))))
  module B44 = D44.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 3) ∷ []) (N.more (λ ()) N.none) 37 41 42 40 44
    Base.rules privatePort anchor
  certificate44 : B44.Certificate
  certificate44 = B44.certificate refl refl refl refl refl refl
  module Stage44 = B44.Checked certificate44

  module D48 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))
  module B48 = D48.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))))) , 1) ∷ []) (N.more (λ ()) N.none) 40 44 45 43 48
    Base.rules privatePort anchor
  certificate48 : B48.Certificate
  certificate48 = B48.certificate refl refl refl refl refl refl
  module Stage48 = B48.Checked certificate48

  module D58 = V.UniformNumericDrain 14 1 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))
  module B58 = D58.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) (N.more (λ ()) N.none) 47 53 54 52 58
    Base.rules privatePort anchor
  certificate58 : B58.Certificate
  certificate58 = B58.certificate refl refl refl refl refl refl
  module Stage58 = B58.Checked certificate58

  module D62 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))
  module B62 = D62.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))))) , 1) ∷ []) (N.more (λ ()) N.none) 52 56 57 55 62
    Base.rules privatePort anchor
  certificate62 : B62.Certificate
  certificate62 = B62.certificate refl refl refl refl refl refl
  module Stage62 = B62.Checked certificate62

  module D66 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))
  module B66 = D66.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))) , 1) ∷ []) (N.more (λ ()) N.none) 55 59 60 58 66
    Base.rules privatePort anchor
  certificate66 : B66.Certificate
  certificate66 = B66.certificate refl refl refl refl refl refl
  module Stage66 = B66.Checked certificate66

  module D70 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))))
  module B70 = D70.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 3) ∷ []) (N.more (λ ()) N.none) 58 62 63 61 70
    Base.rules privatePort anchor
  certificate70 : B70.Certificate
  certificate70 = B70.certificate refl refl refl refl refl refl
  module Stage70 = B70.Checked certificate70

  module D74 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))
  module B74 = D74.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))))) , 1) ∷ []) (N.more (λ ()) N.none) 61 65 66 64 74
    Base.rules privatePort anchor
  certificate74 : B74.Certificate
  certificate74 = B74.certificate refl refl refl refl refl refl
  module Stage74 = B74.Checked certificate74

  module D80 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))))))
  module B80 = D80.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))))) , 1) ∷ []) (N.more (λ ()) N.none) 67 70 71 69 80
    Base.rules privatePort anchor
  certificate80 : B80.Certificate
  certificate80 = B80.certificate refl refl refl refl refl refl
  module Stage80 = B80.Checked certificate80

  module D86 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))))
  module B86 = D86.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ ((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))) , 1) ∷ []) (N.more (λ ()) (N.more (λ ()) N.none)) 48 74 75 73 86
    Base.rules privatePort anchor
  certificate86 : B86.Certificate
  certificate86 = B86.certificate refl refl refl refl refl refl
  module Stage86 = B86.Checked certificate86

  module D90 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))
  module B90 = D90.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))) , 1) ∷ []) (N.more (λ ()) N.none) 73 77 78 76 90
    Base.rules privatePort anchor
  certificate90 : B90.Certificate
  certificate90 = B90.certificate refl refl refl refl refl refl
  module Stage90 = B90.Checked certificate90

  module D96 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))
  module B96 = D96.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 256) ∷ []) (N.more (λ ()) N.none) 79 82 83 81 96
    Base.rules privatePort anchor
  certificate96 : B96.Certificate
  certificate96 = B96.certificate refl refl refl refl refl refl
  module Stage96 = B96.Checked certificate96

  module D100 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))
  module B100 = D100.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 1) ∷ []) (N.more (λ ()) N.none) 81 85 86 84 100
    Base.rules privatePort anchor
  certificate100 : B100.Certificate
  certificate100 = B100.certificate refl refl refl refl refl refl
  module Stage100 = B100.Checked certificate100

  module D104 = V.UniformNumericDrain 14 0 F.zero
  module B104 = D104.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 1) ∷ []) (N.more (λ ()) N.none) 84 88 89 87 104
    Base.rules privatePort anchor
  certificate104 : B104.Certificate
  certificate104 = B104.certificate refl refl refl refl refl refl
  module Stage104 = B104.Checked certificate104

  module D110 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))
  module B110 = D110.Block ((F.zero , 1) ∷ []) (N.more (λ ()) N.none) 90 93 94 92 110
    Base.rules privatePort anchor
  certificate110 : B110.Certificate
  certificate110 = B110.certificate refl refl refl refl refl refl
  module Stage110 = B110.Checked certificate110

  module D122 = V.UniformNumericDrain 14 0 F.zero
  module B122 = D122.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))) , 1) ∷ []) (N.more (λ ()) N.none) 98 103 104 102 122
    Base.rules privatePort anchor
  certificate122 : B122.Certificate
  certificate122 = B122.certificate refl refl refl refl refl refl
  module Stage122 = B122.Checked certificate122

  module D126 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))
  module B126 = D126.Block ([]) N.none 102 106 107 105 126
    Base.rules privatePort anchor
  certificate126 : B126.Certificate
  certificate126 = B126.certificate refl refl refl refl refl refl
  module Stage126 = B126.Checked certificate126

  module D132 = V.UniformNumericDrain 14 2 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))))
  module B132 = D132.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) (N.more (λ ()) N.none) 108 114 115 113 132
    Base.rules privatePort anchor
  certificate132 : B132.Certificate
  certificate132 = B132.certificate refl refl refl refl refl refl
  module Stage132 = B132.Checked certificate132

  module D136 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))))
  module B136 = D136.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))))) , 1) ∷ []) (N.more (λ ()) N.none) 113 117 118 116 136
    Base.rules privatePort anchor
  certificate136 : B136.Certificate
  certificate136 = B136.certificate refl refl refl refl refl refl
  module Stage136 = B136.Checked certificate136

  module D140 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))
  module B140 = D140.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))))) , 1) ∷ []) (N.more (λ ()) N.none) 116 120 121 119 140
    Base.rules privatePort anchor
  certificate140 : B140.Certificate
  certificate140 = B140.certificate refl refl refl refl refl refl
  module Stage140 = B140.Checked certificate140

  module D150 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))
  module B150 = D150.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 2) ∷ []) (N.more (λ ()) N.none) 110 126 127 125 150
    Base.rules privatePort anchor
  certificate150 : B150.Certificate
  certificate150 = B150.certificate refl refl refl refl refl refl
  module Stage150 = B150.Checked certificate150

  module D154 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))
  module B154 = D154.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))) , 1) ∷ []) (N.more (λ ()) N.none) 125 129 130 128 154
    Base.rules privatePort anchor
  certificate154 : B154.Certificate
  certificate154 = B154.certificate refl refl refl refl refl refl
  module Stage154 = B154.Checked certificate154

  module D160 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))))
  module B160 = D160.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 2) ∷ []) (N.more (λ ()) N.none) 111 133 134 132 160
    Base.rules privatePort anchor
  certificate160 : B160.Certificate
  certificate160 = B160.certificate refl refl refl refl refl refl
  module Stage160 = B160.Checked certificate160

  module D164 = V.UniformNumericDrain 14 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))
  module B164 = D164.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))))) , 1) ∷ []) (N.more (λ ()) N.none) 132 136 137 135 164
    Base.rules privatePort anchor
  certificate164 : B164.Certificate
  certificate164 = B164.certificate refl refl refl refl refl refl
  module Stage164 = B164.Checked certificate164

  module D170 = V.UniformNumericDrain 14 0 F.zero
  module B170 = D170.Block ([]) N.none 109 140 141 139 170
    Base.rules privatePort anchor
  certificate170 : B170.Certificate
  certificate170 = B170.certificate refl refl refl refl refl refl
  module Stage170 = B170.Checked certificate170


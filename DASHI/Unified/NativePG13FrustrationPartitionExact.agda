module DASHI.Unified.NativePG13FrustrationPartitionExact where

-- Actual P3^3 antipodal graph, native adjacency witnesses for each quotient
-- edge, and complete coverage of canonical-start signed edges. Classical
-- signed graph frustration / partition polynomial. No physical rate choice.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
import Data.List.Base as L
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
import DASHI.Unified.HyperfabricPunctured27Projective13OrientationExact as PG
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as Cube

index : PG.Axis13 → Fin 13
index PG.axisZ = fz
index PG.faceYZpm = fs (fz)
index PG.axisY = fs (fs (fz))
index PG.faceYZpp = fs (fs (fs (fz)))
index PG.cornerPMM = fs (fs (fs (fs (fz))))
index PG.faceXYpm = fs (fs (fs (fs (fs (fz)))))
index PG.cornerPMP = fs (fs (fs (fs (fs (fs (fz))))))
index PG.faceXZpm = fs (fs (fs (fs (fs (fs (fs (fz)))))))
index PG.axisX = fs (fs (fs (fs (fs (fs (fs (fs (fz))))))))
index PG.faceXZpp = fs (fs (fs (fs (fs (fs (fs (fs (fs (fz)))))))))
index PG.cornerPPM = fs (fs (fs (fs (fs (fs (fs (fs (fs (fs (fz))))))))))
index PG.faceXYpp = fs (fs (fs (fs (fs (fs (fs (fs (fs (fs (fs (fz)))))))))))
index PG.cornerPPP = fs (fs (fs (fs (fs (fs (fs (fs (fs (fs (fs (fs (fz))))))))))))

axisCode : PG.Axis13 → Nat
axisCode PG.axisZ = 0
axisCode PG.faceYZpm = 1
axisCode PG.axisY = 2
axisCode PG.faceYZpp = 3
axisCode PG.cornerPMM = 4
axisCode PG.faceXYpm = 5
axisCode PG.cornerPMP = 6
axisCode PG.faceXZpm = 7
axisCode PG.axisX = 8
axisCode PG.faceXZpp = 9
axisCode PG.cornerPPM = 10
axisCode PG.faceXYpp = 11
axisCode PG.cornerPPP = 12

eqN : Nat → Nat → Bool
eqN zero zero = true
eqN zero (suc _) = false
eqN (suc _) zero = false
eqN (suc a) (suc b) = eqN a b

eqB : Bool → Bool → Bool
eqB false false = true
eqB true true = true
eqB _ _ = false

and : Bool → Bool → Bool
and false _ = false
and true b = b

or : Bool → Bool → Bool
or true _ = true
or false b = b

open import Data.Product using (_,_)
record Edge : Set where
  constructor edge
  field
    left right : PG.Axis13
    voltage : Bool
    lift : Cube.HypervoxelAdjacent
      (PG.decode (left , false)) (PG.decode (right , voltage))
open Edge

graph : L.List Edge
graph =
  edge PG.axisZ PG.faceYZpm true (Cube.adjacentY Cube.zeroToNeg) L.∷
  edge PG.axisZ PG.faceYZpp false (Cube.adjacentY Cube.zeroToPos) L.∷
  edge PG.axisZ PG.faceXZpm true (Cube.adjacentX Cube.zeroToNeg) L.∷
  edge PG.axisZ PG.faceXZpp false (Cube.adjacentX Cube.zeroToPos) L.∷
  edge PG.faceYZpm PG.axisY false (Cube.adjacentZ Cube.negToZero) L.∷
  edge PG.faceYZpm PG.cornerPMP true (Cube.adjacentX Cube.zeroToNeg) L.∷
  edge PG.faceYZpm PG.cornerPPM false (Cube.adjacentX Cube.zeroToPos) L.∷
  edge PG.axisY PG.faceYZpp false (Cube.adjacentZ Cube.zeroToPos) L.∷
  edge PG.axisY PG.faceXYpm true (Cube.adjacentX Cube.zeroToNeg) L.∷
  edge PG.axisY PG.faceXYpp false (Cube.adjacentX Cube.zeroToPos) L.∷
  edge PG.faceYZpp PG.cornerPMM true (Cube.adjacentX Cube.zeroToNeg) L.∷
  edge PG.faceYZpp PG.cornerPPP false (Cube.adjacentX Cube.zeroToPos) L.∷
  edge PG.cornerPMM PG.faceXYpm false (Cube.adjacentZ Cube.negToZero) L.∷
  edge PG.cornerPMM PG.faceXZpm false (Cube.adjacentY Cube.negToZero) L.∷
  edge PG.faceXYpm PG.cornerPMP false (Cube.adjacentZ Cube.zeroToPos) L.∷
  edge PG.faceXYpm PG.axisX false (Cube.adjacentY Cube.negToZero) L.∷
  edge PG.cornerPMP PG.faceXZpp false (Cube.adjacentY Cube.negToZero) L.∷
  edge PG.faceXZpm PG.axisX false (Cube.adjacentZ Cube.negToZero) L.∷
  edge PG.faceXZpm PG.cornerPPM false (Cube.adjacentY Cube.zeroToPos) L.∷
  edge PG.axisX PG.faceXZpp false (Cube.adjacentZ Cube.zeroToPos) L.∷
  edge PG.axisX PG.faceXYpp false (Cube.adjacentY Cube.zeroToPos) L.∷
  edge PG.faceXZpp PG.cornerPPP false (Cube.adjacentY Cube.zeroToPos) L.∷
  edge PG.cornerPPM PG.faceXYpp false (Cube.adjacentZ Cube.negToZero) L.∷
  edge PG.faceXYpp PG.cornerPPP false (Cube.adjacentZ Cube.zeroToPos) L.∷
  L.[]

matches : PG.Axis13 → PG.Axis13 → Bool → Edge → Bool
matches u v b e =
  and (eqB b (voltage e))
    (or (and (eqN (axisCode u) (axisCode (left e))) (eqN (axisCode v) (axisCode (right e))))
        (and (eqN (axisCode v) (axisCode (left e))) (eqN (axisCode u) (axisCode (right e)))))

present : PG.Axis13 → PG.Axis13 → Bool → L.List Edge → Bool
present u v b L.[] = false
present u v b (e L.∷ es) = or (matches u v b e) (present u v b es)

-- Exhaustive native indexed adjacency elimination, not a second graph
-- with a stipulated incidence relation. Both canonical edge directions.
covers : (u v : PG.Axis13) (b : Bool) →
  Cube.HypervoxelAdjacent (PG.decode (u , false)) (PG.decode (v , b)) →
  present u v b graph ≡ true
covers PG.axisZ PG.axisZ false ()
covers PG.axisZ PG.axisZ true ()
covers PG.axisZ PG.faceYZpm false ()
covers PG.axisZ PG.faceYZpm true _ = refl
covers PG.axisZ PG.axisY false ()
covers PG.axisZ PG.axisY true ()
covers PG.axisZ PG.faceYZpp false _ = refl
covers PG.axisZ PG.faceYZpp true ()
covers PG.axisZ PG.cornerPMM false ()
covers PG.axisZ PG.cornerPMM true ()
covers PG.axisZ PG.faceXYpm false ()
covers PG.axisZ PG.faceXYpm true ()
covers PG.axisZ PG.cornerPMP false ()
covers PG.axisZ PG.cornerPMP true ()
covers PG.axisZ PG.faceXZpm false ()
covers PG.axisZ PG.faceXZpm true _ = refl
covers PG.axisZ PG.axisX false ()
covers PG.axisZ PG.axisX true ()
covers PG.axisZ PG.faceXZpp false _ = refl
covers PG.axisZ PG.faceXZpp true ()
covers PG.axisZ PG.cornerPPM false ()
covers PG.axisZ PG.cornerPPM true ()
covers PG.axisZ PG.faceXYpp false ()
covers PG.axisZ PG.faceXYpp true ()
covers PG.axisZ PG.cornerPPP false ()
covers PG.axisZ PG.cornerPPP true ()
covers PG.faceYZpm PG.axisZ false ()
covers PG.faceYZpm PG.axisZ true _ = refl
covers PG.faceYZpm PG.faceYZpm false ()
covers PG.faceYZpm PG.faceYZpm true ()
covers PG.faceYZpm PG.axisY false _ = refl
covers PG.faceYZpm PG.axisY true ()
covers PG.faceYZpm PG.faceYZpp false ()
covers PG.faceYZpm PG.faceYZpp true ()
covers PG.faceYZpm PG.cornerPMM false ()
covers PG.faceYZpm PG.cornerPMM true ()
covers PG.faceYZpm PG.faceXYpm false ()
covers PG.faceYZpm PG.faceXYpm true ()
covers PG.faceYZpm PG.cornerPMP false ()
covers PG.faceYZpm PG.cornerPMP true _ = refl
covers PG.faceYZpm PG.faceXZpm false ()
covers PG.faceYZpm PG.faceXZpm true ()
covers PG.faceYZpm PG.axisX false ()
covers PG.faceYZpm PG.axisX true ()
covers PG.faceYZpm PG.faceXZpp false ()
covers PG.faceYZpm PG.faceXZpp true ()
covers PG.faceYZpm PG.cornerPPM false _ = refl
covers PG.faceYZpm PG.cornerPPM true ()
covers PG.faceYZpm PG.faceXYpp false ()
covers PG.faceYZpm PG.faceXYpp true ()
covers PG.faceYZpm PG.cornerPPP false ()
covers PG.faceYZpm PG.cornerPPP true ()
covers PG.axisY PG.axisZ false ()
covers PG.axisY PG.axisZ true ()
covers PG.axisY PG.faceYZpm false _ = refl
covers PG.axisY PG.faceYZpm true ()
covers PG.axisY PG.axisY false ()
covers PG.axisY PG.axisY true ()
covers PG.axisY PG.faceYZpp false _ = refl
covers PG.axisY PG.faceYZpp true ()
covers PG.axisY PG.cornerPMM false ()
covers PG.axisY PG.cornerPMM true ()
covers PG.axisY PG.faceXYpm false ()
covers PG.axisY PG.faceXYpm true _ = refl
covers PG.axisY PG.cornerPMP false ()
covers PG.axisY PG.cornerPMP true ()
covers PG.axisY PG.faceXZpm false ()
covers PG.axisY PG.faceXZpm true ()
covers PG.axisY PG.axisX false ()
covers PG.axisY PG.axisX true ()
covers PG.axisY PG.faceXZpp false ()
covers PG.axisY PG.faceXZpp true ()
covers PG.axisY PG.cornerPPM false ()
covers PG.axisY PG.cornerPPM true ()
covers PG.axisY PG.faceXYpp false _ = refl
covers PG.axisY PG.faceXYpp true ()
covers PG.axisY PG.cornerPPP false ()
covers PG.axisY PG.cornerPPP true ()
covers PG.faceYZpp PG.axisZ false _ = refl
covers PG.faceYZpp PG.axisZ true ()
covers PG.faceYZpp PG.faceYZpm false ()
covers PG.faceYZpp PG.faceYZpm true ()
covers PG.faceYZpp PG.axisY false _ = refl
covers PG.faceYZpp PG.axisY true ()
covers PG.faceYZpp PG.faceYZpp false ()
covers PG.faceYZpp PG.faceYZpp true ()
covers PG.faceYZpp PG.cornerPMM false ()
covers PG.faceYZpp PG.cornerPMM true _ = refl
covers PG.faceYZpp PG.faceXYpm false ()
covers PG.faceYZpp PG.faceXYpm true ()
covers PG.faceYZpp PG.cornerPMP false ()
covers PG.faceYZpp PG.cornerPMP true ()
covers PG.faceYZpp PG.faceXZpm false ()
covers PG.faceYZpp PG.faceXZpm true ()
covers PG.faceYZpp PG.axisX false ()
covers PG.faceYZpp PG.axisX true ()
covers PG.faceYZpp PG.faceXZpp false ()
covers PG.faceYZpp PG.faceXZpp true ()
covers PG.faceYZpp PG.cornerPPM false ()
covers PG.faceYZpp PG.cornerPPM true ()
covers PG.faceYZpp PG.faceXYpp false ()
covers PG.faceYZpp PG.faceXYpp true ()
covers PG.faceYZpp PG.cornerPPP false _ = refl
covers PG.faceYZpp PG.cornerPPP true ()
covers PG.cornerPMM PG.axisZ false ()
covers PG.cornerPMM PG.axisZ true ()
covers PG.cornerPMM PG.faceYZpm false ()
covers PG.cornerPMM PG.faceYZpm true ()
covers PG.cornerPMM PG.axisY false ()
covers PG.cornerPMM PG.axisY true ()
covers PG.cornerPMM PG.faceYZpp false ()
covers PG.cornerPMM PG.faceYZpp true _ = refl
covers PG.cornerPMM PG.cornerPMM false ()
covers PG.cornerPMM PG.cornerPMM true ()
covers PG.cornerPMM PG.faceXYpm false _ = refl
covers PG.cornerPMM PG.faceXYpm true ()
covers PG.cornerPMM PG.cornerPMP false ()
covers PG.cornerPMM PG.cornerPMP true ()
covers PG.cornerPMM PG.faceXZpm false _ = refl
covers PG.cornerPMM PG.faceXZpm true ()
covers PG.cornerPMM PG.axisX false ()
covers PG.cornerPMM PG.axisX true ()
covers PG.cornerPMM PG.faceXZpp false ()
covers PG.cornerPMM PG.faceXZpp true ()
covers PG.cornerPMM PG.cornerPPM false ()
covers PG.cornerPMM PG.cornerPPM true ()
covers PG.cornerPMM PG.faceXYpp false ()
covers PG.cornerPMM PG.faceXYpp true ()
covers PG.cornerPMM PG.cornerPPP false ()
covers PG.cornerPMM PG.cornerPPP true ()
covers PG.faceXYpm PG.axisZ false ()
covers PG.faceXYpm PG.axisZ true ()
covers PG.faceXYpm PG.faceYZpm false ()
covers PG.faceXYpm PG.faceYZpm true ()
covers PG.faceXYpm PG.axisY false ()
covers PG.faceXYpm PG.axisY true _ = refl
covers PG.faceXYpm PG.faceYZpp false ()
covers PG.faceXYpm PG.faceYZpp true ()
covers PG.faceXYpm PG.cornerPMM false _ = refl
covers PG.faceXYpm PG.cornerPMM true ()
covers PG.faceXYpm PG.faceXYpm false ()
covers PG.faceXYpm PG.faceXYpm true ()
covers PG.faceXYpm PG.cornerPMP false _ = refl
covers PG.faceXYpm PG.cornerPMP true ()
covers PG.faceXYpm PG.faceXZpm false ()
covers PG.faceXYpm PG.faceXZpm true ()
covers PG.faceXYpm PG.axisX false _ = refl
covers PG.faceXYpm PG.axisX true ()
covers PG.faceXYpm PG.faceXZpp false ()
covers PG.faceXYpm PG.faceXZpp true ()
covers PG.faceXYpm PG.cornerPPM false ()
covers PG.faceXYpm PG.cornerPPM true ()
covers PG.faceXYpm PG.faceXYpp false ()
covers PG.faceXYpm PG.faceXYpp true ()
covers PG.faceXYpm PG.cornerPPP false ()
covers PG.faceXYpm PG.cornerPPP true ()
covers PG.cornerPMP PG.axisZ false ()
covers PG.cornerPMP PG.axisZ true ()
covers PG.cornerPMP PG.faceYZpm false ()
covers PG.cornerPMP PG.faceYZpm true _ = refl
covers PG.cornerPMP PG.axisY false ()
covers PG.cornerPMP PG.axisY true ()
covers PG.cornerPMP PG.faceYZpp false ()
covers PG.cornerPMP PG.faceYZpp true ()
covers PG.cornerPMP PG.cornerPMM false ()
covers PG.cornerPMP PG.cornerPMM true ()
covers PG.cornerPMP PG.faceXYpm false _ = refl
covers PG.cornerPMP PG.faceXYpm true ()
covers PG.cornerPMP PG.cornerPMP false ()
covers PG.cornerPMP PG.cornerPMP true ()
covers PG.cornerPMP PG.faceXZpm false ()
covers PG.cornerPMP PG.faceXZpm true ()
covers PG.cornerPMP PG.axisX false ()
covers PG.cornerPMP PG.axisX true ()
covers PG.cornerPMP PG.faceXZpp false _ = refl
covers PG.cornerPMP PG.faceXZpp true ()
covers PG.cornerPMP PG.cornerPPM false ()
covers PG.cornerPMP PG.cornerPPM true ()
covers PG.cornerPMP PG.faceXYpp false ()
covers PG.cornerPMP PG.faceXYpp true ()
covers PG.cornerPMP PG.cornerPPP false ()
covers PG.cornerPMP PG.cornerPPP true ()
covers PG.faceXZpm PG.axisZ false ()
covers PG.faceXZpm PG.axisZ true _ = refl
covers PG.faceXZpm PG.faceYZpm false ()
covers PG.faceXZpm PG.faceYZpm true ()
covers PG.faceXZpm PG.axisY false ()
covers PG.faceXZpm PG.axisY true ()
covers PG.faceXZpm PG.faceYZpp false ()
covers PG.faceXZpm PG.faceYZpp true ()
covers PG.faceXZpm PG.cornerPMM false _ = refl
covers PG.faceXZpm PG.cornerPMM true ()
covers PG.faceXZpm PG.faceXYpm false ()
covers PG.faceXZpm PG.faceXYpm true ()
covers PG.faceXZpm PG.cornerPMP false ()
covers PG.faceXZpm PG.cornerPMP true ()
covers PG.faceXZpm PG.faceXZpm false ()
covers PG.faceXZpm PG.faceXZpm true ()
covers PG.faceXZpm PG.axisX false _ = refl
covers PG.faceXZpm PG.axisX true ()
covers PG.faceXZpm PG.faceXZpp false ()
covers PG.faceXZpm PG.faceXZpp true ()
covers PG.faceXZpm PG.cornerPPM false _ = refl
covers PG.faceXZpm PG.cornerPPM true ()
covers PG.faceXZpm PG.faceXYpp false ()
covers PG.faceXZpm PG.faceXYpp true ()
covers PG.faceXZpm PG.cornerPPP false ()
covers PG.faceXZpm PG.cornerPPP true ()
covers PG.axisX PG.axisZ false ()
covers PG.axisX PG.axisZ true ()
covers PG.axisX PG.faceYZpm false ()
covers PG.axisX PG.faceYZpm true ()
covers PG.axisX PG.axisY false ()
covers PG.axisX PG.axisY true ()
covers PG.axisX PG.faceYZpp false ()
covers PG.axisX PG.faceYZpp true ()
covers PG.axisX PG.cornerPMM false ()
covers PG.axisX PG.cornerPMM true ()
covers PG.axisX PG.faceXYpm false _ = refl
covers PG.axisX PG.faceXYpm true ()
covers PG.axisX PG.cornerPMP false ()
covers PG.axisX PG.cornerPMP true ()
covers PG.axisX PG.faceXZpm false _ = refl
covers PG.axisX PG.faceXZpm true ()
covers PG.axisX PG.axisX false ()
covers PG.axisX PG.axisX true ()
covers PG.axisX PG.faceXZpp false _ = refl
covers PG.axisX PG.faceXZpp true ()
covers PG.axisX PG.cornerPPM false ()
covers PG.axisX PG.cornerPPM true ()
covers PG.axisX PG.faceXYpp false _ = refl
covers PG.axisX PG.faceXYpp true ()
covers PG.axisX PG.cornerPPP false ()
covers PG.axisX PG.cornerPPP true ()
covers PG.faceXZpp PG.axisZ false _ = refl
covers PG.faceXZpp PG.axisZ true ()
covers PG.faceXZpp PG.faceYZpm false ()
covers PG.faceXZpp PG.faceYZpm true ()
covers PG.faceXZpp PG.axisY false ()
covers PG.faceXZpp PG.axisY true ()
covers PG.faceXZpp PG.faceYZpp false ()
covers PG.faceXZpp PG.faceYZpp true ()
covers PG.faceXZpp PG.cornerPMM false ()
covers PG.faceXZpp PG.cornerPMM true ()
covers PG.faceXZpp PG.faceXYpm false ()
covers PG.faceXZpp PG.faceXYpm true ()
covers PG.faceXZpp PG.cornerPMP false _ = refl
covers PG.faceXZpp PG.cornerPMP true ()
covers PG.faceXZpp PG.faceXZpm false ()
covers PG.faceXZpp PG.faceXZpm true ()
covers PG.faceXZpp PG.axisX false _ = refl
covers PG.faceXZpp PG.axisX true ()
covers PG.faceXZpp PG.faceXZpp false ()
covers PG.faceXZpp PG.faceXZpp true ()
covers PG.faceXZpp PG.cornerPPM false ()
covers PG.faceXZpp PG.cornerPPM true ()
covers PG.faceXZpp PG.faceXYpp false ()
covers PG.faceXZpp PG.faceXYpp true ()
covers PG.faceXZpp PG.cornerPPP false _ = refl
covers PG.faceXZpp PG.cornerPPP true ()
covers PG.cornerPPM PG.axisZ false ()
covers PG.cornerPPM PG.axisZ true ()
covers PG.cornerPPM PG.faceYZpm false _ = refl
covers PG.cornerPPM PG.faceYZpm true ()
covers PG.cornerPPM PG.axisY false ()
covers PG.cornerPPM PG.axisY true ()
covers PG.cornerPPM PG.faceYZpp false ()
covers PG.cornerPPM PG.faceYZpp true ()
covers PG.cornerPPM PG.cornerPMM false ()
covers PG.cornerPPM PG.cornerPMM true ()
covers PG.cornerPPM PG.faceXYpm false ()
covers PG.cornerPPM PG.faceXYpm true ()
covers PG.cornerPPM PG.cornerPMP false ()
covers PG.cornerPPM PG.cornerPMP true ()
covers PG.cornerPPM PG.faceXZpm false _ = refl
covers PG.cornerPPM PG.faceXZpm true ()
covers PG.cornerPPM PG.axisX false ()
covers PG.cornerPPM PG.axisX true ()
covers PG.cornerPPM PG.faceXZpp false ()
covers PG.cornerPPM PG.faceXZpp true ()
covers PG.cornerPPM PG.cornerPPM false ()
covers PG.cornerPPM PG.cornerPPM true ()
covers PG.cornerPPM PG.faceXYpp false _ = refl
covers PG.cornerPPM PG.faceXYpp true ()
covers PG.cornerPPM PG.cornerPPP false ()
covers PG.cornerPPM PG.cornerPPP true ()
covers PG.faceXYpp PG.axisZ false ()
covers PG.faceXYpp PG.axisZ true ()
covers PG.faceXYpp PG.faceYZpm false ()
covers PG.faceXYpp PG.faceYZpm true ()
covers PG.faceXYpp PG.axisY false _ = refl
covers PG.faceXYpp PG.axisY true ()
covers PG.faceXYpp PG.faceYZpp false ()
covers PG.faceXYpp PG.faceYZpp true ()
covers PG.faceXYpp PG.cornerPMM false ()
covers PG.faceXYpp PG.cornerPMM true ()
covers PG.faceXYpp PG.faceXYpm false ()
covers PG.faceXYpp PG.faceXYpm true ()
covers PG.faceXYpp PG.cornerPMP false ()
covers PG.faceXYpp PG.cornerPMP true ()
covers PG.faceXYpp PG.faceXZpm false ()
covers PG.faceXYpp PG.faceXZpm true ()
covers PG.faceXYpp PG.axisX false _ = refl
covers PG.faceXYpp PG.axisX true ()
covers PG.faceXYpp PG.faceXZpp false ()
covers PG.faceXYpp PG.faceXZpp true ()
covers PG.faceXYpp PG.cornerPPM false _ = refl
covers PG.faceXYpp PG.cornerPPM true ()
covers PG.faceXYpp PG.faceXYpp false ()
covers PG.faceXYpp PG.faceXYpp true ()
covers PG.faceXYpp PG.cornerPPP false _ = refl
covers PG.faceXYpp PG.cornerPPP true ()
covers PG.cornerPPP PG.axisZ false ()
covers PG.cornerPPP PG.axisZ true ()
covers PG.cornerPPP PG.faceYZpm false ()
covers PG.cornerPPP PG.faceYZpm true ()
covers PG.cornerPPP PG.axisY false ()
covers PG.cornerPPP PG.axisY true ()
covers PG.cornerPPP PG.faceYZpp false _ = refl
covers PG.cornerPPP PG.faceYZpp true ()
covers PG.cornerPPP PG.cornerPMM false ()
covers PG.cornerPPP PG.cornerPMM true ()
covers PG.cornerPPP PG.faceXYpm false ()
covers PG.cornerPPP PG.faceXYpm true ()
covers PG.cornerPPP PG.cornerPMP false ()
covers PG.cornerPPP PG.cornerPMP true ()
covers PG.cornerPPP PG.faceXZpm false ()
covers PG.cornerPPP PG.faceXZpm true ()
covers PG.cornerPPP PG.axisX false ()
covers PG.cornerPPP PG.axisX true ()
covers PG.cornerPPP PG.faceXZpp false _ = refl
covers PG.cornerPPP PG.faceXZpp true ()
covers PG.cornerPPP PG.cornerPPM false ()
covers PG.cornerPPP PG.cornerPPM true ()
covers PG.cornerPPP PG.faceXYpp false _ = refl
covers PG.cornerPPP PG.faceXYpp true ()
covers PG.cornerPPP PG.cornerPPP false ()
covers PG.cornerPPP PG.cornerPPP true ()

Bits : Set
Bits = Vec Bool 13

cost : Bool → Bool → Bool → Nat
cost s t b with eqB (PG._xor_ s t) b
... | true = 0
... | false = 1

energyOn : L.List Edge → Bits → Nat
energyOn L.[] s = 0
energyOn (e L.∷ es) s =
  cost (lookup s (index (left e))) (lookup s (index (right e))) (voltage e)
  + energyOn es s

energy : Bits → Nat
energy = energyOn graph

-- Generic total binary decision tree and constructive reflection of
-- its universal certificate. The proof is not a user-supplied minimum.
allBits : (n : Nat) → (Vec Bool n → Bool) → Bool
allBits zero p = p []
allBits (suc n) p =
  and (allBits n (λ xs → p (false ∷ xs))) (allBits n (λ xs → p (true ∷ xs)))

andLeft : (a b : Bool) → and a b ≡ true → a ≡ true
andLeft false b ()
andLeft true b h = refl

andRight : (a b : Bool) → and a b ≡ true → b ≡ true
andRight false b ()
andRight true b h = h

allSound : (n : Nat) (p : Vec Bool n → Bool) →
  allBits n p ≡ true → (s : Vec Bool n) → p s ≡ true
allSound zero p h [] = h
allSound (suc n) p h (false ∷ xs) =
  allSound n (λ ys → p (false ∷ ys)) (andLeft (allBits n (λ ys → p (false ∷ ys))) (allBits n (λ ys → p (true ∷ ys))) h) xs
allSound (suc n) p h (true ∷ xs) =
  allSound n (λ ys → p (true ∷ ys)) (andRight (allBits n (λ ys → p (false ∷ ys))) (allBits n (λ ys → p (true ∷ ys))) h) xs

atLeastFive : Nat → Bool
atLeastFive 0 = false
atLeastFive 1 = false
atLeastFive 2 = false
atLeastFive 3 = false
atLeastFive 4 = false
atLeastFive (suc (suc (suc (suc (suc n))))) = true

minimumCertificate : allBits 13 (λ s → atLeastFive (energy s)) ≡ true
minimumCertificate = refl

minimumUniversal : (s : Bits) → atLeastFive (energy s) ≡ true
minimumUniversal = allSound 13 (λ s → atLeastFive (energy s)) minimumCertificate

minimizer : Bits
minimizer = true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []

minimumAttained : energy minimizer ≡ 5
minimumAttained = refl

countBits : (n : Nat) → (Vec Bool n → Bool) → Nat
countBits zero p with p []
... | true = 1
... | false = 0
countBits (suc n) p =
  countBits n (λ xs → p (false ∷ xs)) + countBits n (λ xs → p (true ∷ xs))

coefficient : Nat → Nat
coefficient k = countBits 13 (λ s → eqN (energy s) k)

groundMultiplicity : coefficient 5 ≡ 48
groundMultiplicity = refl

-- Coefficients of Z(x)=sum_s x^energy(s), through degree 24.
-- Every energy is bounded by the 24 native edges; no continuum assertion.
coefficients : Vec Nat 25
coefficients = coefficient 0 ∷ coefficient 1 ∷ coefficient 2 ∷ coefficient 3 ∷ coefficient 4 ∷ coefficient 5 ∷ coefficient 6 ∷ coefficient 7 ∷ coefficient 8 ∷ coefficient 9 ∷ coefficient 10 ∷ coefficient 11 ∷ coefficient 12 ∷ coefficient 13 ∷ coefficient 14 ∷ coefficient 15 ∷ coefficient 16 ∷ coefficient 17 ∷ coefficient 18 ∷ coefficient 19 ∷ coefficient 20 ∷ coefficient 21 ∷ coefficient 22 ∷ coefficient 23 ∷ coefficient 24 ∷ []
partitionCertificate : coefficients ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 48 ∷ 112 ∷ 144 ∷ 288 ∷ 560 ∷ 912 ∷ 1296 ∷ 1472 ∷ 1296 ∷ 912 ∷ 560 ∷ 288 ∷ 144 ∷ 112 ∷ 48 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []
partitionCertificate = refl

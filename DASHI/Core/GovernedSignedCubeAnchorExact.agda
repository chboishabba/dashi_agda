module DASHI.Core.GovernedSignedCubeAnchorExact where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
import DASHI.Core.GovernedIndexedResidualCubeExact as C
import DASHI.Core.GovernedDiagramCore as G

-- Relative orientation only. A sign chart is not an algebraic cycle.
not : Bool → Bool
not false = true
not true = false

flip : Bool → Bool → Bool
flip false x = x
flip true x = not x

compose : (a b x : Bool) → flip a (flip b x) ≡ flip (flip a b) x
compose false b x = refl
compose true false x = refl
compose true true false = refl
compose true true true = refl

sym : {X : Set} {x y : X} → x ≡ y → y ≡ x
sym refl = refl

flat : (a b c d : Bool) → flip a b ≡ flip c d →
       (x : Bool) → flip a (flip b x) ≡ flip c (flip d x)
flat a b c d h x =
  C.trans (compose a b x)
    (C.trans (C.cong (λ s → flip s x) h) (sym (compose c d x)))

opposed : (a x : Bool) → flip a (not x) ≡ not (flip a x)
opposed false x = refl
opposed true false = refl
opposed true true = refl

record Edges : Set where
  field
    sx00 sx10 sx01 sx11 : Bool
    sy00 sy10 sy01 sy11 : Bool
    sz00 sz10 sz01 sz11 : Bool
open Edges

signCube : Edges → C.Cube
signCube e = record
  { A = Bool ; B = Bool ; C = Bool ; D = Bool
  ; E = Bool ; F = Bool ; H = Bool ; I = Bool
  ; x00 = flip (sx00 e) ; x10 = flip (sx10 e)
  ; x01 = flip (sx01 e) ; x11 = flip (sx11 e)
  ; y00 = flip (sy00 e) ; y10 = flip (sy10 e)
  ; y01 = flip (sy01 e) ; y11 = flip (sy11 e)
  ; z00 = flip (sz00 e) ; z10 = flip (sz10 e)
  ; z01 = flip (sz01 e) ; z11 = flip (sz11 e)
  }

-- Residual types preserve the literal Boolean face-flip discrepancy.
-- Exact faces below require a proof; a residual is not an equality.
signFaces : (e : Edges) → C.Faces (signCube e)
signFaces e = record
  { Rxy0 = λ x → flip (sy10 e) (flip (sx00 e) x) ≡
                  not (flip (sx10 e) (flip (sy00 e) x))
  ; Rxz0 = λ x → flip (sz10 e) (flip (sx00 e) x) ≡
                  not (flip (sx01 e) (flip (sz00 e) x))
  ; Ryz0 = λ x → flip (sz01 e) (flip (sy00 e) x) ≡
                  not (flip (sy01 e) (flip (sz00 e) x))
  ; Rxy1 = λ x → flip (sy11 e) (flip (sx01 e) x) ≡
                  not (flip (sx11 e) (flip (sy01 e) x))
  ; Rxz1 = λ x → flip (sz11 e) (flip (sx10 e) x) ≡
                  not (flip (sx11 e) (flip (sz01 e) x))
  ; Ryz1 = λ x → flip (sz11 e) (flip (sy10 e) x) ≡
                  not (flip (sy11 e) (flip (sz10 e) x))
  }

record FlatFaces (e : Edges) : Set where
  field
    fxy0 : flip (sy10 e) (sx00 e) ≡ flip (sx10 e) (sy00 e)
    fxz0 : flip (sz10 e) (sx00 e) ≡ flip (sx01 e) (sz00 e)
    fyz0 : flip (sz01 e) (sy00 e) ≡ flip (sy01 e) (sz00 e)
    fxy1 : flip (sy11 e) (sx01 e) ≡ flip (sx11 e) (sy01 e)
    fxz1 : flip (sz11 e) (sx10 e) ≡ flip (sx11 e) (sz01 e)
    fyz1 : flip (sz11 e) (sy10 e) ≡ flip (sy11 e) (sz10 e)
open FlatFaces

exact : {e : Edges} → FlatFaces e → C.ExactFaces (signCube e) (signFaces e)
exact {e} p = record
  { pxy0 = G.commutingSquareWitness (flat (sy10 e) (sx00 e) (sx10 e) (sy00 e) (fxy0 p))
  ; pxz0 = G.commutingSquareWitness (flat (sz10 e) (sx00 e) (sx01 e) (sz00 e) (fxz0 p))
  ; pyz0 = G.commutingSquareWitness (flat (sz01 e) (sy00 e) (sy01 e) (sz00 e) (fyz0 p))
  ; pxy1 = G.commutingSquareWitness (flat (sy11 e) (sx01 e) (sx11 e) (sy01 e) (fxy1 p))
  ; pxz1 = G.commutingSquareWitness (flat (sz11 e) (sx10 e) (sx11 e) (sz01 e) (fxz1 p))
  ; pyz1 = G.commutingSquareWitness (flat (sz11 e) (sy10 e) (sy11 e) (sz10 e) (fyz1 p))
  }

-- Consume the actual heterogeneous cube's two endpoint routes.
anchoredEndpoint : {e : Edges} → FlatFaces e → (s : Bool) →
  C.xyz (signCube e) s ≡ C.zyx (signCube e) s
anchoredEndpoint {e} p s = C.xyz-zyx {c = signCube e} {r = signFaces e} (exact p) s

anchoredEndpointViaY : {e : Edges} → FlatFaces e → (s : Bool) →
  C.xyz (signCube e) s ≡ C.zyx (signCube e) s
anchoredEndpointViaY {e} p s =
  C.xyz-zyx-via-y {c = signCube e} {r = signFaces e} (exact p) s

-- Both global choices survive all relative observations.
opposedEndpoint : (e : Edges) (s : Bool) →
  C.xyz (signCube e) (not s) ≡ not (C.xyz (signCube e) s)
opposedEndpoint e s =
  C.trans (C.cong (λ x → flip (sz11 e) (flip (sy10 e) x)) (opposed (sx00 e) s))
    (C.trans (C.cong (flip (sz11 e)) (opposed (sy10 e) (flip (sx00 e) s)))
      (opposed (sz11 e) (flip (sy10 e) (flip (sx00 e) s))))

-- Squaring the sign erases the anchor even on a flat cube.
forgetSign : Bool → Bool
forgetSign _ = true

anchorCollision : (e : Edges) →
  forgetSign (C.xyz (signCube e) false) ≡ forgetSign (C.xyz (signCube e) true)
anchorCollision e = refl

-- Full anchored lift, not only an endpoint assertion. Seven tree edges
-- define the eight labels; the five remaining edges follow from faces.
record VertexSigns : Set where
  constructor labels
  field
    sA sB sC sD sE sF sH sI : Bool
open VertexSigns

recover : Edges → Bool → VertexSigns
recover e s =
  labels s (flip (sx00 e) s) (flip (sy00 e) s)
    (flip (sy10 e) (flip (sx00 e) s))
    (flip (sz00 e) s) (flip (sz10 e) (flip (sx00 e) s))
    (flip (sz01 e) (flip (sy00 e) s))
    (C.xyz (signCube e) s)

record EdgeWitness (e : Edges) (v : VertexSigns) : Set where
  field
    wx00 : flip (sx00 e) (sA v) ≡ sB v
    wx10 : flip (sx10 e) (sC v) ≡ sD v
    wx01 : flip (sx01 e) (sE v) ≡ sF v
    wx11 : flip (sx11 e) (sH v) ≡ sI v
    wy00 : flip (sy00 e) (sA v) ≡ sC v
    wy10 : flip (sy10 e) (sB v) ≡ sD v
    wy01 : flip (sy01 e) (sE v) ≡ sH v
    wy11 : flip (sy11 e) (sF v) ≡ sI v
    wz00 : flip (sz00 e) (sA v) ≡ sE v
    wz10 : flip (sz10 e) (sB v) ≡ sF v
    wz01 : flip (sz01 e) (sC v) ≡ sH v
    wz11 : flip (sz11 e) (sD v) ≡ sI v

recoveredEdges : {e : Edges} → FlatFaces e → (s : Bool) →
  EdgeWitness e (recover e s)
recoveredEdges {e} p s = record
  { wx00 = refl
  ; wx10 = sym (G.commutes (C.pxy0 (exact p)) s)
  ; wx01 = sym (G.commutes (C.pxz0 (exact p)) s)
  ; wx11 = sym (C.xyz-yzx {c = signCube e} {r = signFaces e} (exact p) s)
  ; wy00 = refl
  ; wy10 = refl
  ; wy01 = sym (G.commutes (C.pyz0 (exact p)) s)
  ; wy11 = sym (C.xyz-xzy {c = signCube e} {r = signFaces e} (exact p) s)
  ; wz00 = refl
  ; wz10 = refl
  ; wz01 = refl
  ; wz11 = refl
  }

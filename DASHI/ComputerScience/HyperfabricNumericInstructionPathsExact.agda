module DASHI.ComputerScience.HyperfabricNumericInstructionPathsExact where

-- Compose the actual emitter's certified drains, not a second machine.
-- Every Path retains the original clock, ordinal word and full vector.
-- Classical counter transfers / parallel copies / radix stacks are
-- prior art; DASHI integration uses the existing numeric fibre owner.
open import DASHI.Core.Prelude
open import Data.Vec.Base using (Vec) renaming ([] to v[]; _∷_ to _v∷_)
open import Data.List.Base using (_++_)
import Data.Fin.Base as F
import Data.Fin.Properties as FP
open import Relation.Nullary using (yes; no)
import DASHI.ComputerScience.HyperfabricVariableClockSimulationExact as V
import DASHI.ComputerScience.HyperfabricWideAffineRadixExact as A

module Paths (n : Nat) (rules : List (V.NumericTable.Rule n))
  (boundary : Nat → Bool) (anchor : Vec Nat n) where
  module N = V.NumericTable n
  module L = N.L
  module P = V.GenerationAmbient N.State N.Rule N.apply N.sameControl N.miss
    rules (λ s → boundary (proj₁ s))
  module E = P.E
  open P using (Path; joinPath; emptyPath)

  Vector : Set
  Vector = Vec Nat n

  -- The emitter descriptor supplies ports, gains and original offset.
  -- Admission is the existing finite certificate, not a new event axiom.
  record Drain (k : Nat) (src : F.Fin n) (gains : List N.Change)
    (q t : Nat) : Set where
    constructor block
    field
      apart : N.Away src gains
      taken leaving offset : Nat
      certified : V.UniformNumericDrain.Block.Certificate
        n k src gains apart q taken leaving t offset rules boundary anchor
  open Drain public

  transfer : (k : Nat) (src : F.Fin n) (gains : List N.Change)
    (q t : Nat) → Drain k src gains q t →
    (m r : Nat) (xs : Vector) → r < suc k →
    L.get src xs ≡ m * suc k + r →
    Path (q , xs) (t , L.put src r (N.iterateGain gains m xs))
  transfer k src gains q t d m r xs small split =
    A.double (suc m) , (B.Checked.ordinals cert m ,
      subst (λ v → E.Interior (q , v) (A.double (suc m))
        (B.Checked.ordinals cert m) (t , L.put src r (N.iterateGain gains m xs)))
        input (B.Checked.exact cert m r xs small))
    where
    module B = V.UniformNumericDrain.Block n k src gains (apart d)
      q (taken d) (leaving d) t (offset d) rules boundary anchor
    cert = certified d
    input : L.put src (m * suc k + r) xs ≡ xs
    input = trans (cong (λ x → L.put src x xs) (sym split)) (L.putGet src xs)

  unit : (src : F.Fin n) (gains : List N.Change) (q t : Nat) →
    Drain zero src gains q t → (xs : Vector) →
    Path (q , xs) (t , L.put src zero (N.iterateGain gains (L.get src xs) xs))
  unit src gains q t d xs = transfer zero src gains q t d (L.get src xs) zero xs
    (s≤s z≤n) (sym (trans (+-identityʳ (L.get src xs * 1)) (*-identityʳ (L.get src xs))))

  -- Extensional equality of the actual finite carrier, not merely
  -- equality of the two coordinates of a transfer.
  vectorEq : ∀ {m} (xs ys : Vec Nat m) →
    ((i : F.Fin m) → L.get i xs ≡ L.get i ys) → xs ≡ ys
  vectorEq v[] v[] point = refl
  vectorEq (x v∷ xs) (y v∷ ys) point =
    cong₂ _v∷_ (point F.zero) (vectorEq xs ys (λ i → point (F.suc i)))

  iterateEmpty : (m : Nat) (xs : Vector) → N.iterateGain [] m xs ≡ xs
  iterateEmpty zero xs = refl
  iterateEmpty (suc m) xs = iterateEmpty m xs

  clear : (src : F.Fin n) (q t : Nat) → Drain zero src [] q t →
    (xs : Vector) → Path (q , xs) (t , L.put src zero xs)
  clear src q t d xs =
    subst (λ v → Path (q , xs) (t , v))
      (cong (L.put src zero) (iterateEmpty (L.get src xs) xs))
      (unit src [] q t d xs)

  -- Explicit one-product affine endpoint.
  gainOneHere : (dst : F.Fin n) (g : Nat) →
    N.gainAt dst ((dst , g) ∷ []) ≡ g
  gainOneHere dst g with dst FP.≟ dst
  ... | yes _ = +-identityʳ g
  ... | no apart = ⊥-elim (apart refl)

  gainOneAway : (dst i : F.Fin n) → (dst ≡ i → ⊥) → (g : Nat) →
    N.gainAt i ((dst , g) ∷ []) ≡ zero
  gainOneAway dst i apart g with dst FP.≟ i
  ... | yes eq = ⊥-elim (apart eq)
  ... | no _ = refl

  singleGain : (dst : F.Fin n) (m g : Nat) (xs : Vector) →
    N.iterateGain ((dst , g) ∷ []) m xs ≡
      L.put dst (m * g + L.get dst xs) xs
  singleGain dst m g xs = vectorEq _ _ point
    where
    point : (i : F.Fin n) → L.get i (N.iterateGain ((dst , g) ∷ []) m xs) ≡
      L.get i (L.put dst (m * g + L.get dst xs) xs)
    point i with dst FP.≟ i
    ... | yes refl = trans (N.iterateRead dst ((dst , g) ∷ []) m xs)
      (trans (cong (λ h → m * h + L.get dst xs) (gainOneHere dst g))
        (sym (L.getPut dst (m * g + L.get dst xs) xs)))
    ... | no apart = trans (N.iterateRead i ((dst , g) ∷ []) m xs)
      (trans (cong (λ h → m * h + L.get i xs) (gainOneAway dst i apart g))
        (trans (cong (_+ L.get i xs) (*-zeroʳ m))
          (sym (L.getOther dst i apart (m * g + L.get dst xs) xs))))

  moveEnd : F.Fin n → F.Fin n → Nat → Vector → Vector
  moveEnd src dst g xs = L.put src zero
    (L.put dst (L.get src xs * g + L.get dst xs) xs)

  move : (src dst : F.Fin n) (g q t : Nat) →
    Drain zero src ((dst , g) ∷ []) q t →
    (xs : Vector) → Path (q , xs) (t , moveEnd src dst g xs)
  move src dst g q t d xs =
    subst (λ v → Path (q , xs) (t , v))
      (cong (L.put src zero) (singleGain dst (L.get src xs) g xs))
      (unit src ((dst , g) ∷ []) q t d xs)

  -- Exact two-product affine endpoint, including all other lanes.
  doubleGain : (a b : F.Fin n) → (a ≡ b → ⊥) →
    (m g h : Nat) (xs : Vector) →
    N.iterateGain ((a , g) ∷ (b , h) ∷ []) m xs ≡
      L.put b (m * h + L.get b xs) (L.put a (m * g + L.get a xs) xs)
  doubleGain a b apart m g h xs = vectorEq _ _ point
    where
    ds = (a , g) ∷ (b , h) ∷ []
    va = m * g + L.get a xs
    vb = m * h + L.get b xs
    point : (i : F.Fin n) →
      L.get i (N.iterateGain ds m xs) ≡ L.get i (L.put b vb (L.put a va xs))
    point i with a FP.≟ i | b FP.≟ i
    ... | yes refl | yes eq = ⊥-elim (apart (sym eq))
    ... | yes refl | no neq =
      trans (N.iterateRead a ds m xs)
        (trans (cong (λ z → m * z + L.get a xs)
          (gainA neq))
          (sym (trans (L.getOther b a neq vb (L.put a va xs)) (L.getPut a va xs))))
      where
      gainA : (b ≡ a → ⊥) → N.gainAt a ds ≡ g
      gainA neq with a FP.≟ a | b FP.≟ a
      ... | no bad | _ = ⊥-elim (bad refl)
      ... | yes _ | yes eq = ⊥-elim (neq eq)
      ... | yes _ | no _ = +-identityʳ g
    ... | no neq | yes refl =
      trans (N.iterateRead b ds m xs)
        (trans (cong (λ z → m * z + L.get b xs) (gainB neq))
          (sym (L.getPut b vb (L.put a va xs))))
      where
      gainB : (a ≡ b → ⊥) → N.gainAt b ds ≡ h
      gainB neq with a FP.≟ b
      ... | yes eq = ⊥-elim (neq eq)
      ... | no _ = gainOneHere b h
    ... | no na | no nb =
      trans (N.iterateRead i ds m xs)
        (trans (cong (λ z → m * z + L.get i xs) (gainNone i na nb))
          (trans (cong (_+ L.get i xs) (*-zeroʳ m))
            (sym (trans (L.getOther b i nb vb (L.put a va xs))
              (L.getOther a i na va xs)))))
      where
      gainNone : (i : F.Fin n) → (a ≡ i → ⊥) → (b ≡ i → ⊥) →
        N.gainAt i ds ≡ zero
      gainNone i na nb with a FP.≟ i
      ... | yes eq = ⊥-elim (na eq)
      ... | no _ = gainOneAway b i nb h

  captureEnd : F.Fin n → F.Fin n → F.Fin n → Vector → Vector
  captureEnd src work dst xs = L.put src zero
    (L.put dst (L.get src xs + L.get dst xs)
      (L.put work (L.get src xs + L.get work xs) xs))

  capture : (src work dst : F.Fin n) → (work ≡ dst → ⊥) →
    (q t : Nat) → Drain zero src ((work , 1) ∷ (dst , 1) ∷ []) q t →
    (xs : Vector) → Path (q , xs) (t , captureEnd src work dst xs)
  capture src work dst distinct q t d xs =
    subst (λ v → Path (q , xs) (t , v))
      (cong (L.put src zero)
        (trans (doubleGain work dst distinct (L.get src xs) 1 1 xs)
          (cong₂ (λ a b → L.put dst (b + L.get dst xs)
            (L.put work (a + L.get work xs) xs))
            (*-identityʳ (L.get src xs)) (*-identityʳ (L.get src xs)))))
      (unit src ((work , 1) ∷ (dst , 1) ∷ []) q t d xs)

  -- Compose the actual two drains from Builder::copyAdd.
  -- The following full-vector identity is derived from lens extensionality.
  copyIdentity : (src work dst : F.Fin n) →
    (src ≡ work → ⊥) → (src ≡ dst → ⊥) → (work ≡ dst → ⊥) →
    (xs : Vector) → L.get work xs ≡ zero →
    moveEnd work src 1 (captureEnd src work dst xs) ≡
      L.put dst (L.get src xs + L.get dst xs) xs
  copyIdentity src work dst sw sd wd xs clean =
    vectorEq _ _ point
    where
    v = L.get src xs
    d = v + L.get dst xs
    cap = captureEnd src work dst xs
    wr : L.get work cap ≡ v
    wr = trans (L.getOther src work sw zero
      (L.put dst d (L.put work (v + L.get work xs) xs)))
      (trans (L.getOther dst work (λ e → wd (sym e)) d (L.put work (v + L.get work xs) xs))
        (trans (L.getPut work (v + L.get work xs) xs)
          (trans (cong (v +_) clean) (+-identityʳ v))))
    sr : L.get src cap ≡ zero
    sr = L.getPut src zero _
    installed : L.get work cap * 1 + L.get src cap ≡ v
    installed rewrite wr | sr | *-identityʳ v = +-identityʳ v
    point : (i : F.Fin n) → L.get i (moveEnd work src 1 cap) ≡
      L.get i (L.put dst d xs)
    point i with work FP.≟ i | src FP.≟ i | dst FP.≟ i
    ... | yes refl | yes eq | _ = ⊥-elim (sw eq)
    ... | yes refl | no _ | yes eq = ⊥-elim (wd (sym eq))
    ... | yes refl | no _ | no dw =
      trans (L.getPut work zero _) (sym (trans (L.getOther dst work dw d xs) clean))
    ... | no _ | yes refl | yes eq = ⊥-elim (sd (sym eq))
    ... | no nw | yes refl | no nd =
      trans (L.getOther work src nw zero _)
        (trans (L.getPut src (L.get work cap * 1 + L.get src cap) cap)
          (trans installed (sym (L.getOther dst src nd d xs))))
    ... | no nw | no ns | yes refl =
      trans (L.getOther work dst nw zero _)
        (trans (L.getOther src dst ns _ cap)
          (trans (L.getOther src dst sd zero _)
            (trans (L.getPut dst d _) (sym (L.getPut dst d xs)))))
    ... | no nw | no ns | no nd =
      trans (L.getOther work i nw zero _)
        (trans (L.getOther src i ns _ cap)
          (trans (L.getOther src i ns zero _)
            (trans (L.getOther dst i nd d _)
              (trans (L.getOther work i nw (v + L.get work xs) xs)
                (sym (L.getOther dst i nd d xs))))))

  copyAdd : (src work dst : F.Fin n) →
    (src ≡ work → ⊥) → (src ≡ dst → ⊥) → (work ≡ dst → ⊥) →
    (q m t : Nat) → Drain zero src ((work , 1) ∷ (dst , 1) ∷ []) q m →
    Drain zero work ((src , 1) ∷ []) m t →
    (xs : Vector) → L.get work xs ≡ zero →
    Path (q , xs) (t , L.put dst (L.get src xs + L.get dst xs) xs)
  copyAdd src work dst sw sd wd q m t cap back xs clean =
    subst (λ v → Path (q , xs) (t , v))
      (copyIdentity src work dst sw sd wd xs clean)
      (joinPath (capture src work dst wd q m cap xs)
        (move work src 1 m t back (captureEnd src work dst xs)))

  -- Assignment composes destination clearing and the source-restoring
  -- copy. The source coordinate cannot be destroyed by clearing dst.
  assign : (src work dst : F.Fin n) →
    (src ≡ work → ⊥) → (src ≡ dst → ⊥) → (work ≡ dst → ⊥) →
    (q p m t : Nat) → Drain zero dst [] q p →
    Drain zero src ((work , 1) ∷ (dst , 1) ∷ []) p m →
    Drain zero work ((src , 1) ∷ []) m t →
    (xs : Vector) → L.get work xs ≡ zero →
    Path (q , xs) (t , L.put dst (L.get src xs) xs)
  assign src work dst sw sd wd q p m t erase cap back xs clean =
    subst (λ v → Path (q , xs) (t , v)) result
      (joinPath (clear dst q p erase xs)
        (copyAdd src work dst sw sd wd p m t cap back cleared cleanAfter))
    where
    cleared = L.put dst zero xs
    cleanAfter : L.get work cleared ≡ zero
    cleanAfter = trans (L.getOther dst work (λ e → wd (sym e)) zero xs) clean
    result : L.put dst (L.get src cleared + L.get dst cleared) cleared ≡
      L.put dst (L.get src xs) xs
    result rewrite L.getOther dst src (λ e → sd (sym e)) zero xs
      | L.getPut dst zero xs | +-identityʳ (L.get src xs) =
      L.putPut dst zero (L.get src xs) xs


  -- Scale the actual rank through the work lane, then restore it.
  scale : (rank work : F.Fin n) → (rank ≡ work → ⊥) →
    (b q m t : Nat) → Drain zero rank ((work , b) ∷ []) q m →
    Drain zero work ((rank , 1) ∷ []) m t →
    (xs : Vector) → L.get work xs ≡ zero →
    Path (q , xs) (t , L.put rank (L.get rank xs * b) xs)
  scale rank work apart b q m t out back xs clean =
    subst (λ v → Path (q , xs) (t , v)) result
      (joinPath (move rank work b q m out xs)
        (move work rank 1 m t back mid))
    where
    v = L.get rank xs * b
    mid = moveEnd rank work b xs
    wr : L.get work mid ≡ v
    wr = trans (L.getOther rank work apart zero _)
      (trans (L.getPut work (v + L.get work xs) xs)
        (trans (cong (v +_) clean) (+-identityʳ v)))
    rr : L.get rank mid ≡ zero
    rr = L.getPut rank zero _
    installed : L.get work mid * 1 + L.get rank mid ≡ v
    installed rewrite wr | rr | *-identityʳ v = +-identityʳ v
    result : moveEnd work rank 1 mid ≡ L.put rank v xs
    result = vectorEq _ _ point
      where
      point : (i : F.Fin n) → L.get i (moveEnd work rank 1 mid) ≡ L.get i (L.put rank v xs)
      point i with work FP.≟ i | rank FP.≟ i
      ... | yes refl | yes eq = ⊥-elim (apart eq)
      ... | yes refl | no neq =
        trans (L.getPut work zero _) (sym (trans (L.getOther rank work neq v xs) clean))
      ... | no neq | yes refl =
        trans (L.getOther work rank neq zero _)
          (trans (L.getPut rank _ mid) (trans installed (sym (L.getPut rank v xs))))
      ... | no nw | no nr =
        trans (L.getOther work i nw zero _)
          (trans (L.getOther rank i nr _ mid)
            (trans (L.getOther rank i nr zero _)
              (trans (L.getOther work i nw _ xs)
                (sym (L.getOther rank i nr v xs)))))

  -- Push uses the existing scale path and the actual digit move.
  push : (rank work digit : F.Fin n) →
    (rank ≡ work → ⊥) → (rank ≡ digit → ⊥) →
    (b q m p t : Nat) →
    Drain zero rank ((work , b) ∷ []) q m →
    Drain zero work ((rank , 1) ∷ []) m p →
    Drain zero digit ((rank , 1) ∷ []) p t →
    (xs : Vector) → L.get work xs ≡ zero →
    Path (q , xs) (t , L.put digit zero
      (L.put rank (L.get digit xs + L.get rank xs * b) xs))
  push rank work digit rw rd b q m p t out back install xs clean =
    subst (λ v → Path (q , xs) (t , v)) result
      (joinPath (scale rank work rw b q m p out back xs clean)
        (move digit rank 1 p t install scaled))
    where
    scaled = L.put rank (L.get rank xs * b) xs
    result : moveEnd digit rank 1 scaled ≡
      L.put digit zero (L.put rank (L.get digit xs + L.get rank xs * b) xs)
    result rewrite L.getOther rank digit rd (L.get rank xs * b) xs
      | L.getPut rank (L.get rank xs * b) xs | *-identityʳ (L.get digit xs) =
      cong (L.put digit zero)
        (L.putPut rank (L.get rank xs * b) (L.get digit xs + L.get rank xs * b) xs)

  -- The quotient drain is non-unit: it leaves exactly the remainder
  -- in rank and deposits the quotient in work. Use the existing radix
  -- arithmetic owner to obtain the decomposition for every rank.
  quotient : (rank work : F.Fin n) (k q t : Nat) →
    Drain k rank ((work , 1) ∷ []) q t →
    (xs : Vector) →
    Path (q , xs) (t , L.put rank (proj₂ (A.Radix.pop k (L.get rank xs)))
      (L.put work (proj₁ (A.Radix.pop k (L.get rank xs)) + L.get work xs) xs))
  quotient rank work k q t d xs =
    subst (λ v → Path (q , xs) (t , v))
      (cong (L.put rank r)
        (trans (singleGain work m 1 xs)
          (cong (λ x → L.put work (x + L.get work xs) xs) (*-identityʳ m))))
      (transfer k rank ((work , 1) ∷ []) q t d m r xs
        (R.popDigitBound (L.get rank xs))
        (trans (sym (R.pushPop (L.get rank xs))) (+-comm r (m * suc k))))
    where
    module R = A.Radix k
    m = proj₁ (R.pop (L.get rank xs))
    r = proj₂ (R.pop (L.get rank xs))

  -- The two remaining drains of Builder::pop. No assumed endpoint.
  pop : (rank work digit : F.Fin n) →
    (rank ≡ work → ⊥) → (rank ≡ digit → ⊥) → (work ≡ digit → ⊥) →
    (k q m p t : Nat) →
    Drain k rank ((work , 1) ∷ []) q m →
    Drain zero rank ((digit , 1) ∷ []) m p →
    Drain zero work ((rank , 1) ∷ []) p t →
    (xs : Vector) → L.get work xs ≡ zero → L.get digit xs ≡ zero →
    Path (q , xs) (t , L.put digit (proj₂ (A.Radix.pop k (L.get rank xs)))
      (L.put rank (proj₁ (A.Radix.pop k (L.get rank xs))) xs))
  pop rank work digit rw rd wd k q m p t div rem back xs wc dc =
    subst (λ v → Path (q , xs) (t , v)) result
      (joinPath (quotient rank work k q m div xs)
        (joinPath (move rank digit 1 m p rem mid)
          (move work rank 1 p t back mid2)))
    where
    module R = A.Radix k
    u = proj₁ (R.pop (L.get rank xs))
    v = proj₂ (R.pop (L.get rank xs))
    mid = L.put rank v (L.put work (u + L.get work xs) xs)
    mid2 = moveEnd rank digit 1 mid
    dr : L.get digit mid ≡ zero
    dr = trans (L.getOther rank digit rd v _)
      (trans (L.getOther work digit wd _ xs) dc)
    rr : L.get rank mid ≡ v
    rr = L.getPut rank v _
    wr : L.get work mid ≡ u
    wr = trans (L.getOther rank work rw v _)
      (trans (L.getPut work (u + L.get work xs) xs)
        (trans (cong (u +_) wc) (+-identityʳ u)))
    digitVal : L.get rank mid * 1 + L.get digit mid ≡ v
    digitVal rewrite rr | dr | *-identityʳ v = +-identityʳ v
    workVal : L.get work mid2 ≡ u
    workVal = trans (L.getOther rank work rw zero _)
      (trans (L.getOther digit work (λ e → wd (sym e)) _ mid) wr)
    rankVal : L.get work mid2 * 1 + L.get rank mid2 ≡ u
    rankVal rewrite workVal | L.getPut rank zero _ | *-identityʳ u = +-identityʳ u
    result : moveEnd work rank 1 mid2 ≡ L.put digit v (L.put rank u xs)
    result = vectorEq _ _ point
      where
      point : (i : F.Fin n) → L.get i (moveEnd work rank 1 mid2) ≡
        L.get i (L.put digit v (L.put rank u xs))
      point i with work FP.≟ i | rank FP.≟ i | digit FP.≟ i
      ... | yes refl | yes eq | _ = ⊥-elim (rw eq)
      ... | yes refl | no _ | yes eq = ⊥-elim (wd (sym eq))
      ... | yes refl | no nr | no nd =
        trans (L.getPut work zero _)
          (sym (trans (L.getOther digit work nd v _)
            (trans (L.getOther rank work nr u xs) wc)))
      ... | no _ | yes refl | yes eq = ⊥-elim (rd (sym eq))
      ... | no nw | yes refl | no nd =
        trans (L.getOther work rank nw zero _)
          (trans (L.getPut rank _ mid2)
            (trans rankVal (sym (trans (L.getOther digit rank nd v _)
              (L.getPut rank u xs)))))
      ... | no nw | no nr | yes refl =
        trans (L.getOther work digit nw zero _)
          (trans (L.getOther rank digit nr _ mid2)
            (trans (L.getOther rank digit nr zero _)
              (trans (L.getPut digit _ mid) (trans digitVal (sym (L.getPut digit v _))))))
      ... | no nw | no nr | no nd =
        trans (L.getOther work i nw zero _)
          (trans (L.getOther rank i nr _ mid2)
            (trans (L.getOther rank i nr zero _)
              (trans (L.getOther digit i nd _ mid)
                (trans (L.getOther rank i nr v _)
                  (trans (L.getOther work i nw _ xs)
                    (sym (trans (L.getOther digit i nd v _) (L.getOther rank i nr u xs))))))))

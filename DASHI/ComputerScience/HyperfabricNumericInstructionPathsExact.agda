module DASHI.ComputerScience.HyperfabricNumericInstructionPathsExact where

-- Compose the actual emitter's certified drains, not a second machine.
-- Every Path retains the original clock, ordinal word and full vector.
-- Classical counter transfers / parallel copies / radix stacks are
-- prior art; DASHI integration uses the existing numeric fibre owner.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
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

  -- Consume a retained emitter request, deciding the exact original
  -- table certificate. No proof field is supplied by the native writer.
  drainFrom : (k : Nat) (src : F.Fin n) (gains : List N.Change)
    (q t taken leaving offset : Nat) → Maybe (Drain k src gains q t)
  drainFrom k src gains q t taken leaving offset with N.away? src gains
  ... | no _ = nothing
  ... | yes apart with V.UniformNumericDrain.Block.decide
    n k src gains apart q taken leaving t offset rules boundary anchor
  ...   | no _ = nothing
  ...   | yes cert = just (block apart taken leaving offset cert)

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


  -- Builder::edge emits all captures first, then all installations.
  -- Public coordinates and private slots have disjoint authority.
  module Parallel (work : F.Fin n) (Public : F.Fin n → Set)
    (workPrivate : Public work → ⊥) where

    record Copy : Set where
      constructor phi
      field
        src dst slot : F.Fin n
        srcPublic : Public src
        dstPublic : Public dst
        slotPrivate : Public slot → ⊥
        slotWork : slot ≡ work → ⊥
    open Copy public

    srcWork : (p : Copy) → src p ≡ work → ⊥
    srcWork p eq = workPrivate (subst Public eq (srcPublic p))

    srcSlot : (p : Copy) → src p ≡ slot p → ⊥
    srcSlot p eq = slotPrivate p (subst Public eq (srcPublic p))

    dstSlot : (p : Copy) → dst p ≡ slot p → ⊥
    dstSlot p eq = slotPrivate p (subst Public eq (dstPublic p))

    slotPublicApart : (p : Copy) (i : F.Fin n) → Public i → slot p ≡ i → ⊥
    slotPublicApart p i pi eq = slotPrivate p (subst Public (sym eq) pi)

    data SlotAway (i : F.Fin n) : List Copy → Set where
      none : SlotAway i []
      more : ∀ {p ps} → (i ≡ slot p → ⊥) → SlotAway i ps → SlotAway i (p ∷ ps)

    data UniqueSlots : List Copy → Set where
      empty : UniqueSlots []
      next : ∀ {p ps} → SlotAway (slot p) ps → UniqueSlots ps → UniqueSlots (p ∷ ps)

    SlotValues : (Copy → Nat) → Vector → List Copy → Set
    SlotValues value xs [] = ⊤
    SlotValues value xs (p ∷ ps) = (L.get (slot p) xs ≡ value p) × SlotValues value xs ps

    PublicEq : Vector → Vector → Set
    PublicEq xs old = (i : F.Fin n) → Public i → L.get i xs ≡ L.get i old

    slotPutAway : (value : Copy → Nat) (xs : Vector) (i : F.Fin n) (v : Nat)
      (ps : List Copy) → SlotAway i ps → SlotValues value xs ps →
      SlotValues value (L.put i v xs) ps
    slotPutAway value xs i v [] none old = tt
    slotPutAway value xs i v (p ∷ ps) (more apart rest) (eq , tail) =
      trans (L.getOther i (slot p) apart v xs) eq ,
        slotPutAway value xs i v ps rest tail

    publicAway : (i : F.Fin n) → Public i → (ps : List Copy) → SlotAway i ps
    publicAway i pi [] = none
    publicAway i pi (p ∷ ps) =
      more (λ eq → slotPrivate p (subst Public eq pi)) (publicAway i pi ps)

    workAway : (ps : List Copy) → SlotAway work ps
    workAway [] = none
    workAway (p ∷ ps) = more (λ eq → slotWork p (sym eq)) (workAway ps)

    valueAt : Vector → Copy → Nat
    valueAt old p = L.get (src p) old

    captured : Vector → List Copy → Vector → Vector
    captured old [] xs = xs
    captured old (p ∷ ps) xs =
      captured old ps (L.put (slot p) (valueAt old p) xs)

    captureAway : (old xs : Vector) (ps : List Copy) (i : F.Fin n) →
      SlotAway i ps → L.get i (captured old ps xs) ≡ L.get i xs
    captureAway old xs [] i none = refl
    captureAway old xs (p ∷ ps) i (more apart rest) =
      trans (captureAway old (L.put (slot p) (valueAt old p) xs) ps i rest)
        (L.getOther (slot p) i (λ e → apart (sym e)) (valueAt old p) xs)

    captureValues : (old xs : Vector) (ps : List Copy) → UniqueSlots ps →
      SlotValues (valueAt old) (captured old ps xs) ps
    captureValues old xs [] empty = tt
    captureValues old xs (p ∷ ps) (next apart rest) =
      trans (captureAway old (L.put (slot p) (valueAt old p) xs) ps (slot p) apart)
        (L.getPut (slot p) (valueAt old p) xs) ,
      captureValues old (L.put (slot p) (valueAt old p) xs) ps rest

    -- Static emitter paths, indexed by consecutive controls and the
    -- same ordered list of source phi requests. No semantic endpoints
    -- occur as fields of these plans.
    data CapturePlan : List Copy → Nat → Nat → Set where
      captureDone : (q : Nat) → CapturePlan [] q q
      captureMore : ∀ {p ps q m u t} →
        Drain zero (src p) ((work , 1) ∷ (slot p , 1) ∷ []) q m →
        Drain zero work ((src p , 1) ∷ []) m u →
        CapturePlan ps u t → CapturePlan (p ∷ ps) q t

    data InstallPlan : List Copy → Nat → Nat → Set where
      installDone : (q : Nat) → InstallPlan [] q q
      installMore : ∀ {p ps q m u t} →
        Drain zero (dst p) [] q m →
        Drain zero (slot p) ((dst p , 1) ∷ []) m u →
        InstallPlan ps u t → InstallPlan (p ∷ ps) q t

    capturePath : (old xs : Vector) (ps : List Copy) (q t : Nat) →
      CapturePlan ps q t → UniqueSlots ps →
      L.get work xs ≡ zero → PublicEq xs old →
      SlotValues (λ p → zero) xs ps →
      Path (q , xs) (t , captured old ps xs)
    capturePath old xs [] q .q (captureDone .q) empty clean agrees slots =
      emptyPath (q , xs)
    capturePath old xs (p ∷ ps) q t
      (captureMore {m = m} {u = u} cap back tail)
      (next apart distinct) clean agrees (slotZero , slots) =
      joinPath first (capturePath old after ps u t tail distinct
        cleanAfter agreesAfter slotsAfter)
      where
      after = L.put (slot p) (valueAt old p) xs
      writeEq : L.get (src p) xs + L.get (slot p) xs ≡ valueAt old p
      writeEq rewrite agrees (src p) (srcPublic p) | slotZero =
        +-identityʳ (valueAt old p)
      first : Path (q , xs) (u , after)
      first = subst (λ v → Path (q , xs) (u , v))
        (cong (λ x → L.put (slot p) x xs) writeEq)
        (copyAdd (src p) work (slot p) (srcWork p) (srcSlot p)
          (λ eq → slotWork p (sym eq)) q m u cap back xs clean)
      cleanAfter : L.get work after ≡ zero
      cleanAfter = trans (L.getOther (slot p) work (slotWork p) (valueAt old p) xs) clean
      agreesAfter : PublicEq after old
      agreesAfter i pi =
        trans (L.getOther (slot p) i (slotPublicApart p i pi) (valueAt old p) xs)
          (agrees i pi)
      slotsAfter : SlotValues (λ p → zero) after ps
      slotsAfter = slotPutAway (λ p → zero) xs (slot p) (valueAt old p) ps apart slots

    installed : Vector → List Copy → Vector → Vector
    installed old [] xs = xs
    installed old (p ∷ ps) xs =
      installed old ps (L.put (slot p) zero (L.put (dst p) (valueAt old p) xs))

    installPath : (old xs : Vector) (ps : List Copy) (q t : Nat) →
      InstallPlan ps q t → UniqueSlots ps → SlotValues (valueAt old) xs ps →
      Path (q , xs) (t , installed old ps xs)
    installPath old xs [] q .q (installDone .q) empty values =
      emptyPath (q , xs)
    installPath old xs (p ∷ ps) q t (installMore {m = m} {u = u} erase moveSlot tail)
      (next apart distinct) (slotValue , values) =
      joinPath first (installPath old after ps u t tail distinct laterValues)
      where
      cleared = L.put (dst p) zero xs
      written = L.put (dst p) (valueAt old p) xs
      after = L.put (slot p) zero written
      movedValue : L.get (slot p) cleared * 1 + L.get (dst p) cleared ≡ valueAt old p
      movedValue rewrite L.getOther (dst p) (slot p) (dstSlot p) zero xs
        | slotValue | L.getPut (dst p) zero xs
        | *-identityʳ (valueAt old p) = +-identityʳ (valueAt old p)
      endpoint : moveEnd (slot p) (dst p) 1 cleared ≡ after
      endpoint rewrite movedValue =
        cong (L.put (slot p) zero) (L.putPut (dst p) zero (valueAt old p) xs)
      first : Path (q , xs) (u , after)
      first = joinPath (clear (dst p) q m erase xs)
        (subst (λ v → Path (m , cleared) (u , v)) endpoint
          (move (slot p) (dst p) 1 m u moveSlot cleared))
      laterValues : SlotValues (valueAt old) after ps
      laterValues = slotPutAway (valueAt old) written (slot p) zero ps apart
        (slotPutAway (valueAt old) xs (dst p) (valueAt old p) ps
          (publicAway (dst p) (dstPublic p) ps) values)

    -- Exact source parallel assignment with one fixed RHS snapshot.
    sourceWrite : Vector → List Copy → Vector → Vector
    sourceWrite old [] xs = xs
    sourceWrite old (p ∷ ps) xs =
      sourceWrite old ps (L.put (dst p) (valueAt old p) xs)

    publicPut : (xs ys : Vector) (i : F.Fin n) (v : Nat) →
      PublicEq xs ys → PublicEq (L.put i v xs) (L.put i v ys)
    publicPut xs ys i v eq j pj with i FP.≟ j
    ... | yes refl = trans (L.getPut i v xs) (sym (L.getPut i v ys))
    ... | no apart = trans (L.getOther i j apart v xs)
      (trans (eq j pj) (sym (L.getOther i j apart v ys)))

    installPublic : (old xs ys : Vector) (ps : List Copy) →
      PublicEq xs ys → PublicEq (installed old ps xs) (sourceWrite old ps ys)
    installPublic old xs ys [] eq = eq
    installPublic old xs ys (p ∷ ps) eq =
      installPublic old (L.put (slot p) zero (L.put (dst p) (valueAt old p) xs))
        (L.put (dst p) (valueAt old p) ys) ps nextEq
      where
      nextEq : PublicEq (L.put (slot p) zero (L.put (dst p) (valueAt old p) xs))
        (L.put (dst p) (valueAt old p) ys)
      nextEq i pi = trans (L.getOther (slot p) i (slotPublicApart p i pi) zero _)
        (publicPut xs ys (dst p) (valueAt old p) eq i pi)

    -- Installation leaves all earlier private slots untouched.
    installAway : (old xs : Vector) (ps : List Copy) (i : F.Fin n) →
      (Public i → ⊥) → SlotAway i ps →
      L.get i (installed old ps xs) ≡ L.get i xs
    installAway old xs [] i privateLane none = refl
    installAway old xs (p ∷ ps) i privateLane (more apart rest) =
      trans (installAway old
        (L.put (slot p) zero (L.put (dst p) (valueAt old p) xs)) ps i privateLane rest)
        (trans (L.getOther (slot p) i (λ eq → apart (sym eq)) zero _)
          (L.getOther (dst p) i
            (λ eq → privateLane (subst Public eq (dstPublic p))) (valueAt old p) xs))

    installedClean : (old xs : Vector) (ps : List Copy) → UniqueSlots ps →
      SlotValues (λ p → zero) (installed old ps xs) ps
    installedClean old xs [] empty = tt
    installedClean old xs (p ∷ ps) (next apart distinct) =
      trans (installAway old after ps (slot p) (slotPrivate p) apart)
        (L.getPut (slot p) zero _) ,
      installedClean old after ps distinct
      where
      after = L.put (slot p) zero (L.put (dst p) (valueAt old p) xs)

    -- Arbitrary complete two-pass phi body. The final control pair
    -- is owned by the caller's edge descriptor.
    record EdgeResult (old : Vector) (ps : List Copy) (q t : Nat) : Set where
      constructor edgeResult
      field
        endpoint : Vector
        path : Path (q , old) (t , endpoint)
        publicExact : PublicEq endpoint (sourceWrite old ps old)
        scratchClean : SlotValues (λ p → zero) endpoint ps
        workClean : L.get work endpoint ≡ zero

    edgeBody : (old : Vector) (ps : List Copy) (q m t : Nat) →
      CapturePlan ps q m → InstallPlan ps m t → UniqueSlots ps →
      L.get work old ≡ zero → SlotValues (λ p → zero) old ps →
      EdgeResult old ps q t
    edgeBody old ps q m t cap install distinct clean slots =
      edgeResult final
        (joinPath (capturePath old old ps q m cap distinct clean (λ i pi → refl) slots)
          (installPath old saved ps m t install distinct (captureValues old old ps distinct)))
        (installPublic old saved old ps
          (λ i pi → captureAway old old ps i (publicAway i pi ps)))
        (installedClean old saved ps distinct)
        (trans (installAway old saved ps work workPrivate (workAway ps))
          (trans (captureAway old old ps work (workAway ps)) clean))
      where
      saved = captured old ps old
      final = installed old ps saved


    -- Full finite-vector equality, including the nonpublic carried
    -- lanes. A coordinate either names an actual capture slot or lies
    -- outside all slots. Do not silently quotient unrelated scratch.
    data IsSlot (i : F.Fin n) : List Copy → Set where
      here : ∀ {p ps} → i ≡ slot p → IsSlot i (p ∷ ps)
      there : ∀ {p ps} → IsSlot i ps → IsSlot i (p ∷ ps)

    classify : (i : F.Fin n) (ps : List Copy) → IsSlot i ps ⊎ SlotAway i ps
    classify i [] = inj₂ none
    classify i (p ∷ ps) with i FP.≟ slot p
    ... | yes eq = inj₁ (here eq)
    ... | no neq with classify i ps
    ...   | inj₁ found = inj₁ (there found)
    ...   | inj₂ rest = inj₂ (more neq rest)

    readSlot : (value : Copy → Nat) (xs : Vector) (ps : List Copy) →
      SlotValues value xs ps → (i : F.Fin n) → IsSlot i ps →
      Σ Copy (λ p → (i ≡ slot p) × (L.get i xs ≡ value p))
    readSlot value xs (p ∷ ps) (eq , rest) .(slot p) (here refl) = p , (refl , eq)
    readSlot value xs (p ∷ ps) (eq , rest) i (there found) =
      readSlot value xs ps rest i found

    sourcePrivate : (old xs : Vector) (ps : List Copy) (i : F.Fin n) →
      (Public i → ⊥) → L.get i (sourceWrite old ps xs) ≡ L.get i xs
    sourcePrivate old xs [] i privateLane = refl
    sourcePrivate old xs (p ∷ ps) i privateLane =
      trans (sourcePrivate old (L.put (dst p) (valueAt old p) xs) ps i privateLane)
        (L.getOther (dst p) i (λ eq → privateLane (subst Public eq (dstPublic p)))
          (valueAt old p) xs)

    installOutside : (old xs ys : Vector) (ps : List Copy) (i : F.Fin n) →
      SlotAway i ps → L.get i xs ≡ L.get i ys →
      L.get i (installed old ps xs) ≡ L.get i (sourceWrite old ps ys)
    installOutside old xs ys [] i none eq = eq
    installOutside old xs ys (p ∷ ps) i (more apart rest) eq =
      installOutside old (L.put (slot p) zero (L.put (dst p) (valueAt old p) xs))
        (L.put (dst p) (valueAt old p) ys) ps i rest
        (trans (L.getOther (slot p) i (λ e → apart (sym e)) zero _) sameWrite)
      where
      sameWrite : L.get i (L.put (dst p) (valueAt old p) xs) ≡
        L.get i (L.put (dst p) (valueAt old p) ys)
      sameWrite with dst p FP.≟ i
      ... | yes refl = trans (L.getPut i (valueAt old p) xs)
        (sym (L.getPut i (valueAt old p) ys))
      ... | no neq = trans (L.getOther (dst p) i neq (valueAt old p) xs)
        (trans eq (sym (L.getOther (dst p) i neq (valueAt old p) ys)))

    fullEdgeExact : (old : Vector) (ps : List Copy) → UniqueSlots ps →
      SlotValues (λ p → zero) old ps →
      installed old ps (captured old ps old) ≡ sourceWrite old ps old
    fullEdgeExact old ps distinct slots = vectorEq _ _ point
      where
      saved = captured old ps old
      final = installed old ps saved
      point : (i : F.Fin n) → L.get i final ≡ L.get i (sourceWrite old ps old)
      point i with classify i ps
      ... | inj₂ away = installOutside old saved old ps i away
        (captureAway old old ps i away)
      ... | inj₁ found with readSlot (λ p → zero) final ps
        (installedClean old saved ps distinct) i found
      ...   | p , (eq , zeroFinal) with readSlot (λ p → zero) old ps slots i found
      ...     | other , (otherEq , zeroOld) =
        trans zeroFinal (sym (trans (sourcePrivate old old ps i
          (λ pi → slotPrivate p (subst Public eq pi))) zeroOld))

    exactBody : (old : Vector) (ps : List Copy) (q m t : Nat) →
      CapturePlan ps q m → InstallPlan ps m t → UniqueSlots ps →
      L.get work old ≡ zero → SlotValues (λ p → zero) old ps →
      Path (q , old) (t , sourceWrite old ps old)
    exactBody old ps q m t cap install distinct clean slots =
      subst (λ v → Path (q , old) (t , v)) (fullEdgeExact old ps distinct slots)
        (joinPath (capturePath old old ps q m cap distinct clean (λ i pi → refl) slots)
          (installPath old (captured old ps old) ps m t install distinct
            (captureValues old old ps distinct)))

  -- A complete edge consists of the above two-pass body and the
  -- original unconditional control pair (threshold zero, no effects).
  -- Reuse the existing guard certificate instead of assuming either
  -- selected original event.
  module Jump (lane : F.Fin n) (q m t i : Nat) where
    module G = V.UniformNumericGuard n lane q rules anchor boundary
    arm : G.Arm
    arm = G.arm i zero m t [] false
    module B = G.Selected [] arm []

    exact : B.Certificate → (xs : Vector) → boundary q ≡ false →
      Path (q , xs) (t , xs)
    exact cert xs privatePort =
      2 , (i ∷ suc i ∷ [],
        subst (λ v → E.Interior (q , v) 2 (i ∷ suc i ∷ []) (t , v))
          (L.putGet lane xs)
          (B.Checked.exact cert (L.get lane xs) xs G.done privatePort))

    sourceAdmission : B.Certificate → (xs : Vector) →
      N.P.global rules (q , xs) ≡ just (i , (m , xs))
    sourceAdmission cert xs =
      subst (λ v → N.P.global rules (q , v) ≡ just (i , (m , v)))
        (L.putGet lane xs) (B.Checked.firstEvent cert (L.get lane xs) xs G.done)

    secondEvent : B.Certificate → (xs : Vector) →
      N.P.global rules (m , xs) ≡ just (suc i , (t , xs))
    secondEvent cert xs =
      subst (λ v → N.P.global rules (m , v) ≡ just (suc i , (t , v)))
        (L.putGet lane xs) (B.Checked.secondEvent cert (L.get lane xs) xs)

    enter : B.Certificate → (xs : Vector) → boundary q ≡ true →
      ∀ {final} → Path (t , xs) final → boundary (proj₁ final) ≡ true →
      Σ Nat (λ clock → Σ (List Nat) (λ os → E.LocalMacro (q , xs) clock os final))
    enter cert xs initial (clock , (os , path)) last =
      suc (suc clock) , (i ∷ suc i ∷ os ,
        E.enterInterior initial (sourceAdmission cert xs)
          (E.tick (B.middlePrivate cert) (secondEvent cert xs) path) last)

  -- Actual push and pop plans over arbitrary ordered lane lists.
  -- The compiler supplies the ports and admitted drain descriptors.
  module Frames (rank work : F.Fin n) (rw : rank ≡ work → ⊥)
    (k : Nat) where

    record Digit : Set where
      constructor digit
      field
        lane : F.Fin n
        rankAway : rank ≡ lane → ⊥
        workAway : work ≡ lane → ⊥
    open Digit public

    data PushPlan : List Digit → Nat → Nat → Set where
      pushDone : (q : Nat) → PushPlan [] q q
      pushMore : ∀ {d ds q m p u t} →
        Drain zero rank ((work , suc k) ∷ []) q m →
        Drain zero work ((rank , 1) ∷ []) m p →
        Drain zero (lane d) ((rank , 1) ∷ []) p u →
        PushPlan ds u t → PushPlan (d ∷ ds) q t

    pushed : List Digit → Vector → Vector
    pushed [] xs = xs
    pushed (d ∷ ds) xs = pushed ds (L.put (lane d) zero
      (L.put rank (L.get (lane d) xs + L.get rank xs * suc k) xs))

    pushList : (ds : List Digit) (q t : Nat) → PushPlan ds q t →
      (xs : Vector) → L.get work xs ≡ zero →
      Path (q , xs) (t , pushed ds xs)
    pushList [] q .q (pushDone .q) xs clean = emptyPath (q , xs)
    pushList (d ∷ ds) q t (pushMore {m = m} {p = p} {u = u} out back add rest) xs clean =
      joinPath (push rank work (lane d) rw (rankAway d) (suc k) q m p u out back add xs clean)
        (pushList ds u t rest after cleanAfter)
      where
      after = L.put (lane d) zero (L.put rank (L.get (lane d) xs + L.get rank xs * suc k) xs)
      cleanAfter : L.get work after ≡ zero
      cleanAfter = trans (L.getOther (lane d) work (λ eq → workAway d (sym eq)) zero _)
        (trans (L.getOther rank work rw _ xs) clean)

    -- Return restores registers that have already been cleared. Owned
    -- memory may be dirty; that path explicitly clears before pop.
    data PopPlan : List Digit → Nat → Nat → Set where
      popDone : (q : Nat) → PopPlan [] q q
      popMore : ∀ {d ds q m p u t} →
        Drain k rank ((work , 1) ∷ []) q m →
        Drain zero rank ((lane d , 1) ∷ []) m p →
        Drain zero work ((rank , 1) ∷ []) p u →
        PopPlan ds u t → PopPlan (d ∷ ds) q t

    data Away (i : F.Fin n) : List Digit → Set where
      none : Away i []
      more : ∀ {d ds} → (i ≡ lane d → ⊥) → Away i ds → Away i (d ∷ ds)

    data Distinct : List Digit → Set where
      empty : Distinct []
      next : ∀ {d ds} → Away (lane d) ds → Distinct ds → Distinct (d ∷ ds)

    Empty : List Digit → Vector → Set
    Empty [] xs = ⊤
    Empty (d ∷ ds) xs = (L.get (lane d) xs ≡ zero) × Empty ds xs

    emptyPut : (i : F.Fin n) (v : Nat) (ds : List Digit) (xs : Vector) →
      Away i ds → Empty ds xs → Empty ds (L.put i v xs)
    emptyPut i v [] xs none clean = tt
    emptyPut i v (d ∷ ds) xs (more apart rest) (zeroHere , zeros) =
      trans (L.getOther i (lane d) apart v xs) zeroHere ,
        emptyPut i v ds xs rest zeros

    rankApart : (ds : List Digit) → Away rank ds
    rankApart [] = none
    rankApart (d ∷ ds) = more (rankAway d) (rankApart ds)

    module R = A.Radix k

    popped : List Digit → Vector → Vector
    popped [] xs = xs
    popped (d ∷ ds) xs = popped ds
      (L.put (lane d) (proj₂ (R.pop (L.get rank xs)))
        (L.put rank (proj₁ (R.pop (L.get rank xs))) xs))

    popList : (ds : List Digit) (q t : Nat) → PopPlan ds q t → Distinct ds →
      (xs : Vector) → L.get work xs ≡ zero → Empty ds xs →
      Path (q , xs) (t , popped ds xs)
    popList [] q .q (popDone .q) empty xs clean zeros = emptyPath (q , xs)
    popList (d ∷ ds) q t (popMore {m = m} {p = p} {u = u} div rem back rest)
      (next apart distinct) xs clean (digitZero , zeros) =
      joinPath (pop rank work (lane d) rw (rankAway d) (workAway d) k q m p u div rem back xs clean digitZero)
        (popList ds u t rest distinct after cleanAfter emptyAfter)
      where
      quotientValue = proj₁ (R.pop (L.get rank xs))
      remainderValue = proj₂ (R.pop (L.get rank xs))
      mid = L.put rank quotientValue xs
      after = L.put (lane d) remainderValue mid
      cleanAfter : L.get work after ≡ zero
      cleanAfter = trans (L.getOther (lane d) work (λ eq → workAway d (sym eq)) remainderValue mid)
        (trans (L.getOther rank work rw quotientValue xs) clean)
      emptyAfter : Empty ds after
      emptyAfter = emptyPut (lane d) remainderValue ds mid apart
        (emptyPut rank quotientValue ds xs (rankApart ds) zeros)

    -- The source frame is the actual original lane list, not a
    -- separately postulated decoded endpoint. Push order is the
    -- emitter order (owned prefix, then registers), and pop is reverse.
    reverse : List Digit → List Digit
    reverse [] = []
    reverse (d ∷ ds) = reverse ds ++ (d ∷ [])

    poppedAppend : (ds es : List Digit) (xs : Vector) →
      popped (ds ++ es) xs ≡ popped es (popped ds xs)
    poppedAppend [] es xs = refl
    poppedAppend (d ∷ ds) es xs = poppedAppend ds es
      (L.put (lane d) (proj₂ (R.pop (L.get rank xs)))
        (L.put rank (proj₁ (R.pop (L.get rank xs))) xs))

    pushOne : Digit → Vector → Vector
    pushOne d xs = L.put (lane d) zero
      (L.put rank (R.push (L.get rank xs) (L.get (lane d) xs)) xs)

    -- A bounded source digit exactly inverts the actual rank update.
    undoOne : (d : Digit) (xs : Vector) → L.get (lane d) xs < suc k →
      popped (d ∷ []) (pushOne d xs) ≡ xs
    undoOne d xs small
      rewrite L.getOther (lane d) rank (λ eq → rankAway d (sym eq)) zero
        (L.put rank (R.push (L.get rank xs) (L.get (lane d) xs)) xs)
      | L.getPut rank (R.push (L.get rank xs) (L.get (lane d) xs)) xs
      | R.popPush (L.get rank xs) (L.get (lane d) xs) small =
        trans (cong (λ v → L.put (lane d) saved (L.put rank prefix v))
          (L.putCommute rank (lane d) (rankAway d) packed zero xs))
        (trans (cong (L.put (lane d) saved)
          (L.putPut rank packed prefix (L.put (lane d) zero xs)))
          (trans (cong (L.put (lane d) saved)
            (trans (sym (L.putCommute rank (lane d) (rankAway d) prefix zero xs))
              (cong (L.put (lane d) zero) (L.putGet rank xs))))
            (trans (L.putPut (lane d) zero saved xs) (L.putGet (lane d) xs))))
      where
      saved = L.get (lane d) xs
      prefix = L.get rank xs
      packed = R.push prefix saved

    -- This precondition is derived from original byte admission and
    -- distinct lanes; it records bounds at each actual push.
    Bounded : List Digit → Vector → Set
    Bounded [] xs = ⊤
    Bounded (d ∷ ds) xs = (L.get (lane d) xs < suc k) × Bounded ds (pushOne d xs)

    OriginalBound : List Digit → Vector → Set
    OriginalBound [] xs = ⊤
    OriginalBound (d ∷ ds) xs = (L.get (lane d) xs < suc k) × OriginalBound ds xs

    boundPut : (i : F.Fin n) (v : Nat) (ds : List Digit) (xs : Vector) →
      Away i ds → OriginalBound ds xs → OriginalBound ds (L.put i v xs)
    boundPut i v [] xs none bounds = tt
    boundPut i v (d ∷ ds) xs (more apart rest) (small , bounds) =
      subst (λ x → x < suc k) (sym (L.getOther i (lane d) apart v xs)) small ,
        boundPut i v ds xs rest bounds

    boundPush : (ds : List Digit) (xs : Vector) → Distinct ds →
      OriginalBound ds xs → Bounded ds xs
    boundPush [] xs empty bounds = tt
    boundPush (d ∷ ds) xs (next apart rest) (small , bounds) =
      small , boundPush ds (pushOne d xs) rest
        (boundPut (lane d) zero ds
          (L.put rank (R.push (L.get rank xs) (L.get (lane d) xs)) xs) apart
          (boundPut rank (R.push (L.get rank xs) (L.get (lane d) xs)) ds xs
            (rankApart ds) bounds))

    undoList : (ds : List Digit) (xs : Vector) → Bounded ds xs →
      popped (reverse ds) (pushed ds xs) ≡ xs
    undoList [] xs bounds = refl
    undoList (d ∷ ds) xs (small , bounds) =
      trans (poppedAppend (reverse ds) (d ∷ []) (pushed ds (pushOne d xs)))
        (trans (cong (popped (d ∷ [])) (undoList ds (pushOne d xs) bounds))
          (undoOne d xs small))

    sourceFrameInverse : (ds : List Digit) (xs : Vector) →
      Distinct ds → OriginalBound ds xs →
      popped (reverse ds) (pushed ds xs) ≡ xs
    sourceFrameInverse ds xs distinct bounds = undoList ds xs (boundPush ds xs distinct bounds)

    data OwnedPlan : List Digit → Nat → Nat → Set where
      ownedDone : (q : Nat) → OwnedPlan [] q q
      ownedMore : ∀ {d ds q e m p u t} →
        Drain zero (lane d) [] q e →
        Drain k rank ((work , 1) ∷ []) e m →
        Drain zero rank ((lane d , 1) ∷ []) m p →
        Drain zero work ((rank , 1) ∷ []) p u →
        OwnedPlan ds u t → OwnedPlan (d ∷ ds) q t

    ownedRestore : (ds : List Digit) (q t : Nat) → OwnedPlan ds q t →
      (xs : Vector) → L.get work xs ≡ zero →
      Path (q , xs) (t , popped ds xs)
    ownedRestore [] q .q (ownedDone .q) xs clean = emptyPath (q , xs)
    ownedRestore (d ∷ ds) q t (ownedMore {e = e} {m = m} {p = p} {u = u} erase div rem back rest) xs clean =
      joinPath (clear (lane d) q e erase xs)
        (joinPath (subst (λ v → Path (e , cleared) (u , v)) endpoint
          (pop rank work (lane d) rw (rankAway d) (workAway d) k e m p u div rem back cleared
            (trans (L.getOther (lane d) work (λ eq → workAway d (sym eq)) zero xs) clean)
            (L.getPut (lane d) zero xs)))
          (ownedRestore ds u t rest after cleanAfter))
      where
      cleared = L.put (lane d) zero xs
      quotientValue = proj₁ (R.pop (L.get rank xs))
      remainderValue = proj₂ (R.pop (L.get rank xs))
      after = L.put (lane d) remainderValue (L.put rank quotientValue xs)
      endpoint : L.put (lane d) (proj₂ (R.pop (L.get rank cleared)))
        (L.put rank (proj₁ (R.pop (L.get rank cleared))) cleared) ≡ after
      endpoint rewrite L.getOther (lane d) rank (λ eq → rankAway d (sym eq)) zero xs =
        trans (cong (L.put (lane d) remainderValue)
          (L.putCommute (lane d) rank (λ eq → rankAway d (sym eq)) zero quotientValue xs))
          (L.putPut (lane d) zero remainderValue (L.put rank quotientValue xs))
      cleanAfter : L.get work after ≡ zero
      cleanAfter = trans (L.getOther (lane d) work (λ eq → workAway d (sym eq)) remainderValue _)
        (trans (L.getOther rank work rw quotientValue xs) clean)


    -- A whole frame save and restore with actual emitted plans.
    -- ownedRestore also accepts dirty destinations: for the unchanged
    -- state roundtrip its independently derived endpoint is undoList.
    exactFrameRoundtrip : (ds : List Digit) (q m t : Nat) →
      PushPlan ds q m → OwnedPlan (reverse ds) m t →
      (xs : Vector) → L.get work xs ≡ zero →
      Distinct ds → OriginalBound ds xs →
      Path (q , xs) (t , xs)
    exactFrameRoundtrip ds q m t save restore xs clean distinct bounds =
      subst (λ v → Path (q , xs) (t , v)) (sourceFrameInverse ds xs distinct bounds)
        (joinPath (pushList ds q m save xs clean)
          (ownedRestore (reverse ds) m t restore (pushed ds xs) (workPreserved ds xs clean)))
      where
      workPreserved : (ds : List Digit) (v : Vector) →
        L.get work v ≡ zero → L.get work (pushed ds v) ≡ zero
      workPreserved [] v z = z
      workPreserved (d ∷ ds) v z =
        workPreserved ds (pushOne d v)
          (trans (L.getOther (lane d) work (λ eq → workAway d (sym eq)) zero _)
            (trans (L.getOther rank work rw _ v) z))


  -- General checked-add: the two operands and destination may alias.
  -- Only the private work/sum lanes must be disjoint from public words.
  module CheckedAdd (a b dst work sum : F.Fin n)
    (aw : a ≡ work → ⊥) (asum : a ≡ sum → ⊥)
    (bw : b ≡ work → ⊥) (bsum : b ≡ sum → ⊥)
    (dsum : dst ≡ sum → ⊥) (ws : work ≡ sum → ⊥) where

    total : Vector → Nat
    total xs = L.get a xs + L.get b xs

    captures : (q m p u t : Nat) →
      Drain zero a ((work , 1) ∷ (sum , 1) ∷ []) q m →
      Drain zero work ((a , 1) ∷ []) m p →
      Drain zero b ((work , 1) ∷ (sum , 1) ∷ []) p u →
      Drain zero work ((b , 1) ∷ []) u t →
      (xs : Vector) → L.get work xs ≡ zero → L.get sum xs ≡ zero →
      Path (q , xs) (t , L.put sum (total xs) xs)
    captures q m p u t first restoreFirst second restoreSecond xs clean sumZero =
      subst (λ v → Path (q , xs) (t , v)) endpoint
        (joinPath (copyAdd a work sum aw asum ws q m p first restoreFirst xs clean)
          (copyAdd b work sum bw bsum ws p u t second restoreSecond mid workAfter))
      where
      firstValue = L.get a xs + L.get sum xs
      mid = L.put sum firstValue xs
      workAfter : L.get work mid ≡ zero
      workAfter = trans (L.getOther sum work (λ eq → ws (sym eq)) firstValue xs) clean
      added : L.get b mid + L.get sum mid ≡ total xs
      added rewrite L.getOther sum b (λ eq → bsum (sym eq)) firstValue xs
        | L.getPut sum firstValue xs | sumZero | +-identityʳ (L.get a xs) =
        +-comm (L.get b xs) (L.get a xs)
      endpoint : L.put sum (L.get b mid + L.get sum mid) mid ≡
        L.put sum (total xs) xs
      endpoint rewrite added = L.putPut sum firstValue (total xs) xs

    module Dispatch (q highMid highPort lowMid lowPort hi lo : Nat) where
      module G = V.UniformNumericGuard n sum q rules anchor boundary
      high : G.Arm
      high = G.arm hi 256 highMid highPort [] false
      low : G.Arm
      low = G.arm lo zero lowMid lowPort [] false
      module H = G.Selected [] high (low ∷ [])
      module B = G.Selected (high ∷ []) low []

      lowGuard : B.Certificate → (xs : Vector) → total xs < 256 →
        boundary q ≡ false →
        Path (q , L.put sum (total xs) xs) (lowPort , L.put sum (total xs) xs)
      lowGuard cert xs small privatePort =
        2 , (lo ∷ suc lo ∷ [], B.Checked.exact cert (total xs) xs
          (G.skip small G.done) privatePort)

      highGuard : H.Certificate → (xs : Vector) (r : Nat) →
        total xs ≡ 256 + r → boundary q ≡ false →
        Path (q , L.put sum (total xs) xs) (highPort , L.put sum r xs)
      highGuard cert xs r eq privatePort =
        subst (λ v → Path (q , L.put sum v xs) (highPort , L.put sum r xs))
          (sym eq) (2 , (hi ∷ suc hi ∷ [], H.Checked.exact cert r xs G.done privatePort))

      -- The source sum scratch is empty at both completion outcomes.
      successful : B.Certificate → (p t : Nat) →
        Drain zero dst [] lowPort p →
        Drain zero sum ((dst , 1) ∷ []) p t →
        (xs : Vector) → L.get sum xs ≡ zero → total xs < 256 →
        boundary q ≡ false →
        Path (q , L.put sum (total xs) xs) (t , L.put dst (total xs) xs)
      successful cert p t erase install xs sumZero small privatePort =
        subst (λ v → Path (q , seeded) (t , v)) endpoint
          (joinPath (lowGuard cert xs small privatePort)
            (joinPath (clear dst lowPort p erase seeded)
              (move sum dst 1 p t install cleared)))
        where
        z = total xs
        seeded = L.put sum z xs
        cleared = L.put dst zero seeded
        computed : L.get sum cleared * 1 + L.get dst cleared ≡ z
        computed rewrite L.getOther dst sum dsum zero seeded
          | L.getPut sum z xs | L.getPut dst zero seeded | *-identityʳ z = +-identityʳ z
        originalClean : L.put sum zero xs ≡ xs
        originalClean = trans (cong (λ v → L.put sum v xs) (sym sumZero)) (L.putGet sum xs)
        endpoint : moveEnd sum dst 1 cleared ≡ L.put dst z xs
        endpoint rewrite computed =
          trans (cong (L.put sum zero) (L.putPut dst zero z seeded))
            (trans (cong (L.put sum zero) (L.putCommute sum dst (λ e → dsum (sym e)) z z xs))
              (trans (L.putPut sum z zero (L.put dst z xs))
                (trans (sym (L.putCommute sum dst (λ e → dsum (sym e)) zero z xs))
                  (cong (L.put dst z) originalClean))))

      overflow : H.Certificate → (t : Nat) → Drain zero sum [] highPort t →
        (xs : Vector) (r : Nat) → L.get sum xs ≡ zero →
        total xs ≡ 256 + r → boundary q ≡ false →
        Path (q , L.put sum (total xs) xs) (t , xs)
      overflow cert t erase xs r sumZero eq privatePort =
        subst (λ v → Path (q , L.put sum (total xs) xs) (t , v))
          (trans (L.putPut sum r zero xs)
            (trans (cong (λ v → L.put sum v xs) (sym sumZero)) (L.putGet sum xs)))
          (joinPath (highGuard cert xs r eq privatePort)
            (clear sum highPort t erase (L.put sum r xs)))


  -- Indexed load/store and site dispatch share a restoring threshold
  -- arm, but the selected source action uses its original descriptor.
  -- The index may alias a source or destination register.
  module Indexed (index : F.Fin n) (dispatch : Nat) where
    module G = V.UniformNumericGuard n index dispatch rules anchor boundary

    module Arm (pre post : List G.Arm) (i k m t : Nat) where
      arm : G.Arm
      arm = G.arm i k m t [] true
      module B = G.Selected pre arm post

      restored : (k r : Nat) (xs : Vector) →
        N.produceAll (N.gain index k) (L.put index r xs) ≡
          L.put index (k + r) xs
      restored zero r xs = refl
      restored (suc k) r xs rewrite L.getPut index r xs =
        L.putPut index r (suc k + r) xs

      guard : B.Certificate → (r : Nat) (xs : Vector) →
        G.Earlier (k + r) pre → L.get index xs ≡ k + r →
        boundary dispatch ≡ false → Path (dispatch , xs) (t , xs)
      guard cert r xs earlier eq privatePort =
        subst (λ v → Path (dispatch , v) (t , v)) clean
          (2 , (i ∷ suc i ∷ [],
            subst (λ v → E.Interior (dispatch , L.put index (k + r) xs)
              2 (i ∷ suc i ∷ []) (t , v))
              (restored k r xs) (B.Checked.exact cert r xs earlier privatePort)))
        where
        clean : L.put index (k + r) xs ≡ xs
        clean = trans (cong (λ x → L.put index x xs) (sym eq)) (L.putGet index xs)

      -- The invalid arm is simply guard with a trap endpoint; it
      -- changes no coordinate and never enters the associated action.
      -- Valid arm: exact clear/copy/restore of the selected memory cell.
      action : B.Certificate → (r : Nat) (xs : Vector) →
        G.Earlier (k + r) pre → L.get index xs ≡ k + r →
        boundary dispatch ≡ false →
        (src work dst : F.Fin n) →
        (src ≡ work → ⊥) → (src ≡ dst → ⊥) → (work ≡ dst → ⊥) →
        (p u final : Nat) → Drain zero dst [] t p →
        Drain zero src ((work , 1) ∷ (dst , 1) ∷ []) p u →
        Drain zero work ((src , 1) ∷ []) u final →
        L.get work xs ≡ zero →
        Path (dispatch , xs) (final , L.put dst (L.get src xs) xs)
      action cert r xs earlier eq privatePort src work dst sw sd wd p u final erase cap back clean =
        joinPath (guard cert r xs earlier eq privatePort)
          (assign src work dst sw sd wd t p u final erase cap back xs clean)

  -- Actual complete edge: two-pass phi and unconditional final pair.
  module Publish (work : F.Fin n) (Public : F.Fin n → Set)
    (workPrivate : Public work → ⊥) where
    module Phi = Parallel work Public workPrivate

    edge : (old : Vector) (ps : List Phi.Copy) (q m p mid target i : Nat) →
      Phi.CapturePlan ps q m → Phi.InstallPlan ps m p → Phi.UniqueSlots ps →
      L.get work old ≡ zero → Phi.SlotValues (λ p → zero) old ps →
      Jump.B.Certificate work p mid target i → boundary p ≡ false →
      Path (q , old) (target , Phi.sourceWrite old ps old)
    edge old ps q m p mid target i cap install distinct clean slots cert privatePort =
      joinPath (Phi.exactBody old ps q m p cap install distinct clean slots)
        (J.exact cert (Phi.sourceWrite old ps old) privatePort)
      where
      module J = Jump work p mid target i

    -- Wide emitter's success/entry/resume auxiliary pair and its
    -- skeleton admission are both interior. The final original
    -- edge pair alone publishes the next source boundary.
    auxiliary : (old : Vector) (ps : List Phi.Copy)
      (q a b c d e mid target i j h : Nat) →
      Jump.B.Certificate work q a b i →
      Jump.B.Certificate work b c d j →
      Phi.CapturePlan ps d e → Phi.InstallPlan ps e mid → Phi.UniqueSlots ps →
      L.get work old ≡ zero → Phi.SlotValues (λ p → zero) old ps →
      (lastMiddle : Nat) → Jump.B.Certificate work mid lastMiddle target h →
      boundary q ≡ false → boundary b ≡ false → boundary mid ≡ false →
      Path (q , old) (target , Phi.sourceWrite old ps old)
    auxiliary old ps q a b c d e mid target i j h first second cap install distinct clean slots lastMiddle finish privateQ privateB privateMid =
      joinPath (J.exact first old privateQ)
        (joinPath (K.exact second old privateB)
          (edge old ps d e mid lastMiddle target h cap install distinct clean slots finish privateMid))
      where
      module J = Jump work q a b i
      module K = Jump work b c d j


  -- Complete arbitrary checked-add source macro. These are the actual
  -- source/auxiliary/guard ports and the ordered phi descriptor; no
  -- premise states the desired source transition or its literal clock.
  module WholeCheckedAdd
    (a b dst work sum : F.Fin n)
    (aw : a ≡ work → ⊥) (asum : a ≡ sum → ⊥)
    (bw : b ≡ work → ⊥) (bsum : b ≡ sum → ⊥)
    (dsum : dst ≡ sum → ⊥) (ws : work ≡ sum → ⊥)
    (Public : F.Fin n → Set) (workPrivate : Public work → ⊥)
    (dstPublic : Public dst)
    (pc entryMiddle start admissionOrd : Nat)
    (c1 c2 c3 dispatch : Nat)
    (highMiddle highPort lowMiddle lowPort hi lo : Nat)
    (erasePort goodPort badPort trapMiddle trapControl trapOrd : Nat)
    (auxMiddle auxPort auxEntryMiddle phiStart phiMiddle phiEnd finalMiddle
      target successOrd auxOrd finalOrd : Nat) where

    module Body = CheckedAdd a b dst work sum aw asum bw bsum dsum ws
    module D = Body.Dispatch dispatch highMiddle highPort lowMiddle lowPort hi lo
    module Entry = Jump work pc entryMiddle start admissionOrd
    module FaultExit = Jump work badPort trapMiddle trapControl trapOrd
    module Publication = Publish work Public workPrivate
    module Phi = Publication.Phi
    module SuccessPair = Jump work goodPort auxMiddle auxPort successOrd
    module AuxiliaryEntry = Jump work auxPort auxEntryMiddle phiStart auxOrd
    module Finish = Jump work phiEnd finalMiddle target finalOrd

    record Plan (ps : List Phi.Copy) : Set where
      constructor plan
      field
        admission : Entry.B.Certificate
        captureFirst : Drain zero a ((work , 1) ∷ (sum , 1) ∷ []) start c1
        restoreFirst : Drain zero work ((a , 1) ∷ []) c1 c2
        captureSecond : Drain zero b ((work , 1) ∷ (sum , 1) ∷ []) c2 c3
        restoreSecond : Drain zero work ((b , 1) ∷ []) c3 dispatch
        highCert : D.H.Certificate
        lowCert : D.B.Certificate
        clearDestination : Drain zero dst [] lowPort erasePort
        installSum : Drain zero sum ((dst , 1) ∷ []) erasePort goodPort
        clearOverflow : Drain zero sum [] highPort badPort
        faultExit : FaultExit.B.Certificate
        successPair : SuccessPair.B.Certificate
        auxiliaryEntry : AuxiliaryEntry.B.Certificate
        phiCapture : Phi.CapturePlan ps phiStart phiMiddle
        phiInstall : Phi.InstallPlan ps phiMiddle phiEnd
        uniqueSlots : Phi.UniqueSlots ps
        finish : Finish.B.Certificate
        sourceBoundary : boundary pc ≡ true
        dispatchPrivate : boundary dispatch ≡ false
        goodPrivate : boundary goodPort ≡ false
        badPrivate : boundary badPort ≡ false
        auxPrivate : boundary auxPort ≡ false
        phiEndPrivate : boundary phiEnd ≡ false
        successBoundary : boundary target ≡ true
        faultBoundary : boundary trapControl ≡ true
    open Plan public

    postWord : Vector → Vector
    postWord xs = L.put dst (Body.total xs) xs

    successor : List Phi.Copy → Vector → N.State
    successor ps xs with 256 ≤? Body.total xs
    ... | yes _ = trapControl , xs
    ... | no _ = target , Phi.sourceWrite (postWord xs) ps (postWord xs)

    run : (ps : List Phi.Copy) (p : Plan ps) (xs : Vector) →
      L.get work xs ≡ zero → L.get sum xs ≡ zero →
      Phi.SlotValues (λ p → zero) xs ps →
      Σ Nat (λ k → Σ (List Nat) (λ os →
        E.LocalMacro (pc , xs) k os (successor ps xs)))
    run ps p xs clean sumZero slots with 256 ≤? Body.total xs
    ... | yes enough =
      Entry.enter (admission p) xs (sourceBoundary p)
        (joinPath captured
          (joinPath (D.overflow (highCert p) badPort (clearOverflow p)
            xs (Body.total xs ∸ 256) sumZero split (dispatchPrivate p))
            (FaultExit.exact (faultExit p) xs (badPrivate p))))
        (faultBoundary p)
      where
      captured = Body.captures start c1 c2 c3 dispatch
        (captureFirst p) (restoreFirst p) (captureSecond p) (restoreSecond p) xs clean sumZero
      split : Body.total xs ≡ 256 + (Body.total xs ∸ 256)
      split = sym (trans (+-comm 256 (Body.total xs ∸ 256)) (m∸n+n≡m enough))
    ... | no short =
      Entry.enter (admission p) xs (sourceBoundary p)
        (joinPath captured
          (joinPath (D.successful (lowCert p) erasePort goodPort
            (clearDestination p) (installSum p) xs sumZero (≰⇒> short) (dispatchPrivate p))
            (Publication.auxiliary (postWord xs) ps goodPort auxMiddle auxPort auxEntryMiddle
              phiStart phiMiddle phiEnd target successOrd auxOrd finalOrd
              (successPair p) (auxiliaryEntry p) (phiCapture p) (phiInstall p)
              (uniqueSlots p) cleanAfter slotsAfter finalMiddle (finish p)
              (goodPrivate p) (auxPrivate p) (phiEndPrivate p))))
        (successBoundary p)
      where
      captured = Body.captures start c1 c2 c3 dispatch
        (captureFirst p) (restoreFirst p) (captureSecond p) (restoreSecond p) xs clean sumZero
      cleanAfter : L.get work (postWord xs) ≡ zero
      cleanAfter = trans (L.getOther dst work
        (λ eq → workPrivate (subst Public eq dstPublic)) (Body.total xs) xs) clean
      slotsAfter : Phi.SlotValues (λ p → zero) (postWord xs) ps
      slotsAfter = Phi.slotPutAway (λ p → zero) xs dst (Body.total xs) ps
        (Phi.publicAway dst dstPublic ps) slots


  -- The whole indexed source instruction, not a single selected arm.
  -- The original descriptor retains the memory-cell coordinate;
  -- numeric row shape alone does not recover source authority.
  module WholeIndexed (index work : F.Fin n)
    (Public : F.Fin n → Set) (workPrivate : Public work → ⊥)
    (pc entryMiddle dispatch admissionOrd successTarget trapTarget : Nat)
    (ps : List (Parallel.Copy work Public workPrivate)) where

    module I = Indexed index dispatch
    module G = I.G
    module Publication = Publish work Public workPrivate
    module Phi = Publication.Phi
    module Entry = Jump work pc entryMiddle dispatch admissionOrd

    data Action : Set where
      fault : Action
      access : (src dst : F.Fin n) → Action

    record Route : Set where
      constructor route
      field
        ordinal threshold middle port : Nat
        action : Action
    open Route public

    armOf : Route → G.Arm
    armOf r = G.arm (ordinal r) (threshold r) (middle r) (port r) [] true

    arms : List Route → List G.Arm
    arms [] = []
    arms (r ∷ rs) = armOf r ∷ arms rs

    result : Action → Vector → N.State
    result fault xs = trapTarget , xs
    result (access src dst) xs =
      successTarget , Phi.sourceWrite updated ps updated
      where
      updated = L.put dst (L.get src xs) xs

    -- Independently specified first applicable source action.
    selectSource : Nat → List Route → Vector → Maybe N.State
    selectSource x [] xs = nothing
    selectSource x (r ∷ rs) xs with threshold r ≤? x
    ... | yes _ = just (result (action r) xs)
    ... | no _ = selectSource x rs xs

    -- Each valid cell has its actual assignment and auxiliary edge
    -- descriptor. Fault has no body: its guard is already terminal.
    data ActionPlan : Action → Nat → Set where
      faultPlan : ActionPlan fault trapTarget
      accessPlan : ∀ {src dst q} →
        (sw : src ≡ work → ⊥) → (sd : src ≡ dst → ⊥) →
        (wd : work ≡ dst → ⊥) → Public dst →
        (e c good auxMid aux auxEntry phiStart phiMiddle phiEnd finalMid i j h : Nat) →
        Drain zero dst [] q e →
        Drain zero src ((work , 1) ∷ (dst , 1) ∷ []) e c →
        Drain zero work ((src , 1) ∷ []) c good →
        Jump.B.Certificate work good auxMid aux i →
        Jump.B.Certificate work aux auxEntry phiStart j →
        Phi.CapturePlan ps phiStart phiMiddle →
        Phi.InstallPlan ps phiMiddle phiEnd → Phi.UniqueSlots ps →
        Jump.B.Certificate work phiEnd finalMid successTarget h →
        boundary good ≡ false → boundary aux ≡ false → boundary phiEnd ≡ false →
        ActionPlan (access src dst) q

    executeAction : (a : Action) (q : Nat) → ActionPlan a q →
      (xs : Vector) → L.get work xs ≡ zero →
      Phi.SlotValues (λ p → zero) xs ps →
      Path (q , xs) (result a xs)
    executeAction fault .trapTarget faultPlan xs clean slots = emptyPath _
    executeAction (access src dst) q
      (accessPlan sw sd wd publicDst e c good auxMid aux auxEntry phiStart phiMiddle phiEnd finalMid i j h
        erase cap back first second phiCap phiInstall unique finish gp ap fp) xs clean slots =
      joinPath (assign src work dst sw sd wd q e c good erase cap back xs clean)
        (Publication.auxiliary updated ps good auxMid aux auxEntry phiStart phiMiddle phiEnd
          successTarget i j h first second phiCap phiInstall unique cleanAfter slotsAfter finalMid finish gp ap fp)
      where
      updated = L.put dst (L.get src xs) xs
      cleanAfter : L.get work updated ≡ zero
      cleanAfter = trans (L.getOther dst work (λ eq → wd (sym eq)) (L.get src xs) xs) clean
      slotsAfter : Phi.SlotValues (λ p → zero) updated ps
      slotsAfter = Phi.slotPutAway (λ p → zero) xs dst (L.get src xs) ps
        (Phi.publicAway dst publicDst ps) slots

    -- Certificates compare against the ENTIRE dispatch fibre. The
    -- prefix grows structurally, preserving original ordinal order.
    module At (pre : List G.Arm) (r : Route) (post : List Route) where
      module B = I.Arm pre (arms post) (ordinal r) (threshold r) (middle r) (port r)
      Certificate : Set
      Certificate = B.B.Certificate

      execute : Certificate → ActionPlan (action r) (port r) →
        (x residual : Nat) (xs : Vector) → x ≡ threshold r + residual →
        G.Earlier x pre → L.get index xs ≡ x → boundary dispatch ≡ false →
        L.get work xs ≡ zero → Phi.SlotValues (λ p → zero) xs ps →
        Path (dispatch , xs) (result (action r) xs)
      execute cert actionPlan x residual xs eq earlier ix privatePort clean slots =
        joinPath (B.guard cert residual xs
          (subst (λ y → G.Earlier y pre) eq earlier) (trans ix eq) privatePort)
          (executeAction (action r) (port r) actionPlan xs clean slots)

    -- A nonempty descending dispatch has a final zero arm.
    -- Extent 0 is one unconditional fault arm; extent 256 has no
    -- invalid arm, but still has its last valid address zero.
    data DispatchPlan : List G.Arm → List Route → Set where
      last : ∀ {pre r} → threshold r ≡ zero →
        At.Certificate pre r [] → ActionPlan (action r) (port r) →
        DispatchPlan pre (r ∷ [])
      more : ∀ {pre r rs} →
        At.Certificate pre r rs → ActionPlan (action r) (port r) →
        DispatchPlan (pre ++ (armOf r ∷ [])) rs →
        DispatchPlan pre (r ∷ rs)

    appendEarlier : (x : Nat) (pre : List G.Arm) (a : G.Arm) →
      G.Earlier x pre → x < G.threshold a →
      G.Earlier x (pre ++ (a ∷ []))
    appendEarlier x [] a G.done small = G.skip small G.done
    appendEarlier x (b ∷ bs) a (G.skip bound rest) small =
      G.skip bound (appendEarlier x bs a rest small)

    split : (x k : Nat) → k ≤ x → x ≡ k + (x ∸ k)
    split x k enough = sym (trans (+-comm k (x ∸ k)) (m∸n+n≡m enough))

    walk : (pre : List G.Arm) (rs : List Route) → DispatchPlan pre rs →
      (x : Nat) (xs : Vector) → G.Earlier x pre → L.get index xs ≡ x →
      boundary dispatch ≡ false → L.get work xs ≡ zero →
      Phi.SlotValues (λ p → zero) xs ps →
      Σ N.State (λ final → (selectSource x rs xs ≡ just final) × Path (dispatch , xs) final)
    walk pre (r ∷ []) (last zeroThreshold cert plan) x xs earlier ix privatePort clean slots
      with threshold r ≤? x
    ... | yes enough = result (action r) xs , (refl ,
      At.execute pre r [] cert plan x (x ∸ threshold r) xs
        (split x (threshold r) enough) earlier ix privatePort clean slots)
    ... | no absent = ⊥-elim (absent (subst (λ k → k ≤ x) (sym zeroThreshold) z≤n))
    walk pre (r ∷ rs) (more cert plan rest) x xs earlier ix privatePort clean slots
      with threshold r ≤? x
    ... | yes enough = result (action r) xs , (refl ,
      At.execute pre r rs cert plan x (x ∸ threshold r) xs
        (split x (threshold r) enough) earlier ix privatePort clean slots)
    ... | no absent = walk (pre ++ (armOf r ∷ [])) rs rest x xs
      (appendEarlier x pre (armOf r) earlier (≰⇒> absent)) ix privatePort clean slots

    selectedBoundary : (rs : List Route) (x : Nat) (xs : Vector) (final : N.State) →
      boundary successTarget ≡ true → boundary trapTarget ≡ true →
      selectSource x rs xs ≡ just final → boundary (proj₁ final) ≡ true
    selectedBoundary [] x xs final success trap ()
    selectedBoundary (r ∷ rs) x xs final success trap eq with threshold r ≤? x
    ... | no _ = selectedBoundary rs x xs final success trap eq
    ... | yes _ = finish (action r) eq
      where
      finish : (a : Action) → just (result a xs) ≡ just final → boundary (proj₁ final) ≡ true
      finish fault refl = trap
      finish (access src dst) refl = success

    run : (rs : List Route) → DispatchPlan [] rs → Entry.B.Certificate →
      (xs : Vector) → L.get work xs ≡ zero → Phi.SlotValues (λ p → zero) xs ps →
      boundary pc ≡ true → boundary dispatch ≡ false →
      boundary successTarget ≡ true → boundary trapTarget ≡ true →
      Σ N.State (λ final → (selectSource (L.get index xs) rs xs ≡ just final) ×
        Σ Nat (λ k → Σ (List Nat) (λ os → E.LocalMacro (pc , xs) k os final)))
    run rs plan admission xs clean slots source privatePort success trap
      with walk [] rs plan (L.get index xs) xs G.done refl privatePort clean slots
    ... | final , (selected , path) =
      final , (selected , Entry.enter admission xs source path
        (selectedBoundary rs (L.get index xs) xs final success trap selected))


    -- Bind the numeric route order to the ORIGINAL source address map.
    -- For load, cell i = (memory[base+i], dst); for store it is
    -- (src, memory[base+i]). This map is not recovered from row shape.
    module AddressMap (cell : Nat → F.Fin n × F.Fin n) where

      cellAction : Nat → Action
      cellAction i = access (proj₁ (cell i)) (proj₂ (cell i))

      data Valid : Nat → List Route → Set where
        bottom : ∀ {r} → threshold r ≡ zero →
          action r ≡ cellAction zero → Valid zero (r ∷ [])
        above : ∀ {k r rs} → threshold r ≡ suc k →
          action r ≡ cellAction (suc k) → Valid k rs →
          Valid (suc k) (r ∷ rs)

      validSelect : (k x : Nat) (rs : List Route) → Valid k rs →
        x ≤ k → (xs : Vector) →
        selectSource x rs xs ≡ just (result (cellAction x) xs)
      validSelect zero zero (r ∷ []) (bottom thresholdZero actionZero) z≤n xs
        rewrite thresholdZero | actionZero = refl
      validSelect (suc k) x (r ∷ rs) (above thresholdEq actionEq rest) bound xs
        rewrite thresholdEq with suc k ≤? x
      ... | yes enough rewrite actionEq | ≤-antisym enough bound = refl
      ... | no short = validSelect k x rs rest (≤-pred (≰⇒> short)) xs

      -- Source extent 256 deliberately lacks a fault arm. Its
      -- correctness uses byte admission, not an invented guard.
      data Extent : Nat → List Route → Set where
        emptyExtent : ∀ {r} → threshold r ≡ zero →
          action r ≡ fault → Extent zero (r ∷ [])
        partialExtent : ∀ {k r rs} → suc k < 256 →
          threshold r ≡ suc k → action r ≡ fault →
          Valid k rs → Extent (suc k) (r ∷ rs)
        byteExtent : ∀ {rs} → Valid 255 rs → Extent 256 rs

      sourceIndexed : Nat → Vector → N.State
      sourceIndexed extent xs with extent ≤? L.get index xs
      ... | yes _ = result fault xs
      ... | no _ = result (cellAction (L.get index xs)) xs

      mappingExact : (extent : Nat) (rs : List Route) → Extent extent rs →
        (xs : Vector) → L.get index xs < 256 →
        selectSource (L.get index xs) rs xs ≡ just (sourceIndexed extent xs)
      mappingExact zero (r ∷ []) (emptyExtent thresholdZero actionFault) xs byte
        rewrite thresholdZero | actionFault = refl
      mappingExact (suc k) (r ∷ rs) (partialExtent partial thresholdEq actionFault rest) xs byte
        rewrite thresholdEq with suc k ≤? L.get index xs
      ... | yes enough rewrite actionFault = refl
      ... | no short = validSelect k (L.get index xs) rs rest (≤-pred (≰⇒> short)) xs
      mappingExact 256 rs (byteExtent valid) xs byte with 256 ≤? L.get index xs
      ... | yes enough = ⊥-elim (<⇒≱ byte enough)
      ... | no short = validSelect 255 (L.get index xs) rs valid (≤-pred byte) xs

      justInjective : ∀ {x y : N.State} → just x ≡ just y → x ≡ y
      justInjective refl = refl

      exactSource : (extent : Nat) (rs : List Route) → Extent extent rs →
        DispatchPlan [] rs → Entry.B.Certificate →
        (xs : Vector) → L.get index xs < 256 →
        L.get work xs ≡ zero → Phi.SlotValues (λ p → zero) xs ps →
        boundary pc ≡ true → boundary dispatch ≡ false →
        boundary successTarget ≡ true → boundary trapTarget ≡ true →
        Σ Nat (λ k → Σ (List Nat) (λ os →
          E.LocalMacro (pc , xs) k os (sourceIndexed extent xs)))
      exactSource extent rs extentMap plan admission xs byte clean slots source privatePort success trap
        with run rs plan admission xs clean slots source privatePort success trap
      ... | final , (selected , (k , (os , path))) =
        k , (os , subst (E.LocalMacro (pc , xs) k os)
          (justInjective (trans (sym selected) (mappingExact extent rs extentMap xs byte))) path)

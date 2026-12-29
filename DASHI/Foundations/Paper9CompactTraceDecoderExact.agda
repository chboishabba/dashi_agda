module DASHI.Foundations.Paper9CompactTraceDecoderExact where

-- Literal P9GCD1 syntax, not a maximal-GCD assumption.
-- Four-byte big endian length, zero length = factor 1, nonzero
-- length = minimal big endian factor >=2. Postorder midpoint shape.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Data.Nat.DivMod using (_/_)
open import Relation.Nullary using (yes; no)
import DASHI.Foundations.Paper9IndependentReplayReuseExact as R
import DASHI.Foundations.HypergeometricBSplitIntegerMergeExact as S
import DASHI.Foundations.Paper9StablePrefixGaugeLiftExact as L
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as E
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import Data.Integer as I
import Data.Integer.Properties as IP

bind : ∀ {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
bind nothing f = nothing
bind (just a) f = f a

take : Nat → List Nat → Maybe (List Nat × List Nat)
take zero bytes = just ([] , bytes)
take (suc n) [] = nothing
take (suc n) (b ∷ bs) =
  bind (take n bs) (λ { (prefix , rest) → just (b ∷ prefix , rest) })

append : List Nat → List Nat → List Nat
append [] ys = ys
append (x ∷ xs) ys = x ∷ append xs ys

takeExact : ∀ n bytes prefix rest →
  take n bytes ≡ just (prefix , rest) → bytes ≡ append prefix rest
takeExact zero bytes .[] .bytes refl = refl
takeExact (suc n) [] prefix rest ()
takeExact (suc n) (b ∷ bs) prefix rest eq with take n bs in sub
... | nothing = ⊥-elim (impossible eq)
  where
  impossible : nothing ≡ just (prefix , rest) → ⊥
  impossible ()
... | just (xs , ys) with eq
... | refl = cong (b ∷_) (takeExact n bs xs ys sub)

readBE : Nat → List Nat → Maybe Nat
readBE acc [] = just acc
readBE acc (b ∷ bs) with b <? 256
... | no _ = nothing
... | yes _ = readBE (256 * acc + b) bs

readLength : List Nat → Maybe (Nat × List Nat)
readLength bytes = bind (take 4 bytes) (λ { (raw , rest) →
  bind (readBE zero raw) (λ n → just (n , rest)) })

positiveFactor : List Nat → Maybe Nat
positiveFactor [] = nothing
positiveFactor (zero ∷ bs) = nothing
positiveFactor (suc b ∷ bs) with readBE zero (suc b ∷ bs)
... | just (suc (suc n)) = just (suc n)
... | _ = nothing

-- Return factor predecessor, exactly the fork constructor's coordinate.
readFactor : List Nat → Maybe (Nat × List Nat)
readFactor bytes = bind (readLength bytes) step
  where
  step : Nat × List Nat → Maybe (Nat × List Nat)
  step (zero , rest) = just (zero , rest)
  step (suc n , rest) =
    bind (take (suc n) rest) (λ { (raw , tail) →
      bind (positiveFactor raw) (λ g → just (g , tail)) })

-- Fuel is explicit; n is the interval span. Every recursive edge
-- descends a fuel unit, with actual midpoint a+floor(n/2).
walk : Nat → Nat → Nat → List Nat → Maybe (R.Plan × List Nat)
walk zero a n bytes = nothing
walk (suc fuel) a zero bytes = nothing
walk (suc fuel) a 1 bytes = just (R.at a , bytes)
walk (suc fuel) a (suc (suc n)) bytes =
  bind (walk fuel a h bytes) (λ { (l , afterL) →
    bind (walk fuel (a + h) (suc (suc n) ∸ h) afterL) (λ { (r , afterR) →
      bind (readFactor afterR) (λ { (g , rest) → just (R.fork g l r , rest) }) }) })
  where h = suc (suc n) / 2

finish : R.Plan × List Nat → Maybe R.Plan
finish (p , []) = just p
finish (p , _ ∷ _) = nothing

decodeKey : R.Key → Maybe R.Plan
decodeKey (R.key a b bytes) with a <? b
... | no _ = nothing
... | yes _ = bind (walk (b ∸ a) a (b ∸ a) bytes) finish

-- Exact header and cutoff. 80 57 71 67 68 49 10 = P9GCD1 LF.
decodeTrace : List Nat → Maybe R.Plan
decodeTrace (80 ∷ 57 ∷ 71 ∷ 67 ∷ 68 ∷ 49 ∷ 10 ∷ bytes) =
  bind (readLength bytes) header
  where
  header : Nat × List Nat → Maybe R.Plan
  header (n , rest) with n ≤? 10000000
  ... | no _ = nothing
  ... | yes _ = decodeKey (R.key zero n rest)
decodeTrace _ = nothing

module Reuse = R.Reuse decodeKey

-- A checked arithmetic plan is still required: syntax cannot invent
-- divisibility or positive-denominator evidence. The actual native
-- division checker must instantiate this producer with its witnesses.
module Admission
  (check : (p : R.Plan) → Maybe (Σ S.SplitNode (R.Checked p))) where

  admit : (k : R.Key) → Maybe (Reuse.Receipt k)
  admit k with decodeKey k in decoded
  ... | nothing = nothing
  ... | just p with check p
  ...   | nothing = nothing
  ...   | just (x , checked) = just (Reuse.receipt p x decoded checked)


-- The signed quotient proposal is accepted only on exact multiplication.
quotient : I.ℤ → Nat → I.ℤ
quotient (I.+ n) d = I.+ (E.quot n d)
quotient (I.-[1+ n ]) d = I.- (I.+ (E.quot (suc n) d))

leftQuotient : Nat → S.SplitNode → S.SplitNode
leftQuotient d (S.node p q b t) = S.node (quotient p d) q b t

rightQuotient : Nat → S.SplitNode → S.SplitNode
rightQuotient d (S.node p q b t) = S.node p (quotient q d) b t

leftEvidence : ∀ d (x : S.SplitNode) →
  S.P x ≡ I._*_ (I.+ (suc d)) (S.P (leftQuotient d x)) →
  x ≡ L.inflateL (I.+ (suc d)) (leftQuotient d x)
leftEvidence d (S.node p q b t) eq = S.nodeExt eq refl refl refl

rightEvidence : ∀ d (x : S.SplitNode) →
  S.Q x ≡ I._*_ (I.+ (suc d)) (S.Q (rightQuotient d x)) →
  x ≡ L.inflateR (I.+ (suc d)) (rightQuotient d x)
rightEvidence d (S.node p q b t) eq = S.nodeExt refl eq refl refl

cutCheck : (d : Nat) (l r : S.SplitNode) → Maybe (L.Cut (suc d) l r)
cutCheck d l r
  with IP._≟_ (S.P l) (I._*_ (I.+ (suc d)) (S.P (leftQuotient d l)))
     | IP._≟_ (S.Q r) (I._*_ (I.+ (suc d)) (S.Q (rightQuotient d r)))
... | yes pe | yes qe = just record
  { left = leftQuotient d l
  ; right = rightQuotient d r
  ; leftExact = leftEvidence d l pe
  ; rightExact = rightEvidence d r qe
  }
... | _ | _ = nothing

positive : I.ℤ → Bool
positive (I.+ zero) = false
positive (I.+ (suc _)) = true
positive (I.-[1+ _ ]) = false

finishCut : ∀ {g l r x y} → R.Checked l x → R.Checked r y →
  L.Cut (suc g) x y → Maybe (Σ S.SplitNode (R.Checked (R.fork g l r)))
finishCut lc rc cut with positive (S.Q (L.right cut)) | positive (S.Q (L.reduced cut))
... | true | true = just (L.reduced cut , R.join lc rc cut)
... | _ | _ = nothing

checkPlan : (p : R.Plan) → Maybe (Σ S.SplitNode (R.Checked p))
checkPlan (R.at j) = just (CH.sourceLeaf j , R.literal j)
checkPlan (R.fork g l r) =
  bind (checkPlan l) (λ { (x , lc) →
    bind (checkPlan r) (λ { (y , rc) →
      bind (cutCheck g x y) (finishCut lc rc) }) })

module LiteralAdmission = Admission checkPlan

-- Pure concrete syntax and exact signed-division checked admission.
-- Native allocation caps and GMP instruction correspondence remain separate.
admitKey : (k : R.Key) → Maybe (Reuse.Receipt k)
admitKey = LiteralAdmission.admit

unitExample : decodeKey (R.key 0 2 (0 ∷ 0 ∷ 0 ∷ 0 ∷ [])) ≡
  just (R.fork 0 (R.at 0) (R.at 1))
unitExample = refl

nonunitExample : decodeKey (R.key 0 2 (0 ∷ 0 ∷ 0 ∷ 1 ∷ 2 ∷ [])) ≡
  just (R.fork 1 (R.at 0) (R.at 1))
nonunitExample = refl

wrongUnit : decodeKey (R.key 0 2 (0 ∷ 0 ∷ 0 ∷ 1 ∷ 1 ∷ [])) ≡ nothing
wrongUnit = refl

trailing : decodeKey (R.key 0 2 (0 ∷ 0 ∷ 0 ∷ 0 ∷ 7 ∷ [])) ≡ nothing
trailing = refl

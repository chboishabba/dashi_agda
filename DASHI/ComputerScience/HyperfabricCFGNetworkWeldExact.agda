module DASHI.ComputerScience.HyperfabricCFGNetworkWeldExact where

-- CFG instruction chart of the EXISTING computational network.
-- Conway, Minsky, classical control-flow graphs retain prior attribution.
-- JMD/SFM executable-vector direction; DASHI source weld, agent-assisted.
-- No arbitrary language completeness, kernel acceptance or optimizer claim.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.ComputerScience.HyperfabricUniversalHistoryExact as C
import DASHI.ComputerScience.HyperfabricBalancedExecutionExact as E
import DASHI.ComputerScience.HyperfabricGuardedStalkComputationExact as G
import DASHI.ComputerScience.HyperfabricFractranCompilerExact as F
import DASHI.ComputerScience.HyperfabricNetworkDecidabilityExact as D

-- Dense instruction vertices are the already-owned C.Program.
-- Labels/basic-block expansion is an upstream adapter, not a new ISA.
module CFG (p : C.Program) where
  module Source = C.Partial C.Config (C.referenceStep p)
  module Signed = C.Partial E.Config (E.step (E.compile p))
  module Frac = C.Partial F.State (F.two p)
  module Network = D.Network (Maybe C.Config) Source.liftStep

  signedStep : (s : C.Config) →
    E.step (E.compile p) (E.encode s) ≡ E.mapMaybe E.encode (C.referenceStep p s)
  signedStep s = trans (E.stepCorrect p s)
    (cong (E.mapMaybe E.encode) (C.stepCorrect p s))

  signedLift : (s : Maybe C.Config) →
    Signed.liftStep (E.mapMaybe E.encode s) ≡ E.mapMaybe E.encode (Source.liftStep s)
  signedLift nothing = refl
  signedLift (just s) = signedStep s

  signedAt : (s : C.Config) (n : Nat) →
    Signed.at (E.encode s) n ≡ E.mapMaybe E.encode (Source.at s n)
  signedAt s zero = refl
  signedAt s (suc n) = trans (cong Signed.liftStep (signedAt s n))
    (signedLift (Source.at s n))

  fracLift : (s : Maybe C.Config) →
    Frac.liftStep (E.mapMaybe F.encode s) ≡ E.mapMaybe F.encode (Source.liftStep s)
  fracLift nothing = refl
  fracLift (just s) = F.macroCorrect p s

  fracAt : (s : C.Config) (n : Nat) →
    Frac.at (F.encode s) n ≡ E.mapMaybe F.encode (Source.at s n)
  fracAt s zero = refl
  fracAt s (suc n) = trans (cong Frac.liftStep (fracAt s n))
    (fracLift (Source.at s n))

  reopen : Maybe F.State → Maybe C.Config
  reopen nothing = nothing
  reopen (just s) = F.decode s

  reopenEncode : (s : Maybe C.Config) → reopen (E.mapMaybe F.encode s) ≡ s
  reopenEncode nothing = refl
  reopenEncode (just s) = F.decodeEncode s

  fracAtDecoded : (s : C.Config) (n : Nat) →
    reopen (Frac.at (F.encode s) n) ≡ Source.at s n
  fracAtDecoded s n = trans (cong reopen (fracAt s n))
    (reopenEncode (Source.at s n))

  haltForward : ∀ {s} → Source.Halts s → Frac.Halts (F.encode s)
  haltForward {s} (n , eq) = n , trans (fracAt s n) (cong (E.mapMaybe F.encode) eq)

  haltBackward : ∀ {s} → Frac.Halts (F.encode s) → Source.Halts s
  haltBackward {s} (n , eq) = n , trans (sym (fracAtDecoded s n)) (cong reopen eq)

  networkAt : (s : C.Config) (n : Nat) →
    Network.at (just s) n ≡ Source.at s n
  networkAt s n = Network.atOrbit (just s) n

  wholeFracAt : (s : C.Config) (n : Nat) →
    Frac.H.pointAt (Frac.whole (F.encode s)) n ≡ E.mapMaybe F.encode (Network.at (just s) n)
  wholeFracAt s n = trans (Frac.encloseAt (F.encode s) n)
    (trans (fracAt s n) (cong (E.mapMaybe F.encode) (sym (networkAt s n))))

  indexedStep : (q : Nat) (ph : F.Phase)
    (s : E.Config) →
    F.step p (F.state q ph (E.counterA s) (E.counterB s))
    ≡ F.scan (F.block (C.fetch p q) q) (F.state q ph (E.counterA s) (E.counterB s))
  indexedStep q ph s = F.stepAt p q ph (E.counterA s) (E.counterB s)

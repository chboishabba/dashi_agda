module DASHI.Mathematics.NumberTheory.EisensteinSignedFutureReopeningExact where

open import DASHI.Core.Prelude
open import DASHI.Algebra.Trit using (Trit; neg; zer; pos)
import DASHI.Core.ConsumerRelativeReductionKernelExact as Reduction
import DASHI.Core.EfficientRecoverableQuotientExact as ERQ
import DASHI.Mathematics.NumberTheory.EisensteinSignedDigitConsumerExact as Digit
import DASHI.Mathematics.NumberTheory.EisensteinSignedFutureReductionExact as Future

-- Depth two only. At arbitrary depth the residual is a dependent path rank,
-- not a single global orientation. The executable path-count codec is
-- scripts/check_eisenstein_rank_reopen.py; its native proof remains separate.

firstSign : Digit.DigitPair → Trit
firstSign (neg , b) = neg
firstSign (zer , b) = b
firstSign (pos , b) = pos

flipSign : Trit → Trit
flipSign neg = pos
flipSign zer = zer
flipSign pos = neg

reopen : Future.Code → Trit → Digit.DigitPair
reopen ((zero , zero) , rest) s = zer , zer
reopen ((zero , suc b) , rest) s = zer , s
reopen ((suc a , zero) , rest) s = s , zer
reopen ((suc a , suc b) , ((c , zero) , rest)) s = s , s
reopen ((suc a , suc b) , ((c , suc d) , rest)) s = s , flipSign s

reopenExact : (x : Digit.DigitPair) →
  reopen (Future.encode x) (firstSign x) ≡ x
reopenExact (neg , neg) = refl
reopenExact (neg , zer) = refl
reopenExact (neg , pos) = refl
reopenExact (zer , neg) = refl
reopenExact (zer , zer) = refl
reopenExact (zer , pos) = refl
reopenExact (pos , neg) = refl
reopenExact (pos , zer) = refl
reopenExact (pos , pos) = refl

rotationResidual : Reduction.ExactResidualReopening Future.rotationReduction
rotationResidual =
  Reduction.exactResidualReopening Trit firstSign reopen reopenExact

-- Paper 9's existing witness-recoverable quotient owner, instantiated on
-- exactly the same original signed pair. Verification is full equality.
pairProblem : ERQ.WitnessProblem
pairProblem = ERQ.witnessProblem Digit.DigitPair Digit.DigitPair (λ x w → w ≡ x)

pairRecoverable : ERQ.WitnessRecoverableQuotient pairProblem
pairRecoverable =
  ERQ.witnessRecoverableQuotient Future.Code Trit Future.encode
    firstSign reopen reopenExact

-- This native witness does not claim an all-depth cost bound or that every
-- element of the ambient product Code is reachable.

module DASHI.Biology.EmbodiedMazeInquiryExact where

open import DASHI.Core.Prelude using (_≡_; refl; ⊥)
open import DASHI.Biology.EmbodiedOODALearningExact using
  (InquiryWitness; inquiryCannotFactor)

-- Finite corridor witness: identical local view, goal two cells behind
-- or ahead. The initial heading faces forward. LOOK distinguishes the
-- two worlds, as in scripts/x369_egocentric_maze.py (LeechTransformer #5).
-- This is an abstraction of the two concrete layouts, not a learned policy.
data World : Set where
  behind ahead : World

data LocalView : Set where
  sameCorridor : LocalView

data Move : Set where
  backward forward : Move

observe : World → LocalView
observe _ = sameCorridor

optimalFirst : World → Move
optimalFirst behind = backward
optimalFirst ahead = forward

different : backward ≡ forward → ⊥
different ()

corridorWitness : InquiryWitness observe sameCorridor optimalFirst
corridorWitness = record
  { left = behind
  ; right = ahead
  ; leftLive = refl
  ; rightLive = refl
  ; separates = different
  }

noLocalOptimalPolicy : (f : LocalView → Move) →
  ((w : World) → optimalFirst w ≡ f (observe w)) → ⊥
noLocalOptimalPolicy = inquiryCannotFactor corridorWitness

data Scan : Set where
  noGoal visibleGoal : Scan

look : World → Scan
look behind = noGoal
look ahead = visibleGoal

choose : Scan → Move
choose noGoal = backward
choose visibleGoal = forward

scanSufficient : (w : World) → optimalFirst w ≡ choose (look w)
scanSufficient behind = refl
scanSufficient ahead = refl

-- Source theorem only: the scan costs an action and resolves this
-- decision conflict; it is not asserted globally shortest or universally
-- sufficient in arbitrary mazes. Learning this inquiry remains empirical.

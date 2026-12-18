module DASHI.Moonshine.CM163BishopHecke41AdaptiveGMPAcceptanceExact where

-- SOURCE-WRITTEN / KERNEL PENDING.
-- Only finite backend receipts remain parameters: prefix ratios,
-- strict dyadic square-root witness, and exact decimal cross bounds.
import DASHI.Moonshine.CM163BishopHecke41OriginalGlobalAcceptanceExact as Original
import DASHI.Foundations.BishopChudnovskyAdaptiveDyadicWindowExact as Adaptive

open Adaptive.FromPrefixes Original.sameReal public

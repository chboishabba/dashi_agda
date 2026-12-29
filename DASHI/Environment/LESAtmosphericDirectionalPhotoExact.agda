module DASHI.Environment.LESAtmosphericDirectionalPhotoExact where

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational using (ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Foundations.BalancedTernaryAntipodal369OrbitHierarchyExact as Orbit
import DASHI.Environment.LESAtmosphericNonlinearPhotoExact as Photo

-- One shared even displacement weight, two independent oriented products.
-- Division-cleared identity; a signed receiver may distinguish the directions.
paired-observation : ∀ w a b u v →
  (w * (a * u + b * v)) + (w * (a * u + b * v))
  ≡ w * ((a + b) * (u + v) + (a - b) * (u - v))
paired-observation = Ring.solve-∀

-- Arrival-bin aggregation is distributive, not cancellation of provenance.
arrival-merge : ∀ w a b → w * a + w * b ≡ w * (a + b)
arrival-merge = Ring.solve-∀

-- For m>0 and n=m+s*h>0, divide by 2*m*m*n to obtain
-- U(x+h)-U(x)-h*U'(x) = d²*s²*h²/(2*m²*n).
-- This finite remainder is the curvature payment at an active reaction root.
reaction-storage-remainder : ∀ d m s h →
  d * d * (m - (m + s * h)) * m
    + d * d * s * h * (m + s * h)
  ≡ d * d * s * s * h * h
reaction-storage-remainder = Ring.solve-∀

open Orbit using (nineDecomposesAsCentrePlusFourPairs; antipodalClass9CountIsFive) public
open Photo using (photo-charge; photo-heavy; photo-energy; emission-energy; route-weighted-abs) public
-- Rectangular offset enumeration, clipped-root order argument, numerical
-- rounding and full active-limiter chronological lifting remain unpaid.

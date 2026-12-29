module DASHI.Foundations.BishopPiDecimalRetainedEdgeFrameExact where

-- Source-written; kernel pending. Reuse the existing retained-frame
-- and coarse/fine reopening owners, not another hyperfabric ontology.
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Core.CoarseFineRelativeFibreExact as Fibre
import DASHI.Analysis.RHGRHIndexedZeroZetaPhaseResidualWeldExact as Phase
import DASHI.Analysis.RHGRHIndexedZeroZetaTransitionSquareExact as Transition
import DASHI.Foundations.BishopPiDecimalValuationDeBruijnExact as Edge

-- Both projections are already exact finite coordinate charts.
outReopening : ∀ m → Fibre.CoarseFineReopening (Edge.Word (suc m))
outReopening m = record
  { Coarse = Edge.Word m
  ; RelativeFine = Edge.Digit
  ; coarse = Edge.source m
  ; relativeFine = λ e → proj₂ (Edge.outSplit m e)
  ; reopen = λ w d → Edge.outJoin m (w , d)
  ; reopenExact = Edge.outJoinSplit m
  }

inReopening : ∀ m → Fibre.CoarseFineReopening (Edge.Word (suc m))
inReopening m = record
  { Coarse = Edge.Word m
  ; RelativeFine = Edge.Digit
  ; coarse = Edge.target m
  ; relativeFine = λ e → proj₁ (Edge.inSplit m e)
  ; reopen = λ w d → Edge.inJoin m (d , w)
  ; reopenExact = Edge.inJoinSplit m
  }

-- Product lift with the original independent indexed zero/phase frame.
-- Does not assign a C3 phase to arbitrary decimal states.
FramedEdge : Nat → Set → Set → Set → Set
FramedEdge m I S R = Edge.Word (suc m) × Phase.IndexedZeroPhaseFrame I S R

FramedChart : Nat → Set → Set → Set → Set
FramedChart m I S R = Edge.Word m × (Edge.Digit × Phase.IndexedZeroPhaseFrame I S R)

outFrame : ∀ m {I S R} → FramedEdge m I S R → FramedChart m I S R
outFrame m (e , f) = Edge.source m e , (proj₂ (Edge.outSplit m e) , f)

inFrame : ∀ m {I S R} → FramedEdge m I S R → FramedChart m I S R
inFrame m (e , f) = Edge.target m e , (proj₁ (Edge.inSplit m e) , f)

outReopen : ∀ m {I S R} → FramedChart m I S R → FramedEdge m I S R
outReopen m (w , (d , f)) = Edge.outJoin m (w , d) , f

inReopen : ∀ m {I S R} → FramedChart m I S R → FramedEdge m I S R
inReopen m (w , (d , f)) = Edge.inJoin m (d , w) , f

outRoundTrip : ∀ m {I S R} (e : FramedEdge m I S R) →
  outReopen m (outFrame m e) ≡ e
outRoundTrip m (e , f) = cong (λ x → x , f) (Edge.outJoinSplit m e)

inRoundTrip : ∀ m {I S R} (e : FramedEdge m I S R) →
  inReopen m (inFrame m e) ≡ e
inRoundTrip m (e , f) = cong (λ x → x , f) (Edge.inJoinSplit m e)

outToIn : ∀ m {I S R} → FramedChart m I S R → FramedChart m I S R
outToIn m x = inFrame m (outReopen m x)

chartReflect : ∀ m {I S R} → FramedChart m I S R → FramedChart m I S R
chartReflect m (w , (d , f)) = w , (d , Phase.reflectFrame f)

chartAdvance : ∀ m {I S R} →
  (Phase.IndexedZeroPhaseFrame I S R → Phase.IndexedZeroPhaseFrame I S R) →
  FramedChart m I S R → FramedChart m I S R
chartAdvance m step (w , (d , f)) = w , (d , step f)

chartChangeReflects : ∀ m {I S R} (x : FramedChart m I S R) →
  outToIn m (chartReflect m x) ≡ chartReflect m (outToIn m x)
chartChangeReflects m (w , (d , f)) = refl

chartChangeAdvances : ∀ m {I S R} step (x : FramedChart m I S R) →
  outToIn m (chartAdvance m step x) ≡ chartAdvance m step (outToIn m x)
chartChangeAdvances m step (w , (d , f)) = refl

-- Real existing transition witness used for the square, not a new
-- assumption of arbitrary phase/time equivariance.
advanceReflects : ∀ m {I S R} {next : I → I}
  {step : Phase.IndexedZeroPhaseFrame I S R → Phase.IndexedZeroPhaseFrame I S R} →
  Transition.SourceIndexedPhaseStep next step →
  (x : FramedChart m I S R) →
  chartAdvance m step (chartReflect m x) ≡ chartReflect m (chartAdvance m step x)
advanceReflects m weld (w , (d , f)) =
  cong (λ z → w , (d , z)) (Transition.indexedReflectionSquare weld f)

-- Chart changes preserve the entire frame, including observed zero,
-- without asserting that zero means a missing decimal edge.
chartFrameRetained : ∀ m {I S R} (x : FramedChart m I S R) →
  proj₂ (proj₂ (outToIn m x)) ≡ proj₂ (proj₂ x)
chartFrameRetained m (w , (d , f)) = refl

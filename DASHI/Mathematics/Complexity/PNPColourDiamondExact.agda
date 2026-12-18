module DASHI.Mathematics.Complexity.PNPColourDiamondExact where

-- JMD/DASHI integration; classical 3-colour diamond reduction.
-- Reuses §109's original signed graph equivalence. Kernel pending.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Base369 using (TriTruth; tri-low; tri-mid; tri-high)
open import Data.Empty using (⊥; ⊥-elim)
import DASHI.Combinatorics.GraphColouringHomomorphismCoreExact as G
import DASHI.Mathematics.Complexity.PNPF3CollectiveNormalExact as P
open P.ColouringResidual using (Different; SignedGraph; toColouring)

diamond : ∀ a b c d → Different a b → Different a c → Different b c →
  Different a d → Different b d → c ≡ d
diamond tri-low tri-low tri-low tri-low ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-low tri-low tri-low tri-mid ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-low tri-low tri-low tri-high ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-low tri-low tri-mid tri-low ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-low tri-low tri-mid tri-mid ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-low tri-low tri-mid tri-high ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-low tri-low tri-high tri-low ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-low tri-low tri-high tri-mid ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-low tri-low tri-high tri-high ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-low tri-mid tri-low tri-low ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-low tri-mid tri-low tri-mid ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-low tri-mid tri-low tri-high ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-low tri-mid tri-mid tri-low ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-low tri-mid tri-mid tri-mid ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-low tri-mid tri-mid tri-high ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-low tri-mid tri-high tri-low ab ac bc ad bd = ⊥-elim (ad refl)
diamond tri-low tri-mid tri-high tri-mid ab ac bc ad bd = ⊥-elim (bd refl)
diamond tri-low tri-mid tri-high tri-high ab ac bc ad bd = refl
diamond tri-low tri-high tri-low tri-low ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-low tri-high tri-low tri-mid ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-low tri-high tri-low tri-high ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-low tri-high tri-mid tri-low ab ac bc ad bd = ⊥-elim (ad refl)
diamond tri-low tri-high tri-mid tri-mid ab ac bc ad bd = refl
diamond tri-low tri-high tri-mid tri-high ab ac bc ad bd = ⊥-elim (bd refl)
diamond tri-low tri-high tri-high tri-low ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-low tri-high tri-high tri-mid ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-low tri-high tri-high tri-high ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-mid tri-low tri-low tri-low ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-mid tri-low tri-low tri-mid ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-mid tri-low tri-low tri-high ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-mid tri-low tri-mid tri-low ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-mid tri-low tri-mid tri-mid ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-mid tri-low tri-mid tri-high ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-mid tri-low tri-high tri-low ab ac bc ad bd = ⊥-elim (bd refl)
diamond tri-mid tri-low tri-high tri-mid ab ac bc ad bd = ⊥-elim (ad refl)
diamond tri-mid tri-low tri-high tri-high ab ac bc ad bd = refl
diamond tri-mid tri-mid tri-low tri-low ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-mid tri-mid tri-low tri-mid ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-mid tri-mid tri-low tri-high ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-mid tri-mid tri-mid tri-low ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-mid tri-mid tri-mid tri-mid ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-mid tri-mid tri-mid tri-high ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-mid tri-mid tri-high tri-low ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-mid tri-mid tri-high tri-mid ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-mid tri-mid tri-high tri-high ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-mid tri-high tri-low tri-low ab ac bc ad bd = refl
diamond tri-mid tri-high tri-low tri-mid ab ac bc ad bd = ⊥-elim (ad refl)
diamond tri-mid tri-high tri-low tri-high ab ac bc ad bd = ⊥-elim (bd refl)
diamond tri-mid tri-high tri-mid tri-low ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-mid tri-high tri-mid tri-mid ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-mid tri-high tri-mid tri-high ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-mid tri-high tri-high tri-low ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-mid tri-high tri-high tri-mid ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-mid tri-high tri-high tri-high ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-high tri-low tri-low tri-low ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-high tri-low tri-low tri-mid ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-high tri-low tri-low tri-high ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-high tri-low tri-mid tri-low ab ac bc ad bd = ⊥-elim (bd refl)
diamond tri-high tri-low tri-mid tri-mid ab ac bc ad bd = refl
diamond tri-high tri-low tri-mid tri-high ab ac bc ad bd = ⊥-elim (ad refl)
diamond tri-high tri-low tri-high tri-low ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-high tri-low tri-high tri-mid ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-high tri-low tri-high tri-high ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-high tri-mid tri-low tri-low ab ac bc ad bd = refl
diamond tri-high tri-mid tri-low tri-mid ab ac bc ad bd = ⊥-elim (bd refl)
diamond tri-high tri-mid tri-low tri-high ab ac bc ad bd = ⊥-elim (ad refl)
diamond tri-high tri-mid tri-mid tri-low ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-high tri-mid tri-mid tri-mid ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-high tri-mid tri-mid tri-high ab ac bc ad bd = ⊥-elim (bc refl)
diamond tri-high tri-mid tri-high tri-low ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-high tri-mid tri-high tri-mid ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-high tri-mid tri-high tri-high ab ac bc ad bd = ⊥-elim (ac refl)
diamond tri-high tri-high tri-low tri-low ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-high tri-high tri-low tri-mid ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-high tri-high tri-low tri-high ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-high tri-high tri-mid tri-low ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-high tri-high tri-mid tri-mid ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-high tri-high tri-mid tri-high ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-high tri-high tri-high tri-low ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-high tri-high tri-high tri-mid ab ac bc ad bd = ⊥-elim (ab refl)
diamond tri-high tri-high tri-high tri-high ab ac bc ad bd = ⊥-elim (ab refl)

forcedColour : ∀ {g} (f : G.ProperColouring g TriTruth Different)
  {u v a b : G.Vertex g} → G.Adj g u v → G.Adj g u a → G.Adj g v a →
  G.Adj g u b → G.Adj g v b → G.onVertex f a ≡ G.onVertex f b
forcedColour f uv ua va ub vb =
  diamond _ _ _ _ (G.preservesAdj f uv) (G.preservesAdj f ua)
    (G.preservesAdj f va) (G.preservesAdj f ub) (G.preservesAdj f vb)

signedForcedColour : ∀ {g} (s : SignedGraph g)
  {u v a b : G.Vertex g} → G.Adj g u v → G.Adj g u a → G.Adj g v a →
  G.Adj g u b → G.Adj g v b →
  G.onVertex (toColouring s) a ≡ G.onVertex (toColouring s) b
signedForcedColour s = forcedColour (toColouring s)

diamondClash : ∀ {g} (s : SignedGraph g)
  {u v a b : G.Vertex g} → G.Adj g u v → G.Adj g u a → G.Adj g v a →
  G.Adj g u b → G.Adj g v b → G.Adj g a b → ⊥
diamondClash s uv ua va ub vb ab =
  G.preservesAdj (toColouring s) ab (signedForcedColour s uv ua va ub vb)

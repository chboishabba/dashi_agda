import Mathlib
namespace DASHI.Portfolio80
-- Source: pass79 balanced potentials; classical linear duality.
theorem cycleWitness (a b c : ℝ) :
    (a-b)+(b-c)+(c-a)=0 := by ring
theorem balanceWitness (a b c d e f : ℝ)
    (ha : a+b+c=0) (hb : d+e+f=0) :
    (a-d)+(b-e)+(c-f)=0 := by linarith
theorem incompatibleDual (x y z : ℝ) (h : x=y) (hn : x≠z) : y≠z := by
  intro he
  exact hn (h.trans he)
theorem namedDemandExclusion {α : Type} (live demand chosen : α → Prop)
    (conflict : α → α → Prop) (j : α)
    (hHit : ∃ k, demand k ∧ chosen k)
    (hLive : ∀ k, chosen k → live k)
    (hKill : ∀ k, demand k → live k → conflict j k)
    (hCompat : ∀ k, chosen j → chosen k → ¬ conflict j k) :
    ¬ chosen j := by
  intro hj
  obtain ⟨k, hd, hk⟩ := hHit
  exact hCompat k hj hk (hKill k hd (hLive k hk))
end DASHI.Portfolio80

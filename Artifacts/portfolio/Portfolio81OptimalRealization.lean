import Mathlib
namespace DASHI.Portfolio81
theorem energySplit (e cross gain : ℝ) (h : cross = 0) :
    e + 2 * cross + gain = e + gain := by rw [h]; ring
theorem strictEnergy (e gain : ℝ) (h : 0 < gain) : e < e + gain := by linarith
theorem bankGuardAntitone {α : Type} (b b' child : α → Prop)
    (h : ∀ j, b j → b' j) (guard : ∀ j, b' j → child j) :
    ∀ j, b j → child j := fun j hj => guard j (h j hj)
theorem optionalTransport {X Y : Type} (v : X → Option Y) (G : X → Prop)
    (D : X → Y) (x y : X) (hs : v x = v y)
    (h : v x = some (D x)) (sound : ∀ z a, v z = some a → G z ∧ D z = a) :
    G y ∧ D y = D x := sound y (D x) (hs.symm.trans h)
end DASHI.Portfolio81

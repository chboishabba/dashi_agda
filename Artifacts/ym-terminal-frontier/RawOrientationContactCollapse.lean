import Mathlib

/-!
Johl Brown / DASHI. Finite algebra of the raw-orientation obstruction
in P.408. Standard group algebra and arithmetic-geometric mean.
The probability argument lives in the analytical owner. These are
written proofs of finite substeps, not an assumed physical loss theorem.
-/
set_option autoImplicit false
namespace DASHI.YM.RawContact

variable {G : Type*} [Group G]

theorem originalCorner (h u₀ u₁ u₂ u₃ : G) :
    (h*u₀)*u₁*u₂⁻¹*(h*u₃)⁻¹ =
      h*(u₀*u₁*u₂⁻¹*u₃⁻¹)*h⁻¹ := by
  group

theorem mixedCorner (h v₀ u₁ v₂ u₃ : G) :
    v₀*u₁*v₂⁻¹*(h*u₃)⁻¹ =
      (v₀*u₁*v₂⁻¹*u₃⁻¹)*h⁻¹ := by
  group

def mixedHolonomyEquiv (a b : G) : G ≃ G where
  toFun h := a*h⁻¹*b
  invFun v := (a⁻¹*v*b⁻¹)⁻¹
  left_inv h := by group
  right_inv v := by group

noncomputable section

theorem harmonicPairCap {a b H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hH : 0 ≤ H)
    (hcap : H*(a+b) ≤ 8*a*b) :
    H ≤ 4*(Real.sqrt a * Real.sqrt b) := by
  let t := Real.sqrt a * Real.sqrt b
  have ht : 0 < t := mul_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)
  have ht2 : t^2 = a*b := by
    dsimp [t]
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have hsum : 2*t ≤ a+b := by
    dsimp [t]
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b),
      Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have h2 : H*(2*t) ≤ 8*a*b :=
    le_trans (mul_le_mul_of_nonneg_left hsum hH) hcap
  change H ≤ 4*t
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) ht
  nlinarith [hp, h2, ht2]

theorem contactPointwise {a b H B rect : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hH : 0 ≤ H)
    (hcap : H*(a+b) ≤ 8*a*b) (hrect : rect^2 ≤ 64*B^2) :
    H*rect^2/32 ≤ 8*B^2*(Real.sqrt a*Real.sqrt b) := by
  calc
    H*rect^2/32 ≤ H*(64*B^2)/32 := by
      linarith [mul_le_mul_of_nonneg_left hrect hH]
    _ = (2*B^2)*H := by ring
    _ ≤ (2*B^2)*(4*(Real.sqrt a*Real.sqrt b)) :=
      mul_le_mul_of_nonneg_left (harmonicPairCap ha hb hH hcap)
        (by positivity)
    _ = _ := by ring

end
end DASHI.YM.RawContact

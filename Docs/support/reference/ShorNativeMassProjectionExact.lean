import ShorCertifiedAngleEnclosureExact

/-! Same-object row mass and precision receiver. The row quotient
identities are finite receipts on the actual final coefficient lists,
not independent witnesses of a correct probability distribution.
No claim of native serialization or kernel acceptance here. -/
namespace DASHI.ShorNativeMassProjectionExact
open Polynomial
open DASHI.ShorPolynomialReceiptWeldExact
open DASHI.ShorDenseRootInterpretationExact
open DASHI.ShorCanonicalComplexCharacterExact
open DASHI.ShorBornCumulativeWeldExact
open DASHI.ShorBornMassEnclosureExact
open DASHI.ShorEnclosedMassCutExact
open DASHI.ShorCertifiedAngleEnclosureExact
open DASHI.ShorRationalEnclosureAlgebraExact
open DASHI.ShorGridLawCouplingExact
open scoped BigOperators ENNReal
noncomputable section
variable {Target : Type*} [Fintype Target]

def rowMassRaw (M N : ℕ+) (t : Matrix (ZMod N) Target (List ℚ))
    (i : ZMod N) : ℚ[X] :=
  ∑ j : Target, reciprocalRaw M (t i j) * encode (t i j)

theorem rowMassRaw_eval (M N : ℕ+) (t : Matrix (ZMod N) Target (List ℚ))
    (i : ZMod N) :
    ((rowMassRaw M N t i).eval₂ (algebraMap ℚ ℂ) (root M)).re =
      rowMass (representedTable M N t) i := by
  simp only [rowMassRaw,eval₂_sum,eval₂_mul,reciprocalRaw_eval,
    complexEval_encode,Complex.re_sum,starMulReal,rowMass,representedTable]

theorem rowMass_receipt (M N : ℕ+) (t : Matrix (ZMod N) Target (List ℚ))
    (m q : ZMod N → List ℚ)
    (h : ∀ i, rowMassRaw M N t i =
      encode (m i)+encode (modulusList M)*encode (q i))
    (i : ZMod N) :
    (complexEval (root M) (m i)).re = rowMass (representedTable M N t) i := by
  rw [← conserved_root_eval M _ _ _ (h i),rowMassRaw_eval]

def massLists (N : ℕ+) (m : ZMod N → List ℚ) : List (List ℚ) :=
  List.ofFn (fun i : Fin (N:ℕ) => m (ZMod.finEquiv N i))

def massBalls (M : ℕ+) (b : ℕ) (ms : List (List ℚ)) : List Ball :=
  ms.map (projectReal (realPowerBall M b (precisionBits b) (32+2*b)))

def massL1 (ms : List (List ℚ)) : ℚ :=
  (ms.map coefficientL1).sum

theorem pair_maps {A B C : Type*} (xs : List A) (f : A → B) (g : A → C)
    (R : B → C → Prop) (h : ∀ x ∈ xs, R (f x) (g x)) :
    List.Forall₂ R (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem massBalls_sound (M : ℕ+) (b : ℕ) (hb : 1 ≤ b)
    (ms : List (List ℚ)) :
    List.Forall₂ Contains (massBalls M b ms)
      (ms.map (fun a => (complexEval (root M) a).re)) := by
  unfold massBalls
  apply pair_maps
  intro a _
  exact projectReal_sound _ _ (fun j => (uniform_power_budget M b j hb).1) a

theorem massBalls_radius (M : ℕ+) (b : ℕ) (hb : 1 ≤ b)
    (ms : List (List ℚ)) :
    totalRadius (massBalls M b ms) ≤ massL1 ms*(4/(2:ℚ)^b) := by
  induction ms with
  | nil => simp [massBalls,massL1,totalRadius]
  | cons a as ih =>
    have ha := projectReal_radius
      (realPowerBall M b (precisionBits b) (32+2*b)) (4/(2:ℚ)^b)
      (fun j => (uniform_power_budget M b j hb).2) a
    change (projectReal _ a).radius + totalRadius (massBalls M b as) ≤
      (coefficientL1 a+massL1 as)*(4/(2:ℚ)^b)
    rw [add_mul]
    exact add_le_add ha ih

theorem massLists_weights (M N : ℕ+) (t : Matrix (ZMod N) Target (List ℚ))
    (m q : ZMod N → List ℚ)
    (h : ∀ i, rowMassRaw M N t i =
      encode (m i)+encode (modulusList M)*encode (q i))
    (hunit : totalMass (representedTable M N t)=1) :
    (massLists N m).map (fun a => (complexEval (root M) a).re) =
      weights (representedTable M N t) := by
  rw [massLists,List.map_ofFn]
  unfold weights
  congr 1
  funext i
  simp only [Function.comp_def,probability,hunit,div_one]
  exact rowMass_receipt M N t m q h _

theorem nativeMass_event_budget (M N : ℕ+) (t : Matrix (ZMod N) Target (List ℚ))
    (m q : ZMod N → List ℚ)
    (h : ∀ i, rowMassRaw M N t i =
      encode (m i)+encode (modulusList M)*encode (q i))
    (hunit : totalMass (representedTable M N t)=1)
    (b : ℕ) (hb : 1 ≤ b) (eps delta : ℝ) (he : 0 ≤ eps)
    (pay : 8*(massL1 (massLists N m):ℝ) ≤ eps*(2:ℝ)^b)
    (d : ℕ) [NeZero d]
    (precision : 4*((N:ℝ)+1)*eps ≤ delta)
    (grid : 4*((N:ℝ)+1)/(d:ℝ) ≤ delta)
    (pred : ℕ → Bool) :
    let ws := weights (representedTable M N t)
    let c := unitCuts (clippedUnitBounds (massBalls M b (massLists N m)))
    gridLaw ws.length c d none ≤ ENNReal.ofReal delta ∧
      uniformUnit (gridPredicateEvent ws.length c d pred) ≤
        uniformUnit (originalPredicateEvent ws pred) ∧
      uniformUnit (originalPredicateEvent ws pred) ≤
        uniformUnit (gridPredicateEvent ws.length c d pred)+ENNReal.ofReal delta := by
  dsimp
  let ws := weights (representedTable M N t)
  let bs := massBalls M b (massLists N m)
  have hs := massBalls_sound M b hb (massLists N m)
  rw [massLists_weights M N t m q h hunit] at hs
  have hr := massBalls_radius M b hb (massLists N m)
  have hr' : (totalRadius bs:ℝ) ≤
      (massL1 (massLists N m):ℝ)*(4/(2:ℝ)^b) := by
    exact_mod_cast hr
  have hp : 8*(massL1 (massLists N m):ℝ)/(2:ℝ)^b ≤ eps :=
    (div_le_iff₀ (by positivity)).2 pay
  have hpay : 2*(totalRadius bs:ℝ) ≤ eps := by
    calc
      _ ≤ 2*((massL1 (massLists N m):ℝ)*(4/(2:ℝ)^b)) :=
        mul_le_mul_of_nonneg_left hr' (by norm_num)
      _ = 8*(massL1 (massLists N m):ℝ)/(2:ℝ)^b := by ring
      _ ≤ _ := hp
  have hm : 0 < totalMass (representedTable M N t) := by rw [hunit]; norm_num
  exact clippedUnit_event_budget bs ws hs (weights_nonnegative _ hm)
    (weights_normalized _ hm) eps delta he hpay d
    (by simpa [ws,weights_length] using precision)
    (by simpa [ws,weights_length] using grid) pred

#print axioms rowMass_receipt
#print axioms massBalls_radius
#print axioms nativeMass_event_budget
end
end DASHI.ShorNativeMassProjectionExact

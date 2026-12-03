import PathCylinderTerminalSpectralExact

/-! Exact terminal marginal for supplied product factors on the
existing path-product model. Tensor product expansion, generating
functions and pair contractions are standard algebra.
No inference of a compact input from arbitrary dense data, no
general quantum simulation or cryptographic complexity claim. -/
namespace DASHI.PathCylinderFactorTerminalExact
open Matrix Polynomial
open DASHI.PathCylinderShellGramExact
open DASHI.PathCylinderTerminalSpectralExact
open scoped BigOperators Kronecker

def axisShell : Fin 3 → ℕ := ![0,1,3]

def shell : (r : ℕ) → Site r → ℕ
  | 0 => fun _ => 0
  | r+1 => fun p => shell r p.1 + axisShell p.2

theorem axis_eig (j : Fin 3) : pathEigenvalue j = (axisShell j : ℚ) := by
  fin_cases j <;> rfl

theorem shell_eig : ∀ r j, eig r j = (shell r j : ℚ)
  | 0, j => rfl
  | r+1, j => by
    change eig r j.1 + pathEigenvalue j.2 =
      ((shell r j.1 + axisShell j.2 : ℕ) : ℚ)
    rw [shell_eig, axis_eig, Nat.cast_add]

theorem shell_bound : ∀ r j, shell r j ≤ 3*r
  | 0, j => by simp [shell]
  | r+1, j => by
    have h := shell_bound r j.1
    have h' : axisShell j.2 ≤ 3 := by
      generalize j.2 = a
      fin_cases a <;> decide
    change shell r j.1 + axisShell j.2 ≤ 3*(r+1)
    omega

-- Recursive factor arrays use exactly the original Site product order.
def tailProduct : (r : ℕ) → (Fin r → Fin 3 → ℚ) → Site r → ℚ
  | 0, _, _ => 1
  | r+1, v, p => tailProduct r (fun i => v i.castSucc) p.1 * v (Fin.last r) p.2

def axisTransform (v : Fin 3 → ℚ) (j : Fin 3) : ℚ :=
  ∑ a, pathV j a * v a

theorem tail_transform : ∀ r (v : Fin r → Fin 3 → ℚ) (j : Site r),
    (∑ a, basis r j a * tailProduct r v a) =
      tailProduct r (fun i => axisTransform (v i)) j
  | 0, v, j => by simp [basis,tailProduct,Fin.sum_univ_one,Matrix.one_apply,Subsingleton.elim j (0 : Fin 1)]
  | r+1, v, j => by
    change (∑ a : Site r × Fin 3,
      (basis r j.1 a.1 * pathV j.2 a.2) *
        (tailProduct r (fun i => v i.castSucc) a.1 * v (Fin.last r) a.2)) = _
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ a : Site r,
          (basis r j.1 a * tailProduct r (fun i => v i.castSucc) a) *
          (∑ b : Fin 3, pathV j.2 b * v (Fin.last r) b) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by
        rw [← Finset.sum_mul,tail_transform]
        rfl

-- Unscaled rational Parseval weights; the integer implementation
-- multiplies the final coefficients by 6^r to avoid divisions.
def pairCoeff : (r : ℕ) → (Fin r → Fin 3 → ℚ) →
    (Fin r → Fin 3 → ℚ) → Site r → ℚ
  | 0, _, _, _ => 1
  | r+1, u, v, p =>
    pairCoeff r (fun i => u i.castSucc) (fun i => v i.castSucc) p.1 *
      (u (Fin.last r) p.2 * v (Fin.last r) p.2 / pathNorm p.2)

theorem pairCoeff_exact : ∀ r u v p,
    pairCoeff r u v p =
      weight r p * tailProduct r u p * tailProduct r v p
  | 0, u, v, p => by norm_num [pairCoeff,weight,tailProduct]
  | r+1, u, v, p => by
    simp only [pairCoeff,weight,tailProduct,pairCoeff_exact r]
    ring

def axisPoly (u v : Fin 3 → ℚ) : ℚ[X] :=
  ∑ j, monomial (axisShell j) (u j * v j / pathNorm j)

def pairPoly : (r : ℕ) → (Fin r → Fin 3 → ℚ) →
    (Fin r → Fin 3 → ℚ) → ℚ[X]
  | 0, _, _ => 1
  | r+1, u, v =>
    pairPoly r (fun i => u i.castSucc) (fun i => v i.castSucc) *
      axisPoly (u (Fin.last r)) (v (Fin.last r))

theorem pairPoly_expand : ∀ r u v,
    pairPoly r u v = ∑ j : Site r, monomial (shell r j) (pairCoeff r u v j)
  | 0, u, v => by simp [pairPoly,shell,pairCoeff,Fin.sum_univ_one]
  | r+1, u, v => by
    rw [pairPoly,pairPoly_expand r,axisPoly,Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [monomial_mul_monomial]
    rfl

theorem pairPoly_coeff (r : ℕ) (u v : Fin r → Fin 3 → ℚ) (s : ℕ) :
    (pairPoly r u v).coeff s =
      ∑ j : Site r, if shell r j = s then pairCoeff r u v j else 0 := by
  rw [pairPoly_expand]
  simp [Polynomial.finset_sum_coeff,coeff_monomial]

-- The selected terminal base vector at a fixed tail shell.
def baseTerminal (k t s : ℕ) (u : Site k → ℚ) (i : Site k) : ℚ :=
  ∑ j, invBasis k i j * ((3-eig k j-(s : ℚ))^t *
    (∑ a, basis k j a * u a))

-- Explicit original factor input (one real channel).
def factorInput {A : Type*} [Fintype A] (k r : ℕ)
    (u : A → Site k → ℚ) (v : A → Fin r → Fin 3 → ℚ) :
    Matrix (Site k × Site r) Unit ℚ :=
  fun p _ => ∑ a, u a p.1 * tailProduct r (v a) p.2

def spectralTerm {A : Type*} [Fintype A] (k r t : ℕ)
    (u : A → Site k → ℚ) (v : A → Fin r → Fin 3 → ℚ)
    (i : Site k) (j : Site r) : ℚ :=
  ∑ a, baseTerminal k t (shell r j) (u a) i *
    tailProduct r (fun l => axisTransform (v a l)) j

-- First pay exact separability on the original joint basis.
theorem joint_factor_transform {A : Type*} [Fintype A] (k r : ℕ)
    (u : A → Site k → ℚ) (v : A → Fin r → Fin 3 → ℚ) (i : Site k) (j : Site r) :
    (jointBasis k r * factorInput k r u v) (i,j) () =
      ∑ a, (∑ b, basis k i b * u a b) *
        tailProduct r (fun l => axisTransform (v a l)) j := by
  simp only [Matrix.mul_apply,jointBasis,factorInput,Matrix.kronecker_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type,← tail_transform r (v a) j,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem terminal_factor_transform {A : Type*} [Fintype A] (k r t : ℕ)
    (u : A → Site k → ℚ) (v : A → Fin r → Fin 3 → ℚ) (i : Site k) (j : Site r) :
    ((partialInverse k r *
      (diagonal (fun p => (3-jointEig k r p)^t) * jointBasis k r)) *
      factorInput k r u v) (i,j) () = spectralTerm k r t u v i j := by
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_apply]
  simp only [Matrix.diagonal_mul,partialInverse,Matrix.kronecker_apply,
    jointEig,Matrix.one_apply,Fintype.sum_prod_type]
  simp only [mul_ite,ite_mul,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp_rw [joint_factor_transform,shell_eig r,sub_sub,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  unfold baseTerminal
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  ring

-- Group the pair expansion by shell, instead of enumerating tail sites.
def compactMass {A : Type*} [Fintype A] (k r t : ℕ)
    (u : A → Site k → ℚ) (v : A → Fin r → Fin 3 → ℚ)
    (i : Site k) : ℚ :=
  ∑ s ∈ Finset.range (3*r+1), ∑ a, ∑ b,
    (pairPoly r (fun l => axisTransform (v a l))
      (fun l => axisTransform (v b l))).coeff s *
    baseTerminal k t s (u a) i * baseTerminal k t s (u b) i

-- The finite shell range includes every mode; no polynomial
-- coefficient outside the range can contribute to the readout.
theorem shell_contract (r : ℕ) (u v : Fin r → Fin 3 → ℚ)
    (f : ℕ → ℚ) :
    (∑ s ∈ Finset.range (3*r+1), (pairPoly r u v).coeff s * f s) =
      ∑ j : Site r, pairCoeff r u v j * f (shell r j) := by
  simp only [pairPoly_coeff,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ite_mul,zero_mul]
  rw [Finset.sum_ite_eq,Finset.mem_range,
    if_pos (Nat.lt_succ_of_le (shell_bound r j))]

theorem compact_mass_exact {A : Type*} [Fintype A] (k r t : ℕ)
    (u : A → Site k → ℚ) (v : A → Fin r → Fin 3 → ℚ)
    (i : Site k) :
    compactMass k r t u v i =
      ∑ j, weight r j * (spectralTerm k r t u v i j)^2 := by
  let U (a : A) (s : ℕ) := baseTerminal k t s (u a) i
  let V (a : A) := fun l => axisTransform (v a l)
  let F (s : ℕ) (a b : A) :=
    (pairPoly r (V a) (V b)).coeff s * (U a s * U b s)
  have regroup :
      (∑ s ∈ Finset.range (3*r+1), ∑ a, ∑ b, F s a b) =
        ∑ a, ∑ b, ∑ s ∈ Finset.range (3*r+1), F s a b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
  have pull :
      compactMass k r t u v i =
        ∑ s ∈ Finset.range (3*r+1), ∑ a, ∑ b, F s a b := by
    simp only [compactMass,F,U,V,mul_assoc]
  rw [pull,regroup]
  simp_rw [F,shell_contract]
  -- Reorder the actual pair-and-tail sum once, without reordering
  -- unrelated nested sums using a general simp rule.
  calc
    _ = ∑ a, ∑ j : Site r, ∑ b,
        pairCoeff r (V a) (V b) j * (U a (shell r j) * U b (shell r j)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ j : Site r, ∑ a, ∑ b,
        pairCoeff r (V a) (V b) j * (U a (shell r j) * U b (shell r j)) := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [spectralTerm,U,V,pow_two,Finset.mul_sum,Finset.sum_mul,pairCoeff_exact]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      dsimp [V]
      ring

theorem factor_terminal_marginal {A : Type*} [Fintype A] (k r t : ℕ)
    (u : A → Site k → ℚ) (v : A → Fin r → Fin 3 → ℚ)
    (i : Site k) :
    compactMass k r t u v i =
      ∑ j, ((shift (jointLap k r))^t * factorInput k r u v) (i,j) () ^ 2 := by
  rw [compact_mass_exact]
  have h := terminal_marginal k r t (factorInput k r u v) i
  simpa only [Fintype.sum_unique,terminal_factor_transform] using h

#print axioms pairPoly_expand
#print axioms pairPoly_coeff
#print axioms tail_transform
#print axioms terminal_factor_transform
#print axioms compact_mass_exact
#print axioms factor_terminal_marginal
end DASHI.PathCylinderFactorTerminalExact

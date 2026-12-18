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


-- Cut76: reopen a fixed active block, keeping the passive shell.
-- Original joint spectral coordinates and factorInput are retained.
-- Arbitrary noncommuting operations within the active block are
-- allowed. No assertion that arbitrary gates have a small active set.
section ActiveBlock
variable {A : Type*} [Fintype A]

inductive ActiveStep (k : ℕ) where
  | activeGate (G : Matrix (Site k) (Site k) ℚ)
  | shellFn (h : ℚ → ℚ)

-- local is in the original physical basis; shellFn is in the actual
-- spectral basis of the original joint path operator.
def activeMatrix (k : ℕ) (s : ℕ) : ActiveStep k → Matrix (Site k) (Site k) ℚ
  | .activeGate G => basis k * G * invBasis k
  | .shellFn h => diagonal (fun i => h (eig k i + (s : ℚ)))

def spectralStep (k r : ℕ) : ActiveStep k → Matrix (Site k × Site r) (Site k × Site r) ℚ
  | .activeGate G => (basis k * G * invBasis k) ⊗ₖ (1 : Matrix (Site r) (Site r) ℚ)
  | .shellFn h => diagonal (fun p => h (jointEig k r p))

-- Literal conjugation of any admitted active physical gate.
theorem local_intertwine (k r : ℕ) (G : Matrix (Site k) (Site k) ℚ) :
    spectralStep k r (.activeGate G) * jointBasis k r =
      jointBasis k r * (G ⊗ₖ (1 : Matrix (Site r) (Site r) ℚ)) := by
  unfold spectralStep jointBasis
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc (basis k * G),
    inv_left, Matrix.mul_one]

-- Pointwise action on a fixed passive mode: its entire identity,
-- not just its energy, stays unchanged. The active block depends
-- on that passive mode solely through its existing shell.
theorem spectralStep_fibre (k r : ℕ) (op : ActiveStep k)
    (X : Matrix (Site k × Site r) Unit ℚ) (i : Site k) (j : Site r) :
    (spectralStep k r op * X) (i,j) () =
      ∑ a, activeMatrix k (shell r j) op i a * X (a,j) () := by
  cases op with
  | activeGate G =>
    simp [spectralStep,activeMatrix,Matrix.mul_apply,Matrix.kronecker_apply,
      Fintype.sum_prod_type,Matrix.one_apply]
  | shellFn h =>
    simp [spectralStep,activeMatrix,Matrix.diagonal_mul,Matrix.diagonal,
      jointEig,shell_eig r]

def activeRun (k : ℕ) (s : ℕ) : List (ActiveStep k) →
    Matrix (Site k) Unit ℚ → Matrix (Site k) Unit ℚ
  | [], X => X
  | op :: ops, X => activeRun k s ops (activeMatrix k s op * X)

def spectralRun (k r : ℕ) : List (ActiveStep k) →
    Matrix (Site k × Site r) Unit ℚ → Matrix (Site k × Site r) Unit ℚ
  | [], X => X
  | op :: ops, X => spectralRun k r ops (spectralStep k r op * X)

def activeSource (k : ℕ) (u : Site k → ℚ) : Matrix (Site k) Unit ℚ :=
  fun i _ => ∑ b, basis k i b * u b

def blockColumn (k r : ℕ) (U : A → ℕ → Site k → ℚ)
    (v : A → Fin r → Fin 3 → ℚ) : Matrix (Site k × Site r) Unit ℚ :=
  fun p _ => ∑ a, U a (shell r p.2) p.1 *
    tailProduct r (fun l => axisTransform (v a l)) p.2

theorem blockColumn_step (k r : ℕ) (op : ActiveStep k)
    (U : A → ℕ → Site k → ℚ) (v : A → Fin r → Fin 3 → ℚ) :
    spectralStep k r op * blockColumn k r U v =
      blockColumn k r
        (fun a s i => ∑ b, activeMatrix k s op i b * U a s b) v := by
  ext p z
  rcases p with ⟨i,j⟩
  cases z
  rw [spectralStep_fibre]
  simp only [blockColumn,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

-- All-length run: no intermediate full field or passive mode table
-- required by this separated representation.
theorem blockColumn_run (k r : ℕ) (ops : List (ActiveStep k))
    (U : A → ℕ → Matrix (Site k) Unit ℚ) (v : A → Fin r → Fin 3 → ℚ) :
    spectralRun k r ops (blockColumn k r (fun a s i => U a s i ()) v) =
      blockColumn k r (fun a s i => activeRun k s ops (U a s) i ()) v := by
  induction ops generalizing U with
  | nil => rfl
  | cons op ops ih =>
    simp only [spectralRun,activeRun]
    rw [blockColumn_step]
    exact ih (fun a s => activeMatrix k s op * U a s)

theorem actual_block_run (k r : ℕ) (ops : List (ActiveStep k))
    (u : A → Site k → ℚ) (v : A → Fin r → Fin 3 → ℚ) :
    spectralRun k r ops (jointBasis k r * factorInput k r u v) =
      blockColumn k r (fun a s i => activeRun k s ops (activeSource k (u a)) i ()) v := by
  have hs : jointBasis k r * factorInput k r u v =
      blockColumn k r (fun a _ i => activeSource k (u a) i ()) v := by
    ext p z
    rcases p with ⟨i,j⟩
    cases z
    exact joint_factor_transform k r u v i j
  rw [hs]
  exact blockColumn_run k r ops (fun a _ => activeSource k (u a)) v



-- Invert the active coordinates only; the untouched modes remain in
-- the original weighted tail chart. This pays the selected active
-- site marginal without constructing the passive fine field.
def blockRead (k : ℕ) (U : A → ℕ → Site k → ℚ) (a : A) (s : ℕ) (i : Site k) : ℚ :=
  ∑ b, invBasis k i b * U a s b

theorem block_partial_inverse (k r : ℕ) (U : A → ℕ → Site k → ℚ)
    (v : A → Fin r → Fin 3 → ℚ) (i : Site k) (j : Site r) :
    (partialInverse k r * blockColumn k r U v) (i,j) () =
      ∑ a, blockRead k U a (shell r j) i *
        tailProduct r (fun l => axisTransform (v a l)) j := by
  simp only [Matrix.mul_apply,partialInverse,Matrix.kronecker_apply,
    Matrix.one_apply,Fintype.sum_prod_type]
  simp only [mul_ite,ite_mul,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [blockColumn,Finset.mul_sum,blockRead,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

-- Same original pairPoly shell contractor. Only the active readout
-- is changed from a single power to an arbitrary finite block run.
def blockMass (k r : ℕ) (U : A → ℕ → Site k → ℚ)
    (v : A → Fin r → Fin 3 → ℚ) (i : Site k) : ℚ :=
  ∑ s ∈ Finset.range (3*r+1), ∑ a, ∑ b,
    (pairPoly r (fun l => axisTransform (v a l))
      (fun l => axisTransform (v b l))).coeff s *
      (blockRead k U a s i * blockRead k U b s i)

theorem block_mass_exact (k r : ℕ) (U : A → ℕ → Site k → ℚ)
    (v : A → Fin r → Fin 3 → ℚ) (i : Site k) :
    blockMass k r U v i =
      ∑ j, weight r j * ((partialInverse k r * blockColumn k r U v) (i,j) ())^2 := by
  let V (a : A) := fun l => axisTransform (v a l)
  let F (s : ℕ) (a b : A) :=
    (pairPoly r (V a) (V b)).coeff s *
      (blockRead k U a s i * blockRead k U b s i)
  change (∑ s ∈ Finset.range (3*r+1), ∑ a, ∑ b, F s a b) = _
  have regroup :
      (∑ s ∈ Finset.range (3*r+1), ∑ a, ∑ b, F s a b) =
        ∑ a, ∑ b, ∑ s ∈ Finset.range (3*r+1), F s a b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
  rw [regroup]
  simp_rw [F,shell_contract]
  calc
    _ = ∑ a, ∑ j : Site r, ∑ b,
        pairCoeff r (V a) (V b) j *
          (blockRead k U a (shell r j) i * blockRead k U b (shell r j) i) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ j : Site r, ∑ a, ∑ b,
        pairCoeff r (V a) (V b) j *
          (blockRead k U a (shell r j) i * blockRead k U b (shell r j) i) := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [block_partial_inverse,pow_two,Finset.mul_sum,Finset.sum_mul,pairCoeff_exact]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      dsimp [V]
      ring

theorem actual_block_marginal (k r : ℕ) (ops : List (ActiveStep k))
    (u : A → Site k → ℚ) (v : A → Fin r → Fin 3 → ℚ) (i : Site k) :
    blockMass k r (fun a s j => activeRun k s ops (activeSource k (u a)) j ()) v i =
      ∑ j, weight r j *
        ((partialInverse k r * spectralRun k r ops
          (jointBasis k r * factorInput k r u v)) (i,j) ())^2 := by
  rw [actual_block_run]
  exact block_mass_exact k r _ v i

end ActiveBlock

#print axioms local_intertwine
#print axioms spectralStep_fibre
#print axioms actual_block_run
#print axioms actual_block_marginal



-- Cut77: exact open/close of one coordinate across the existing
-- active/passive chart. No new field, address or spectral basis.
section DynamicRechart
variable {A : Type*} [Fintype A]

def openBlock (k r : ℕ) (U : A → ℕ → Site k → ℚ)
    (v : A → Fin (r+1) → Fin 3 → ℚ) (a : A) (s : ℕ) (p : Site (k+1)) : ℚ :=
  U a (s + axisShell p.2) p.1 * axisTransform (v a (Fin.last r)) p.2

-- Rechart ((i,b),j) <-> (i,(j,b)). The original spectral coordinate
-- and total shell are unchanged, including the zero shell.
theorem open_block_exact (k r : ℕ) (U : A → ℕ → Site k → ℚ)
    (v : A → Fin (r+1) → Fin 3 → ℚ) (i : Site k) (j : Site r) (b : Fin 3) :
    blockColumn (k+1) r (openBlock k r U v)
      (fun a l => v a l.castSucc) ((i,b),j) () =
      blockColumn k (r+1) U v (i,(j,b)) () := by
  simp only [blockColumn,openBlock,shell,tailProduct]
  apply Finset.sum_congr rfl
  intro a _
  ring

-- Exact inverse certificate on the reachable passive shells. The
-- condition is deliberately stronger than a single observed mass.
-- It preserves the full signed field and every subsequent consumer.
def CanClose (k r : ℕ) (U : A → ℕ → Site (k+1) → ℚ)
    (W : A → ℕ → Site k → ℚ) (v : A → Fin (r+1) → Fin 3 → ℚ) : Prop :=
  ∀ a (j : Site r) (i : Site k) (b : Fin 3),
    U a (shell r j) (i,b) = openBlock k r W v a (shell r j) (i,b)

theorem close_block_exact (k r : ℕ) (U : A → ℕ → Site (k+1) → ℚ)
    (W : A → ℕ → Site k → ℚ) (v : A → Fin (r+1) → Fin 3 → ℚ)
    (h : CanClose k r U W v) (i : Site k) (j : Site r) (b : Fin 3) :
    blockColumn (k+1) r U (fun a l => v a l.castSucc) ((i,b),j) () =
      blockColumn k (r+1) W v (i,(j,b)) () := by
  calc
    _ = blockColumn (k+1) r (openBlock k r W v)
        (fun a l => v a l.castSucc) ((i,b),j) () := by
      simp only [blockColumn]
      apply Finset.sum_congr rfl
      intro a _
      rw [h a j i b]
    _ = _ := open_block_exact k r W v i j b

-- A spectral delta is represented by an actual physical factor, not
-- an independent spectral-carrier axiom.
def deltaPhysical (b : Fin 3) (x : Fin 3) : ℚ :=
  pathV b x / pathNorm b

theorem delta_transform (b j : Fin 3) :
    axisTransform (deltaPhysical b) j = if j=b then 1 else 0 := by
  fin_cases b <;> fin_cases j <;>
    norm_num [axisTransform,deltaPhysical,pathV,pathNorm,Fin.sum_univ_three]

-- Universal fallback: split one factor into at most three terms.
-- Shift the shell back only inside the selected spectral component;
-- values at unreachable shell/axis pairs are irrelevant.
def splitBlock (k : ℕ) (U : A → ℕ → Site (k+1) → ℚ)
    (ab : A × Fin 3) (s : ℕ) (i : Site k) : ℚ :=
  U ab.1 (s-axisShell ab.2) (i,ab.2)

def splitTail (r : ℕ) (v : A → Fin r → Fin 3 → ℚ)
    (ab : A × Fin 3) (l : Fin (r+1)) : Fin 3 → ℚ :=
  Fin.lastCases (deltaPhysical ab.2) (v ab.1) l

theorem split_close_exact (k r : ℕ) (U : A → ℕ → Site (k+1) → ℚ)
    (v : A → Fin r → Fin 3 → ℚ) (i : Site k) (j : Site r) (b : Fin 3) :
    blockColumn (k+1) r U v ((i,b),j) () =
      blockColumn k (r+1) (splitBlock k U) (splitTail r v) (i,(j,b)) () := by
  simp only [blockColumn,Fintype.sum_prod_type,splitBlock,tailProduct,shell,splitTail,
    Fin.lastCases_castSucc,Fin.lastCases_last,delta_transform]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hcb
    simp [Ne.symm hcb]
  · simp

-- Reopening a coordinate that was just losslessly closed restores the
-- same block entries on all actually reachable shells. No assumption
-- is made about the unreachable padded table entries.
theorem reopen_after_close (k r : ℕ) (U : A → ℕ → Site (k+1) → ℚ)
    (W : A → ℕ → Site k → ℚ) (v : A → Fin (r+1) → Fin 3 → ℚ)
    (h : CanClose k r U W v) (a : A) (j : Site r) (p : Site (k+1)) :
    openBlock k r W v a (shell r j) p = U a (shell r j) p := by
  rcases p with ⟨i,b⟩
  exact (h a j i b).symm



-- Cut78: closing only needs equality on the actual nonzero passive
-- product support of each factor, not every ambient shell.
def CanCloseOnSupport (k r : ℕ) (U : A → ℕ → Site (k+1) → ℚ)
    (W : A → ℕ → Site k → ℚ) (v : A → Fin (r+1) → Fin 3 → ℚ) : Prop :=
  ∀ a (j : Site r) (i : Site k) (b : Fin 3),
    tailProduct r (fun l => axisTransform (v a l.castSucc)) j ≠ 0 →
    U a (shell r j) (i,b) = openBlock k r W v a (shell r j) (i,b)

theorem close_block_on_support_exact (k r : ℕ) (U : A → ℕ → Site (k+1) → ℚ)
    (W : A → ℕ → Site k → ℚ) (v : A → Fin (r+1) → Fin 3 → ℚ)
    (h : CanCloseOnSupport k r U W v) (i : Site k) (j : Site r) (b : Fin 3) :
    blockColumn (k+1) r U (fun a l => v a l.castSucc) ((i,b),j) () =
      blockColumn k (r+1) W v (i,(j,b)) () := by
  calc
    _ = blockColumn (k+1) r (openBlock k r W v)
        (fun a l => v a l.castSucc) ((i,b),j) () := by
      simp only [blockColumn]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hz : tailProduct r (fun l => axisTransform (v a l.castSucc)) j = 0
      · rw [hz, mul_zero, mul_zero]
      · rw [h a j i b hz]
    _ = _ := open_block_exact k r W v i j b

#print axioms close_block_on_support_exact

end DynamicRechart

#print axioms open_block_exact
#print axioms close_block_exact
#print axioms split_close_exact
#print axioms reopen_after_close

end DASHI.PathCylinderFactorTerminalExact

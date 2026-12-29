import Mathlib

/-! Public weighted binary-branch experiment. This is a finite
probabilistic model, not a quantum circuit simulator or a recovery
algorithm. Its purpose is to instantiate the representation-economy
test with an explicit fine producer and an explicit coarse producer.
Classical weighted automata and parity dynamic programming are prior art. -/
namespace DASHI.ConsumerWeightedBranchCompressionExact

abbrev Branch := Bool × ℕ
abbrev Mass := ℕ × ℕ

def summarize : List Branch → Mass
  | [] => (0,0)
  | (false,w) :: xs => (w+(summarize xs).1,(summarize xs).2)
  | (true,w) :: xs => ((summarize xs).1,w+(summarize xs).2)

def expand (l r : ℕ) : List Branch → List Branch
  | [] => []
  | (b,w) :: xs => (b,w*l) :: (!b,w*r) :: expand l r xs

def update (l r : ℕ) (p : Mass) : Mass :=
  (l*p.1+r*p.2,r*p.1+l*p.2)

theorem step_exact (l r : ℕ) (xs : List Branch) :
    summarize (expand l r xs) = update l r (summarize xs) := by
  induction xs with
  | nil => simp [expand,summarize,update]
  | cons x xs ih =>
    obtain ⟨b,w⟩ := x
    cases b <;> apply Prod.ext <;> simp [expand,summarize,ih,update] <;> ring

def runFine : List Mass → List Branch → List Branch
  | [], xs => xs
  | (l,r) :: steps, xs => runFine steps (expand l r xs)

def runCoarse : List Mass → Mass → Mass
  | [], p => p
  | (l,r) :: steps, p => runCoarse steps (update l r p)

theorem run_exact (steps : List Mass) (xs : List Branch) :
    summarize (runFine steps xs) = runCoarse steps (summarize xs) := by
  induction steps generalizing xs with
  | nil => rfl
  | cons w steps ih =>
    obtain ⟨l,r⟩ := w
    simp only [runFine,runCoarse,ih,step_exact]

theorem length_expand (l r : ℕ) (xs : List Branch) :
    (expand l r xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,w⟩ := x
    simp [expand,ih] <;> omega

theorem length_fine (steps : List Mass) (xs : List Branch) :
    (runFine steps xs).length = xs.length * 2^steps.length := by
  induction steps generalizing xs with
  | nil => simp [runFine]
  | cons w steps ih =>
    obtain ⟨l,r⟩ := w
    simp only [runFine,ih,length_expand,List.length_cons,pow_succ]
    ring

theorem update_total (l r : ℕ) (p : Mass) :
    (update l r p).1+(update l r p).2 = (l+r)*(p.1+p.2) := by
  simp only [update]
  ring

def weightProduct : List Mass → ℕ
  | [] => 1
  | (l,r) :: steps => (l+r)*weightProduct steps

theorem total_run (steps : List Mass) (p : Mass) :
    (runCoarse steps p).1+(runCoarse steps p).2 =
      weightProduct steps*(p.1+p.2) := by
  induction steps generalizing p with
  | nil => simp [runCoarse,weightProduct]
  | cons w steps ih =>
    obtain ⟨l,r⟩ := w
    simp only [runCoarse,ih,update_total,weightProduct]
    ring

-- A parity law is not a history law. A collision can be harmless for
-- this consumer and harmful for a different one.
theorem parity_not_history :
    summarize [(false,1),(true,1)] = summarize [(true,1),(false,1)] ∧
      ([(false,1),(true,1)] : List Branch) ≠ [(true,1),(false,1)] := by
  decide

-- A second negative control: squares alone are NOT sufficient for
-- a later coherent change of basis, even over rational coordinates.
-- The linear map here is an unnormalized sum/difference map.
def squares (a : ℚ × ℚ) : ℚ × ℚ := (a.1^2,a.2^2)
def mix (a : ℚ × ℚ) : ℚ × ℚ := (a.1+a.2,a.1-a.2)

theorem phase_collision :
    squares (1,1) = squares (1,-1) ∧
    squares (mix (1,1)) ≠ squares (mix (1,-1)) := by
  norm_num [squares,mix]

-- The operation ledger is explicit, and deliberately counts only
-- scalar arithmetic occurrences. Bit complexity is not one per cell.
def fineMultiplications : List Mass → ℕ → ℕ
  | [], _ => 0
  | _ :: steps, n => 2*n+fineMultiplications steps (2*n)

def coarseMultiplications (steps : List Mass) : ℕ := 4*steps.length
def coarseAdditions (steps : List Mass) : ℕ := 2*steps.length

theorem fine_multiplications_exact (steps : List Mass) (n : ℕ) :
    fineMultiplications steps n + 2*n = 2*n*2^steps.length := by
  induction steps generalizing n with
  | nil => simp [fineMultiplications]
  | cons w steps ih =>
    simp only [fineMultiplications,List.length_cons,pow_succ]
    calc
      2*n + fineMultiplications steps (2*n) + 2*n =
          fineMultiplications steps (2*n) + 2*(2*n) := by ring
      _ = 2*(2*n)*2^steps.length := ih (2*n)
      _ = 2*n*(2^steps.length*2) := by ring

#print axioms step_exact
#print axioms run_exact
#print axioms length_fine
#print axioms total_run
#print axioms phase_collision
#print axioms fine_multiplications_exact
end DASHI.ConsumerWeightedBranchCompressionExact

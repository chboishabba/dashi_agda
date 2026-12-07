// Johl Brown / DASHI: complex eigenmode receiver generator.
const fs=require('node:fs'),path=require('node:path');
function generate(chart){
 const modes=[1,7,11,13,17,19,23,29],phi=[1,1,0,-1,-1,-1,0,1,1],I=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j))),mm=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,v,k)=>s+v*b[k][j],0))),ok=(x,m)=>{if(!x)throw Error(m)};
 const inverse=M=>{let a=M.map((r,i)=>[...r,...I[i]]);for(let j=0;j<8;j++){let i=a.findIndex((r,i)=>i>=j&&Math.abs(r[j])>1e-10);ok(i>=0,"inverse");[a[i],a[j]]=[a[j],a[i]];let d=a[j][j];a[j]=a[j].map(x=>x/d);for(let i=0;i<8;i++)if(i!==j){let v=a[i][j];a[i]=a[i].map((x,k)=>x-v*a[j][k])}}let m=a.map(r=>r.slice(8).map(Math.round));ok(JSON.stringify(mm(M,m))===JSON.stringify(I)&&JSON.stringify(mm(m,M))===JSON.stringify(I),"exact integral inverse");return m};
 const H=chart.H,Hi=inverse(H),alpha=chart.alpha,mod=x=>(x%30+30)%30;
 const quotient=p=>{let a=p.slice(),q=Array(Math.max(1,a.length-8)).fill(0);while(a.length>8){let k=a.length-1,t=a[k];q[k-8]=t;for(let i=0;i<9;i++)a[k-8+i]-=t*phi[i];a.pop()}ok(a.every(v=>v===0),"nonzero remainder");return q};
 const fmt=p=>p.map((v,i)=>v?`(${v} : ℂ) * z ^ ${i}`:null).filter(Boolean).join(" + ")||"0";
 const rows=I.flatMap((_,i)=>I.map((_,j)=>{let p=Array(88).fill(0);for(const m of modes)for(let k=0;k<8;k++)p[mod(m*k)+mod(m*i)+mod(-m*j)]+=alpha[k];p[0]-=15*H[i][j];return {i,j,q:quotient(p)}}));
 const mat=(name,M)=>`def ${name} (i j : Fin 8) : ℤ := (!![${M.map(r=>r.join(", ")).join("; ")}] : Matrix (Fin 8) (Fin 8) ℤ) i j`;
 const coeff=`![${alpha.join(", ")}]`;
 const lean=`import Mathlib

/-!
Johl Brown / DASHI: exact complex eigenmode receiver for the ORIGINAL
integral cyclic chart. Prior art: Bayer-Fluckiger, Cyclotomic modular
lattices (2000); Elser/Sloane (1987); Thomas Krause, Standing Prime Waves
on Icosian Lattices (preprint, 12 Nov 2026). No novelty claim for the
classical trace realization or the split of primitive modes.
The Bishop-real identification is separate from this classical complex
receiver. Source-written, not Lean-kernel executed.
-/
namespace DASHI.T5E8ComplexEigen
noncomputable section
open scoped BigOperators Matrix
abbrev V := Fin 8 → ℂ

def exponent (m : Fin 8) : ℕ := (![${modes.join(", ")}] : Fin 8 → ℕ) m

${mat("gram",H)}
${mat("gramInv",Hi)}

def weightCoeff (i : Fin 8) : ℤ := (${coeff} : Fin 8 → ℤ) i

def primitivePhase : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 / 30 : ℂ))

theorem primitivePhase_spec : IsPrimitiveRoot primitivePhase 30 := by
  simpa [primitivePhase] using
    Complex.isPrimitiveRoot_exp_of_coprime 1 30 (by norm_num) (by decide)

def phi30 (z : ℂ) : ℂ :=
  z^8 + z^7 - z^5 - z^4 - z^3 + z + 1

theorem phi30_of_primitive {z : ℂ} (h : IsPrimitiveRoot z 30) : phi30 z = 0 := by
  have h30 := h.pow_eq_one
  have h15ne : z^15 ≠ 1 := fun he => (by norm_num : ¬ 30 ∣ 15)
    ((h.pow_eq_one_iff_dvd 15).mp he)
  have h15 : z^15 + 1 = 0 := by
    have hh : (z^15 - 1) * (z^15 + 1) = 0 := by
      linear_combination h30
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr h15ne)
  have h5 : z^5 + 1 ≠ 0 := by
    intro he
    have hz : z^10 = 1 := by linear_combination (z^5 - 1) * he
    exact (by norm_num : ¬ 30 ∣ 10) ((h.pow_eq_one_iff_dvd 10).mp hz)
  have h3 : z^3 + 1 ≠ 0 := by
    intro he
    have hz : z^6 = 1 := by linear_combination (z^3 - 1) * he
    exact (by norm_num : ¬ 30 ∣ 6) ((h.pow_eq_one_iff_dvd 6).mp hz)
  have hh : (z^5 + 1) * (z^3 + 1) * phi30 z = 0 := by
    unfold phi30
    linear_combination (z + 1) * h15
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero h5 h3)

theorem primitivePhase_phi : phi30 primitivePhase = 0 :=
  phi30_of_primitive primitivePhase_spec

-- The exact companion action in the original integral cyclic coordinates.
def step (x : V) : V :=
  ![-x 7, x 0 - x 7, x 1, x 2 + x 7, x 3 + x 7,
    x 4 + x 7, x 5, x 6 - x 7]

def eval (z : ℂ) (x : V) : ℂ :=
  ∑ i : Fin 8, x i * z ^ i.val

theorem eval_step (z : ℂ) (h : phi30 z = 0) (x : V) :
    eval z (step x) = z * eval z x := by
  simp [eval, step, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination -(x 7) * h

def stepN : ℕ → V → V
  | 0, x => x
  | n+1, x => step (stepN n x)

theorem eval_stepN (z : ℂ) (h : phi30 z = 0) (n : ℕ) (x : V) :
    eval z (stepN n x) = z^n * eval z x := by
  induction n with
  | zero => simp [stepN]
  | succ n ih =>
    rw [stepN, eval_step z h, ih, pow_succ]
    ring

def golden (x : V) : V := x + stepN 6 x + stepN 24 x

theorem eval_golden (z : ℂ) (h : phi30 z = 0) (x : V) :
    eval z (golden x) = (1 + z^6 + z^24) * eval z x := by
  unfold golden
  have addEval (u v : V) : eval z (u+v) = eval z u + eval z v := by
    simp [eval, add_mul, Finset.sum_add_distrib]
  rw [addEval, addEval, eval_stepN z h, eval_stepN z h]
  ring

def modePhase (m : Fin 8) : ℂ := primitivePhase ^ exponent m

theorem modePrimitive (m : Fin 8) : IsPrimitiveRoot (modePhase m) 30 := by
  apply (primitivePhase_spec.pow_iff_coprime (by norm_num : 0 < 30) (exponent m)).mpr
  fin_cases m <;> decide

theorem mode_step (m : Fin 8) (x : V) :
    eval (modePhase m) (step x) = modePhase m * eval (modePhase m) x :=
  eval_step _ (phi30_of_primitive (modePrimitive m)) x

-- Exact primitive-mode evaluation and metric moments. Exponents are
-- reduced modulo 30, no numerical Fourier coefficients.
def powerMode (z : ℂ) (m i : Fin 8) : ℂ := z ^ ((exponent m * i.val) % 30)
def inverseMode (z : ℂ) (m i : Fin 8) : ℂ :=
  z ^ ((30 - (exponent m * i.val) % 30) % 30)
def weight (z : ℂ) (m : Fin 8) : ℂ :=
  ∑ k : Fin 8, (weightCoeff k : ℂ) * powerMode z m k

def modeRead (z : ℂ) (x : V) (m : Fin 8) : ℂ :=
  ∑ i : Fin 8, x i * powerMode z m i

theorem power_reduce (z : ℂ) (h : z^30 = 1) (n : ℕ) :
    z^n = z^(n%30) := by
  conv_lhs => rw [← Nat.mod_add_div n 30, pow_add, pow_mul, h, one_pow, mul_one]

theorem modeRead_actual (x : V) (m : Fin 8) :
    modeRead primitivePhase x m = eval (modePhase m) x := by
  unfold modeRead eval modePhase powerMode
  apply Finset.sum_congr rfl
  intro i hi
  rw [← pow_mul]
  exact congrArg (fun w : ℂ => x i * w)
    (power_reduce primitivePhase primitivePhase_spec.pow_eq_one (exponent m * i.val)).symm

def momentEntry (z : ℂ) (i j : Fin 8) : ℂ :=
  ∑ m : Fin 8, weight z m * powerMode z m i * inverseMode z m j

${rows.map(({i,j,q})=>`private theorem moment${i}_${j} (z : ℂ) (h : phi30 z = 0) :
    momentEntry z ${i} ${j} = 15 * (gram ${i} ${j} : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination (${fmt(q)}) * h
`).join("\n")}
theorem momentExact (z : ℂ) (h : phi30 z = 0) (i j : Fin 8) :
    momentEntry z i j = 15 * (gram i j : ℂ) := by
  fin_cases i <;> fin_cases j
  ${rows.map(({i,j})=>`· exact moment${i}_${j} z h`).join("\n  ")}

def moment (z : ℂ) (y : V) (j : Fin 8) : ℂ :=
  (∑ m : Fin 8, weight z m * y m * inverseMode z m j) / 15

theorem moment_read (z : ℂ) (h : phi30 z = 0) (x : V) (j : Fin 8) :
    moment z (modeRead z x) j = ∑ i : Fin 8, x i * (gram i j : ℂ) := by
  unfold moment modeRead
  have hh : (∑ m : Fin 8, weight z m * (∑ i : Fin 8, x i * powerMode z m i) *
      inverseMode z m j) = ∑ i : Fin 8, x i * momentEntry z i j := by
    simp only [momentEntry, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro m hm
    ring
  rw [hh]
  simp_rw [momentExact z h]
  simp [Fin.sum_univ_succ]
  ring

theorem gramInvExact (i j : Fin 8) :
    (∑ k : Fin 8, gram i k * gramInv k j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

def reconstruct (z : ℂ) (y : V) (j : Fin 8) : ℂ :=
  ∑ k : Fin 8, moment z y k * (gramInv k j : ℂ)

theorem reconstruct_read (z : ℂ) (h : phi30 z = 0) (x : V) :
    reconstruct z (modeRead z x) = x := by
  funext j
  unfold reconstruct
  simp_rw [moment_read z h]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have hp (i : Fin 8) : (∑ k : Fin 8, (gram i k : ℂ) * (gramInv k j : ℂ)) =
      if i = j then 1 else 0 := by
    exact_mod_cast gramInvExact i j
  simp_rw [hp]
  simp [mul_ite]

theorem actualComplexModesInjective : Function.Injective (modeRead primitivePhase) := by
  intro x y h
  have hh := congrArg (reconstruct primitivePhase) h
  simpa only [reconstruct_read _ primitivePhase_phi] using hh

end
end DASHI.T5E8ComplexEigen
`;
 return {lean,rows:rows.length,gramInv:Hi};
}
const root=path.join(__dirname,'..'),read=p=>fs.readFileSync(path.join(root,p),'utf8');
const source=read('scripts/generate_t5_e8_coxeter_cyclotomic_chart.cjs');
const chart=new Function(source.slice(source.indexOf('function generate('),source.indexOf("const root=path.join(__dirname,'..')"))+'return generate')()(read('scripts/exceptional_e8_centralizer_transport.py'),read('DASHI/Cognition/Teleodynamics/T5E8DirectionalLatticeExact.agda'),read('DASHI/Cognition/Teleodynamics/T5E8ElserSloaneSourceChartExact.agda'),read('DASHI/Cognition/Teleodynamics/T5E8GoldenQuotientExact.agda'));
const r=generate(chart);
if(process.argv.includes('--check')){if(read('proofs/lean/T5E8ComplexEigen.lean')!==r.lean)throw Error('source drift');console.log(JSON.stringify({rows:r.rows,gramInv:r.gramInv}));}else process.stdout.write(r.lean);

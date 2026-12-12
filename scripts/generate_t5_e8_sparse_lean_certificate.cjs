// Johl Brown / DASHI: generated independent sparse Lean acceptance source.
const fs=require('node:fs'),path=require('node:path');
const {build}=require('./check_t5_antipodal5_e8_chevalley.cjs');
function generate(source,indexedSource,build) {
 const {assert:ok,key,labelIndex,T,N}=build(source);
 const raw=indexedSource.split("rootLabels =")[1].split("basisForward :")[0],tr={zer:0,pos:1,neg:2};
 const roots=[...raw.matchAll(/\(([^()]*∷ᵥ \[\]ᵥ)\)/g)].map(m=>labelIndex.get(key([...m[1].matchAll(/(zer|pos|neg)/g)].map(x=>tr[x[1]]))));
 ok(roots.length===240&&new Set(roots).size===240&&!roots.includes(undefined),"root order");
 const order=[...roots,...Array.from({length:8},(_,i)=>240+i)],back=new Map(order.map((x,i)=>[x,i]));
 const table=order.map(i=>order.map(j=>T[i][j].map(([k,v])=>[back.get(k),v]).sort((a,b)=>a[0]-b[0])));
 let checks=0,active=0;
 const acc=new Int32Array(N);
 for(let i=0;i<N;i++)for(let j=0;j<N;j++)for(let k=0;k<N;k++){
  let touched=[];for(const [x,y,z] of [[i,j,k],[j,k,i],[k,i,j]])for(const [m,c] of table[y][z])for(const [l,d] of table[x][m]){acc[l]+=c*d;touched.push(l)}
  for(const l of touched){ok(acc[l]===0,"ordered Jacobi");acc[l]=0}checks++;if(touched.length)active++;
 }
 const rows=table.map((row,i)=>`def row${i} : Array Sparse := #[\n  `+row.map(ts=>"["+ts.map(([k,v])=>`(${k}, ${v})`).join(", ")+"]").join(",\n  ")+"\n]\n").join("\n");
 const lean=`import Mathlib

/- Johl Brown / DASHI: sparse proof receiver for the actual indexed
   243+5 chart. Classical E8/tetracode/cocycle: Conway--Sloane,
   Frenkel--Kac; graded E8: Laurent Manivel. Griess's M81 law is separate.
   This source is generated from the existing chart, not an independent
   claim of classical authorship. Fin248 indices 0..239 address the
   original Agda combinedIndexedRoots order; 240..247 the selected A2
   Cartan directions. Cross-kernel equivalence is NOT assumed.
   Source-written, not yet Lean-executed. No sorry or custom axiom.
   native_decide below uses Lean's compiled decision procedure. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace DASHI.T5E8SparseCertificate

abbrev I := Fin 248
abbrev Sparse := List (I × ℤ)

${rows}
def table : Array (Array Sparse) := #[${table.map((_,i)=>"row"+i).join(", ")}]

def basis (i j : I) : Sparse := table[i.val]![j.val]!

def coeff : Sparse → I → ℤ
  | [], _ => 0
  | p :: ps, k => (if p.1 = k then p.2 else 0) + coeff ps k

def C (i j k : I) : ℤ := coeff (basis i j) k

def scaleSparse (s : ℤ) : Sparse → Sparse
  | [] => []
  | p :: ps => (p.1, s * p.2) :: scaleSparse s ps

def nestedWith (i : I) : Sparse → Sparse
  | [] => []
  | p :: ps => scaleSparse p.2 (basis i p.1) ++ nestedWith i ps

def jacobiSparse (i j k : I) : Sparse :=
  nestedWith i (basis j k) ++
    (nestedWith j (basis k i) ++ nestedWith k (basis i j))

def skewSparse (i j : I) : Sparse := basis i j ++ basis j i

-- Only touched output indices are checked. No 248^4 dense tensor.
def checkSupport (original : Sparse) : Sparse → Bool
  | [] => true
  | p :: ps => decide (coeff original p.1 = 0) && checkSupport original ps

def checkZero (xs : Sparse) : Bool := checkSupport xs xs

theorem checkSupport_sound (original xs : Sparse)
    (h : checkSupport original xs = true) :
    ∀ p ∈ xs, coeff original p.1 = 0 := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simp [checkSupport] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact ih h.2 q hq

theorem coeff_absent (xs : Sparse) (k : I)
    (h : ∀ p ∈ xs, p.1 ≠ k) : coeff xs k = 0 := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have hp : p.1 ≠ k := h p (by simp)
    have ht : ∀ q ∈ ps, q.1 ≠ k := fun q hq => h q (List.mem_cons_of_mem p hq)
    simp [coeff, hp, ih ht]

theorem checkZero_sound (xs : Sparse) (h : checkZero xs = true) (k : I) :
    coeff xs k = 0 := by
  by_cases hk : ∃ p ∈ xs, p.1 = k
  · obtain ⟨p, hp, he⟩ := hk
    exact he ▸ checkSupport_sound xs xs h p hp
  · exact coeff_absent xs k (fun p hp he => hk ⟨p, hp, he⟩)

theorem coeff_append (xs ys : Sparse) (k : I) :
    coeff (xs ++ ys) k = coeff xs k + coeff ys k := by
  induction xs with
  | nil => simp [coeff]
  | cons p ps ih => simp [coeff, ih, add_assoc]

theorem coeff_scale (s : ℤ) (xs : Sparse) (k : I) :
    coeff (scaleSparse s xs) k = s * coeff xs k := by
  induction xs with
  | nil => simp [scaleSparse, coeff]
  | cons p ps ih =>
    simp only [scaleSparse, coeff, ih, mul_add]
    by_cases hp : p.1 = k <;> simp [hp]

def weighted : Sparse → (I → ℤ) → ℤ
  | [], _ => 0
  | p :: ps, f => p.2 * f p.1 + weighted ps f

theorem weighted_sum (xs : Sparse) (f : I → ℤ) :
    weighted xs f = ∑ m, coeff xs m * f m := by
  induction xs with
  | nil => simp [weighted, coeff]
  | cons p ps ih =>
    simp only [weighted, coeff, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    simp [ite_mul, eq_comm]

theorem coeff_nested (i : I) (xs : Sparse) (l : I) :
    coeff (nestedWith i xs) l = weighted xs (fun m => C i m l) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp [nestedWith, coeff_append, coeff_scale, ih, weighted, C]

-- Compiled finite decision, explicit evidence boundary.
-- All ordered triples, including repeated basis labels.
theorem finiteJacobi : ∀ i j k : I, checkZero (jacobiSparse i j k) = true := by
  native_decide

theorem finiteSkew : ∀ i j : I, checkZero (skewSparse i j) = true := by
  native_decide

theorem tensorJacobi (i j k l : I) :
    (∑ m, C j k m * C i m l) +
    ((∑ m, C k i m * C j m l) + (∑ m, C i j m * C k m l)) = 0 := by
  have h := checkZero_sound (jacobiSparse i j k) (finiteJacobi i j k) l
  simpa [jacobiSparse, coeff_append, coeff_nested, weighted_sum] using h

theorem tensorSkew (i j l : I) : C i j l + C j i l = 0 := by
  have h := checkZero_sound (skewSparse i j) (finiteSkew i j) l
  simpa [skewSparse, coeff_append, C] using h

-- Actual free rational coefficient module. The bracket is scaled by 3
-- relative to the standard Chevalley bracket in the chosen Cartan basis.
abbrev V := I → ℚ

def bracket (x y : V) (l : I) : ℚ :=
  ∑ i, ∑ j, x i * y j * (C i j l : ℚ)

theorem add_left (x y z : V) (l : I) :
    bracket (x + y) z l = bracket x z l + bracket y z l := by
  simp [bracket, add_mul, Finset.sum_add_distrib]

theorem add_right (x y z : V) (l : I) :
    bracket x (y + z) l = bracket x y l + bracket x z l := by
  simp [bracket, mul_add, add_mul, Finset.sum_add_distrib]

theorem scale_left (s : ℚ) (x y : V) (l : I) :
    bracket (s • x) y l = s * bracket x y l := by
  simp [bracket, Finset.mul_sum, mul_assoc]

theorem scale_right (s : ℚ) (x y : V) (l : I) :
    bracket x (s • y) l = s * bracket x y l := by
  simp [bracket, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

def N (i j k l : I) : ℚ :=
  ∑ m, (C j k m : ℚ) * (C i m l : ℚ)

def evalT (x y z : V) (K : I → I → I → ℚ) : ℚ :=
  ∑ i, ∑ j, ∑ k, x i * y j * z k * K i j k

theorem nested_expand (x y z : V) (l : I) :
    bracket x (bracket y z) l = evalT x y z (fun i j k => N i j k l) := by
  unfold bracket evalT N
  calc
    (∑ i, ∑ m, x i * (∑ j, ∑ k, y j * z k * (C j k m : ℚ)) * (C i m l : ℚ)) =
      ∑ i, ∑ m, ∑ j, ∑ k, x i * (y j * z k * (C j k m : ℚ)) * (C i m l : ℚ) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i, ∑ j, ∑ k, ∑ m, x i * (y j * z k * (C j k m : ℚ)) * (C i m l : ℚ) := by
        apply Finset.sum_congr rfl
        intro i hi
        calc
          (∑ m, ∑ j, ∑ k, x i * (y j * z k * (C j k m : ℚ)) * (C i m l : ℚ)) =
            ∑ j, ∑ m, ∑ k, x i * (y j * z k * (C j k m : ℚ)) * (C i m l : ℚ) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
    _ = _ := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro m hm
        ring

theorem eval_rotate (x y z : V) (K : I → I → I → ℚ) :
    evalT y z x (fun j k i => K i j k) = evalT x y z K := by
  unfold evalT
  calc
    (∑ j, ∑ k, ∑ i, y j * z k * x i * K i j k) =
      ∑ j, ∑ i, ∑ k, y j * z k * x i * K i j k :=
        Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
    _ = ∑ i, ∑ j, ∑ k, y j * z k * x i * K i j k := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      ring

theorem eval_add (x y z : V) (K L : I → I → I → ℚ) :
    evalT x y z (fun i j k => K i j k + L i j k) =
      evalT x y z K + evalT x y z L := by
  simp [evalT, mul_add, Finset.sum_add_distrib]

theorem tensorQ (i j k l : I) :
    N i j k l + (N j k i l + N k i j l) = 0 := by
  have h := congrArg (fun a : ℤ => (a : ℚ)) (tensorJacobi i j k l)
  simpa [N] using h

theorem jacobi (x y z : V) (l : I) :
    bracket x (bracket y z) l +
      (bracket y (bracket z x) l + bracket z (bracket x y) l) = 0 := by
  rw [nested_expand x y z l, nested_expand y z x l, nested_expand z x y l]
  rw [eval_rotate x y z (fun i j k => N j k i l)]
  rw [eval_rotate y z x (fun j k i => N k i j l)]
  rw [eval_rotate x y z (fun i j k => N k i j l)]
  rw [← eval_add x y z (fun i j k => N j k i l) (fun i j k => N k i j l)]
  rw [← eval_add x y z (fun i j k => N i j k l)
      (fun i j k => N j k i l + N k i j l)]
  simp [evalT, tensorQ]

theorem skew (x y : V) (l : I) :
    bracket x y l + bracket y x l = 0 := by
  unfold bracket
  rw [Finset.sum_comm (f := fun i j : I => y i * x j * (C i j l : ℚ))]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  have h : (C i j l : ℚ) + (C j i l : ℚ) = 0 := by
    exact_mod_cast tensorSkew i j l
  calc
    x i * y j * (C i j l : ℚ) + y j * x i * (C j i l : ℚ) =
      x i * y j * ((C i j l : ℚ) + (C j i l : ℚ)) := by ring
    _ = 0 := by rw [h, mul_zero]

theorem alternating (x : V) (l : I) : bracket x x l = 0 := by
  linarith [skew x x l]

end DASHI.T5E8SparseCertificate
`;
 return {lean,checks,active};
}
const root=path.join(__dirname,'..');
const r=generate(fs.readFileSync(path.join(__dirname,'check_tetracode_e8_explicit_map.py'),'utf8'),fs.readFileSync(path.join(root,'DASHI/Cognition/Teleodynamics/T5Antipodal5E8IndexedBasisExact.agda'),'utf8'),build);
if(process.argv.includes('--check')){if(fs.readFileSync(path.join(root,'proofs/lean/T5E8SparseCertificate.lean'),'utf8')!==r.lean)throw Error('generated certificate drift');console.log(JSON.stringify({checks:r.checks,active:r.active}));}else process.stdout.write(r.lean);

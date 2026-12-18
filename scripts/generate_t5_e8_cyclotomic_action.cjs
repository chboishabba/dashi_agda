// Johl Brown / DASHI: native-index scalar-extension receiver generator.
const fs=require('node:fs'),path=require('node:path');
function generate(producer,tSource,indexed,actionData,leanSource){
 const build=new Function(producer.slice(producer.indexOf("function build("),producer.indexOf("module.exports="))+"return build")(),t=build(tSource),tr={zer:0,pos:1,neg:2},ok=t.assert;
 const order=[...indexed.split("rootLabels =")[1].split("basisForward :")[0].matchAll(/\(([^()]*∷ᵥ \[\]ᵥ)\)/g)].map(m=>t.labelIndex.get(t.key([...m[1].matchAll(/(zer|pos|neg)/g)].map(x=>tr[x[1]]))));
 ok(order.length===240&&new Set(order).size===240,"native indexed order");order.push(...Array.from({length:8},(_,i)=>240+i));const rev=new Map(order.map((v,i)=>[v,i]));
 const T=order.map(i=>order.map(j=>t.T[i][j].map(([k,v])=>[rev.get(k),v]))),grade=Array.from({length:8},(_,a)=>order.map(i=>i<240?t.mod(t.sc[i][a]):0));
 let gradeChecks=0;for(let a=0;a<8;a++)for(let i=0;i<248;i++)for(let j=0;j<248;j++)for(const [l] of T[i][j]){ok(grade[a][l]===t.mod(grade[a][i]+grade[a][j]),"root grade conservation");gradeChecks++}
 // Parse actual native balanced action table. Every node value is a sparse
 // column; retain exactly the original integer coefficients and index order.
 const rows=[];
 for(let a=0;a<8;a++){
 const s=actionData.slice(actionData.indexOf(`reflection${a} = `)).split("\n")[0];let cols=Array(248);
 for(const m of s.matchAll(/D\.node (\d+) \(((?:\(\d+ , (?:\(\+ \d+\)|\(- \(\+ \d+\)\))\) ∷ )*)\[\]\)/g)){
  const k=+m[1];ok(cols[k]===undefined,"duplicate action column");
  cols[k]=[...m[2].matchAll(/\((\d+) , (\(\+ (\d+)\)|\(- \(\+ (\d+)\)\))\)/g)].map(x=>[+x[1],x[3]!==undefined?+x[3]:-Number(x[4])]);
 }
 ok(cols.filter(Boolean).length===248,"actual action rows");rows.push(cols);
 }
 const norm=xs=>{let m=new Map();for(const [i,c] of xs)m.set(i,(m.get(i)||0)+c);return [...m].filter(([,c])=>c).sort((a,b)=>a[0]-b[0])},scale=(xs,s)=>xs.map(([i,c])=>[i,c*s]),act=(a,xs)=>norm(xs.flatMap(([i,c])=>scale(rows[a][i],c))),br=(x,y)=>norm(x.flatMap(([i,c])=>y.flatMap(([j,d])=>scale(T[i][j],c*d))));
 let pairChecks=0,fourthChecks=0;for(let a=0;a<8;a++)for(let i=0;i<248;i++){
  let v=[[i,1]];for(let k=0;k<4;k++)v=act(a,v);ok(JSON.stringify(v)===JSON.stringify([[i,81]]),"fourth power");fourthChecks++;
  for(let j=0;j<248;j++){ok(JSON.stringify(scale(act(a,T[i][j]),3))===JSON.stringify(br(rows[a][i],rows[a][j])),"actual scaled action pair");pairChecks++}}
 const rowCode=rows.map((r,a)=>`def action${a} : Array Sparse := #[\n  ${r.map(ts=>"["+ts.map(([i,v])=>`(${i}, ${v})`).join(", ")+"]").join(",\n  ")}\n]\n`).join("\n");
 const gCode=grade.map((r,a)=>`def grade${a} : Array (Fin 3) := #[${r.join(", ")}]`).join("\n");
 // Existing arbitrary rational proof body is generalized to a characteristic
 // zero field verbatim in structure; no second integer tensor data owner.
 const start=leanSource.indexOf("abbrev V := I → ℚ"),end=leanSource.indexOf("end DASHI.T5E8SparseCertificate",start);ok(start>=0&&end>start,"existing Lean field proof donor");
 let generic=leanSource.slice(start,end).replace(/\bK\b/g,"T₁").replace(/\bL\b/g,"T₂").replaceAll("ℚ","K").replace("abbrev V := I → K","variable {K : Type*} [Field K] [CharZero K]\n\nabbrev V (K : Type*) := I → K").replace(/\bV\b(?!\s*\(K : Type\*\))/g,"V K");
 // Rename tensorQ to avoid implying restriction to Q. Use exact cast of
 // the prior integer identity, not a finite decision over a field.
 generic=generic.replaceAll("tensorQ","tensorField").replace("linarith [skew x x l]","have h := skew x x l\n  linear_combination h / 2");
 const lean=`import Mathlib
import T5E8SparseCertificate

/- Johl Brown / DASHI: scalar extension of the ORIGINAL indexed 243+5
   Chevalley and Tits tables. Existing integer certificate is the sole
   structure-tensor owner. Classical Chevalley/Tits and cyclotomic theory
   retain their credit; Washington DOI 10.1007/978-1-4612-1934-7.
   Primitive root API reused from Synthesis.Monster3BPhi3PowerBasis
   (dashi_lean4 c8ad5e4c, PR #3), not a claim of cross-kernel acceptance.
   Source-written, unexecuted in Lean. -/

namespace DASHI.T5E8CyclotomicAction
open DASHI.T5E8SparseCertificate
open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 0

section FieldLaws
${generic}
end FieldLaws

${rowCode}
def columns : Array (Array Sparse) := #[${rows.map((_,i)=>"action"+i).join(", ")}]
def column (a : Fin 8) (i : I) : Sparse := columns[a.val]![i.val]!
def A (a : Fin 8) (i l : I) : ℤ := coeff (column a i) l

def actSparse (a : Fin 8) : Sparse → Sparse
  | [] => []
  | p :: ps => scaleSparse p.2 (column a p.1) ++ actSparse a ps

def brSparse : Sparse → Sparse → Sparse
  | [], _ => []
  | p :: ps, ys => scaleSparse p.2 (nestedWith p.1 ys) ++ brSparse ps ys

def difference (x y : Sparse) : Sparse := x ++ scaleSparse (-1) y

theorem difference_sound (x y : Sparse) (h : checkZero (difference x y) = true) (l : I) :
    coeff x l = coeff y l := by
  have h' := checkZero_sound (difference x y) h l
  simp only [difference, coeff_append, coeff_scale] at h'
  omega

theorem coeff_act (a : Fin 8) (xs : Sparse) (l : I) :
    coeff (actSparse a xs) l = ∑ m, coeff xs m * A a m l := by
  rw [← weighted_sum]
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [actSparse, coeff_append, coeff_scale, weighted, A, ih]

theorem coeff_br (xs ys : Sparse) (l : I) :
    coeff (brSparse xs ys) l = ∑ m, coeff xs m * ∑ n, coeff ys n * C m n l := by
  rw [← weighted_sum]
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp [brSparse, coeff_append, coeff_scale, coeff_nested, weighted_sum, weighted, ih]

def pairCheck (a : Fin 8) (i j : I) : Bool :=
  checkZero (difference (scaleSparse 3 (actSparse a (basis i j))) (brSparse (column a i) (column a j)))

theorem finiteAction : ∀ (a : Fin 8) (i j : I), pairCheck a i j = true := by
  native_decide

theorem actionTensor (a : Fin 8) (i j l : I) :
    3 * (∑ m, C i j m * A a m l) =
    ∑ m, A a i m * ∑ n, A a j n * C m n l := by
  have h := difference_sound _ _ (finiteAction a i j) l
  simpa [pairCheck, coeff_scale, coeff_act, coeff_br, A, C] using h

section LinearAction
variable {K : Type*} [Field K] [CharZero K]
abbrev Mat (K : Type*) := I → I → K
def linear (M : Mat K) (x : V K) (l : I) : K := ∑ i, x i * M i l

theorem contract (M : Mat K) (x v : V K) :
    (∑ m, linear M x m * v m) = ∑ i, x i * ∑ m, M i m * v m := by
  calc
    _ = ∑ m, ∑ i, x i * M i m * v m := by simp [linear, Finset.sum_mul]
    _ = ∑ i, ∑ m, x i * M i m * v m := Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro m hm
      ring

def scaledMatrix (a : Fin 8) : Mat K := fun i l => (A a i l : K)
def scaled (a : Fin 8) (x : V K) : V K := linear (scaledMatrix a) x

theorem scaled_post (a : Fin 8) (x y : V K) (l : I) :
    scaled a (bracket x y) l =
      ∑ i, x i * ∑ j, y j * ∑ m, (C i j m : K) * (A a m l : K) := by
  unfold scaled
  change (∑ m, linear (fun i m => ∑ j, y j * (C i j m : K)) x m * (A a m l : K)) = _
  rw [contract]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact contract (fun j m => (C i j m : K)) y (fun m => (A a m l : K))

def bilinear (x y : V K) (M : Mat K) : K := ∑ i, x i * ∑ j, y j * M i j

theorem right_contract (M N : Mat K) (x y : V K) :
    bilinear x (linear M y) N =
      bilinear x y (fun i j => ∑ n, M j n * N i n) := by
  unfold bilinear
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact contract M y (N i)

theorem left_contract (M N : Mat K) (x y : V K) :
    bilinear (linear M x) y N =
      bilinear x y (fun i j => ∑ m, M i m * N m j) := by
  unfold bilinear
  rw [contract]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  calc
    _ = ∑ m, ∑ j, M i m * (y j * N m j) := by simp only [Finset.mul_sum]
    _ = ∑ j, ∑ m, M i m * (y j * N m j) := Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro m hm
      ring

theorem scaled_pre (a : Fin 8) (x y : V K) (l : I) :
    bracket (scaled a x) (scaled a y) l =
      ∑ i, x i * ∑ j, y j * ∑ m, (A a i m : K) * ∑ n, (A a j n : K) * (C m n l : K) := by
  calc
    _ = bilinear (scaled a x) (linear (scaledMatrix a) y) (fun i j => (C i j l : K)) := by
      unfold bracket bilinear; simp only [Finset.mul_sum]; congr 1 <;> ext <;> ring
    _ = bilinear (linear (scaledMatrix a) x) y
        (fun m j => ∑ n, (A a j n : K) * (C m n l : K)) :=
      right_contract (scaledMatrix a) _ _ _
    _ = _ := left_contract (scaledMatrix a) _ _ _

theorem scaled_intertwines (a : Fin 8) (x y : V K) (l : I) :
    (3 : K) * scaled a (bracket x y) l = bracket (scaled a x) (scaled a y) l := by
  rw [scaled_post, scaled_pre]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have h := congrArg (fun v : ℤ => (v : K)) (actionTensor a i j l)
  push_cast at h
  calc
    _ = x i * y j * (3 * ∑ m, (C i j m : K) * (A a m l : K)) := by ring
    _ = _ := by rw [h]; ring

-- Actual rationally normalized Tits action, not an integral automorphism.
def tits (a : Fin 8) (x : V K) : V K := fun l => (3 : K)⁻¹ * scaled a x l

theorem tits_intertwines (a : Fin 8) (x y : V K) (l : I) :
    tits a (bracket x y) l = bracket (tits a x) (tits a y) l := by
  change (3 : K)⁻¹ * scaled a (bracket x y) l =
    bracket ((3 : K)⁻¹ • scaled a x) ((3 : K)⁻¹ • scaled a y) l
  rw [scale_left, scale_right, ← scaled_intertwines]
  have h : (3 : K) ≠ 0 := by norm_num
  field_simp
  <;> ring

end LinearAction

-- Independent finite fourth-power receiver. It reuses the same sparse
-- columns and coefficient soundness, so the rational normalization is
-- invertible on all vectors, not merely on individual root labels.
def iterSparse (a : Fin 8) : Nat → Sparse → Sparse
  | 0, xs => xs
  | n+1, xs => actSparse a (iterSparse a n xs)

def fourthCheck (a : Fin 8) (i : I) : Bool :=
  checkZero (difference (iterSparse a 4 [(i, 1)]) [(i, 81)])

theorem finiteFourth : ∀ (a : Fin 8) (i : I), fourthCheck a i = true := by
  native_decide

theorem fourthColumn (a : Fin 8) (i l : I) :
    coeff (iterSparse a 4 [(i, 1)]) l = if i = l then 81 else 0 := by
  have h := difference_sound _ _ (finiteFourth a i) l
  simpa [coeff] using h

section FourthAction
variable {K : Type*} [Field K] [CharZero K]

def iterScaled (a : Fin 8) : Nat → V K → V K
  | 0, x => x
  | n+1, x => scaled a (iterScaled a n x)

theorem iterExpand (a : Fin 8) (n : Nat) (x : V K) (l : I) :
    iterScaled a n x l = ∑ i, x i * (coeff (iterSparse a n [(i, 1)]) l : K) := by
  induction n generalizing l with
  | zero => simp [iterScaled, iterSparse, coeff, mul_ite, eq_comm]
  | succ n ih =>
    change (∑ m, iterScaled a n x m * (A a m l : K)) = _
    simp_rw [ih]
    rw [contract (fun i m => (coeff (iterSparse a n [(i, 1)]) m : K)) x
      (fun m => (A a m l : K))]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    have h := congrArg (fun z : ℤ => (z : K)) (coeff_act a (iterSparse a n [(i, 1)]) l)
    simpa [iterSparse] using h.symm

theorem fourthScaled (a : Fin 8) (x : V K) (l : I) :
    iterScaled a 4 x l = 81 * x l := by
  rw [iterExpand]
  simp_rw [fourthColumn]
  simp [mul_ite, eq_comm, mul_comm]

theorem scaledLinear (a : Fin 8) (s : K) (x : V K) :
    scaled a (s • x) = s • scaled a x := by
  funext l
  simp [scaled, linear, Finset.mul_sum, mul_assoc]

def iterTits (a : Fin 8) : Nat → V K → V K
  | 0, x => x
  | n+1, x => tits a (iterTits a n x)

theorem iterNormalize (a : Fin 8) (n : Nat) (x : V K) :
    iterTits a n x = ((3 : K)⁻¹ ^ n) • iterScaled a n x := by
  induction n with
  | zero => simp [iterTits, iterScaled]
  | succ n ih =>
    change (3 : K)⁻¹ • scaled a (iterTits a n x) = _
    rw [ih, scaledLinear, smul_smul]
    simp [iterScaled, pow_succ, mul_comm]

theorem titsFourth (a : Fin 8) (x : V K) : iterTits a 4 x = x := by
  rw [iterNormalize]
  funext l
  change ((3 : K)⁻¹ ^ 4) * iterScaled a 4 x l = x l
  rw [fourthScaled]
  norm_num

end FourthAction


${gCode}
def grades : Array (Array (Fin 3)) := #[${grade.map((_,a)=>"grade"+a).join(", ")}]
def grade (a : Fin 8) (i : I) : Fin 3 := grades[a.val]![i.val]!
def gradeCheck (a : Fin 8) (i j : I) : Bool :=
  (basis i j).all (fun p => decide (grade a p.1 = grade a i + grade a j))

theorem finiteGrade : ∀ (a : Fin 8) (i j : I), gradeCheck a i j = true := by
  native_decide

theorem gradeSupport (a : Fin 8) (i j l : I) (h : C i j l ≠ 0) :
    grade a l = grade a i + grade a j := by
  by_contra bad
  apply h
  apply coeff_absent
  intro p hp eq
  have hAll : (basis i j).all (fun p => decide (grade a p.1 = grade a i + grade a j)) = true :=
    finiteGrade a i j
  have he := List.all_eq_true.mp hAll p hp
  exact bad (by simpa [eq] using of_decide_eq_true he)

-- Existing mathlib field construction and primitive root API, from PR #3.
abbrev Cyclo := CyclotomicField 3 ℚ
noncomputable def zeta : Cyclo := IsCyclotomicExtension.zeta 3 ℚ Cyclo
theorem zetaPrimitive : IsPrimitiveRoot zeta 3 := by
  simpa [zeta] using IsCyclotomicExtension.zeta_spec 3 ℚ Cyclo
theorem zetaCube : zeta ^ 3 = 1 := zetaPrimitive.pow_eq_one

noncomputable def phase (a : Fin 3) : Cyclo := zeta ^ a.val

theorem phase_add (a b : Fin 3) : phase (a + b) = phase a * phase b := by
  fin_cases a <;> fin_cases b <;> simp [phase] <;>
    first | rfl | ring | linear_combination zetaCube | linear_combination zeta * zetaCube

noncomputable def character (a : Fin 8) (x : V Cyclo) : V Cyclo :=
  fun l => phase (grade a l) * x l

theorem character_intertwines (a : Fin 8) (x y : V Cyclo) (l : I) :
    character a (bracket x y) l = bracket (character a x) (character a y) l := by
  unfold character bracket
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : C i j l = 0
  · simp [h]
  · rw [gradeSupport a i j l h, phase_add]
    ring

theorem phase_cube (a : Fin 3) : phase a ^ 3 = 1 := by
  fin_cases a <;> simp [phase, pow_mul, zetaCube] <;>
    first | rfl | rw [← pow_mul]; norm_num [zetaCube] | ring

theorem character_order_three (a : Fin 8) (x : V Cyclo) (l : I) :
    character a (character a (character a x)) l = x l := by
  unfold character
  calc
    _ = phase (grade a l) ^ 3 * x l := by ring
    _ = _ := by rw [phase_cube, one_mul]

end DASHI.T5E8CyclotomicAction
`;
 return {lean,pairChecks,fourthChecks,gradeChecks};
}
const root=path.join(__dirname,'..'),read=p=>fs.readFileSync(path.join(root,p),'utf8');
const r=generate(read('scripts/check_t5_antipodal5_e8_chevalley.cjs'),read('scripts/check_tetracode_e8_explicit_map.py'),read('DASHI/Cognition/Teleodynamics/T5Antipodal5E8IndexedBasisExact.agda'),read('DASHI/Cognition/Teleodynamics/T5E8OriginalWeylActionDataExact.agda'),read('proofs/lean/T5E8SparseCertificate.lean'));
if(process.argv.includes('--check')){if(read('proofs/lean/T5E8CyclotomicAction.lean')!==r.lean)throw Error('source drift');console.log(JSON.stringify({pairChecks:r.pairChecks,fourthChecks:r.fourthChecks,gradeChecks:r.gradeChecks}));}else process.stdout.write(r.lean);

/-!
Full-lattice weld of DASHI's existing tetracode/Eisenstein E8 map.
Source: scripts/check_tetracode_e8_explicit_map.py, including direct chart.
Classical tetracode Construction A, E8 coset description, and elementary
integer basis transport are prior mathematics. This is an explicit weld
on the existing known-source map, not a Gram-only isometry finder.
Source-written; Lean kernel acceptance remains separate.
-/
import Mathlib

namespace DASHI.TetracodeE8FullLattice

abbrev Z8 := Fin 8 → ℤ

-- The original tetracode has r2=r0+r1 and r3=2r0+r1 in F3.
-- Source coordinates are four pairs of Eisenstein coefficients.
def sourceMember (x : Z8) : Prop :=
  (x 4 + x 5 - x 0 - x 1 - x 2 - x 3) % 3 = 0 ∧
  (x 6 + x 7 - 2*(x 0+x 1) - x 2 - x 3) % 3 = 0

def sourceChart (c : Z8) : Z8 :=
  ![c 0,c 1,c 2,c 3,c 0+c 1+c 2+c 3-c 4+3*c 6,c 4,
    2*(c 0+c 1)+c 2+c 3-c 5+3*c 7,c 5]

def sourceRead (x : Z8) : Z8 :=
  ![x 0,x 1,x 2,x 3,x 5,x 7,
    (x 4+x 5-x 0-x 1-x 2-x 3)/3,
    (x 6+x 7-2*(x 0+x 1)-x 2-x 3)/3]

theorem source_chart_member (c : Z8) : sourceMember (sourceChart c) := by
  simp [sourceMember, sourceChart]
  <;> omega

theorem source_read_chart (c : Z8) : sourceRead (sourceChart c) = c := by
  funext i
  fin_cases i <;> simp [sourceRead, sourceChart] <;> omega

theorem source_chart_read (x : Z8) (hx : sourceMember x) :
    sourceChart (sourceRead x) = x := by
  rcases hx with ⟨h₁,h₂⟩
  funext i
  fin_cases i <;> simp [sourceRead, sourceChart] <;> omega

-- Doubled E8 coordinates: common parity, coordinate sum divisible by 4.
-- For even coordinates this is 2D8; odd coordinates are its all-ones coset.
def total (y : Z8) : ℤ :=
  y 0+y 1+y 2+y 3+y 4+y 5+y 6+y 7

def targetMember (y : Z8) : Prop :=
  (y 0-y 7)%2=0 ∧ (y 1-y 7)%2=0 ∧ (y 2-y 7)%2=0 ∧
  (y 3-y 7)%2=0 ∧ (y 4-y 7)%2=0 ∧ (y 5-y 7)%2=0 ∧
  (y 6-y 7)%2=0 ∧ total y%4=0

def targetChart (z : Z8) : Z8 :=
  ![4*z 0+2*(z 1+z 2+z 3+z 4+z 5+z 6)+z 7,
    2*z 1+z 7,2*z 2+z 7,2*z 3+z 7,2*z 4+z 7,2*z 5+z 7,
    2*z 6+z 7,z 7]

def targetRead (y : Z8) : Z8 :=
  ![(y 0-y 1-y 2-y 3-y 4-y 5-y 6+5*y 7)/4,
    (y 1-y 7)/2,(y 2-y 7)/2,(y 3-y 7)/2,(y 4-y 7)/2,
    (y 5-y 7)/2,(y 6-y 7)/2,y 7]

theorem target_chart_member (z : Z8) : targetMember (targetChart z) := by
  simp [targetMember, targetChart, total]
  <;> omega

theorem target_read_chart (z : Z8) : targetRead (targetChart z) = z := by
  funext i
  fin_cases i <;> simp [targetRead,targetChart] <;> omega

theorem target_chart_read (y : Z8) (hy : targetMember y) :
    targetChart (targetRead y) = y := by
  rcases hy with ⟨h0,h1,h2,h3,h4,h5,h6,hs⟩
  unfold total at hs
  funext i
  fin_cases i <;> simp [targetChart,targetRead] <;> omega

-- Integral coefficient changes U and V, obtained from the original
-- explicit M/6 and the source/target systematic bases.
def forward (c : Z8) : Z8 :=
  ![2*c 0-c 1+c 5,c 1-c 5+c 7,c 1+c 3-c 5+c 7,
    c 1+c 2-c 5+c 7,-c 0+c 6-c 7,-c 0,-c 0+c 1,
    c 0-c 1-c 4+c 5+c 6-c 7]

def backward (z : Z8) : Z8 :=
  ![-z 5,-z 5+z 6,-z 1+z 3,-z 1+z 2,z 0+z 4-z 7,
    z 0+z 5+z 6,z 0+z 1+z 4+z 5,z 0+z 1+2*z 5]

theorem backward_forward (c : Z8) : backward (forward c) = c := by
  funext i
  fin_cases i <;> simp [backward,forward] <;> ring

theorem forward_backward (z : Z8) : forward (backward z) = z := by
  funext i
  fin_cases i <;> simp [backward,forward] <;> ring

-- Literal integer numerator of the original M/6 map (doubled output M/3).
def originalM (x : Z8) : Z8 :=
  ![3*x 4+3*x 6,
    -2*x 2-2*x 3+x 4-2*x 5+x 6-2*x 7,
    -2*x 2+4*x 3+x 4-2*x 5+x 6-2*x 7,
    4*x 2-2*x 3+x 4-2*x 5+x 6-2*x 7,
    3*x 4-3*x 6,
    -2*x 0-2*x 1+x 4-2*x 5-x 6+2*x 7,
    -2*x 0+4*x 1+x 4-2*x 5-x 6+2*x 7,
    4*x 0-2*x 1+x 4-2*x 5-x 6+2*x 7]

theorem original_map (c : Z8) (i : Fin 8) :
    originalM (sourceChart c) i = 3 * targetChart (forward c) i := by
  fin_cases i <;> simp [originalM,sourceChart,targetChart,forward] <;> ring

def eisenstein (a b : ℤ) : ℤ := a*a-a*b+b*b

def sourceNorm (x : Z8) : ℤ :=
  eisenstein (x 0) (x 1)+eisenstein (x 2) (x 3)+
  eisenstein (x 4) (x 5)+eisenstein (x 6) (x 7)

def targetNorm4 (y : Z8) : ℤ :=
  y 0*y 0+y 1*y 1+y 2*y 2+y 3*y 3+
  y 4*y 4+y 5*y 5+y 6*y 6+y 7*y 7

-- Real norm squared is targetNorm4 / 4 = 2 * sourceNorm / 3.
theorem norm_identity (c : Z8) :
    3 * targetNorm4 (targetChart (forward c)) =
      8 * sourceNorm (sourceChart c) := by
  simp [targetNorm4,sourceNorm,eisenstein,targetChart,forward,sourceChart]
  <;> ring

def toTarget (x : Z8) : Z8 := targetChart (forward (sourceRead x))
def toSource (y : Z8) : Z8 := sourceChart (backward (targetRead y))

theorem target_admitted (x : Z8) : targetMember (toTarget x) :=
  target_chart_member _

theorem source_admitted (y : Z8) : sourceMember (toSource y) :=
  source_chart_member _

theorem source_roundtrip (x : Z8) (hx : sourceMember x) :
    toSource (toTarget x) = x := by
  simp only [toSource,toTarget,target_read_chart,backward_forward,source_chart_read x hx]

theorem target_roundtrip (y : Z8) (hy : targetMember y) :
    toTarget (toSource y) = y := by
  simp only [toSource,toTarget,source_read_chart,forward_backward,target_chart_read y hy]

theorem full_lattice_norm (x : Z8) (hx : sourceMember x) :
    3 * targetNorm4 (toTarget x) = 8 * sourceNorm x := by
  simpa only [toTarget,source_chart_read x hx] using norm_identity (sourceRead x)

theorem full_lattice_map (x : Z8) (hx : sourceMember x) (i : Fin 8) :
    originalM x i = 3 * toTarget x i := by
  simpa only [toTarget,source_chart_read x hx] using original_map (sourceRead x) i

-- Bijection on the actual membership subtypes, not merely on root lists.
def latticeEquiv : {x : Z8 // sourceMember x} ≃ {y : Z8 // targetMember y} where
  toFun x := ⟨toTarget x.val, target_admitted x.val⟩
  invFun y := ⟨toSource y.val, source_admitted y.val⟩
  left_inv x := Subtype.ext (source_roundtrip x.val x.property)
  right_inv y := Subtype.ext (target_roundtrip y.val y.property)

-- Integral pairings, with doubled coordinates and explicit scale.
def sourcePair (x w : Z8) : ℤ :=
  2*x 0*w 0-x 0*w 1-x 1*w 0+2*x 1*w 1+
  (2*x 2*w 2-x 2*w 3-x 3*w 2+2*x 3*w 3)+
  (2*x 4*w 4-x 4*w 5-x 5*w 4+2*x 5*w 5)+
  (2*x 6*w 6-x 6*w 7-x 7*w 6+2*x 7*w 7)

def targetPair4 (y v : Z8) : ℤ :=
  y 0*v 0+y 1*v 1+y 2*v 2+y 3*v 3+
  y 4*v 4+y 5*v 5+y 6*v 6+y 7*v 7

theorem pairing_identity (c d : Z8) :
    3 * targetPair4 (targetChart (forward c)) (targetChart (forward d)) =
      4 * sourcePair (sourceChart c) (sourceChart d) := by
  simp [targetPair4,sourcePair,targetChart,forward,sourceChart]
  <;> ring

theorem full_lattice_pairing (x w : Z8) (hx : sourceMember x) (hw : sourceMember w) :
    3 * targetPair4 (toTarget x) (toTarget w) = 4 * sourcePair x w := by
  simpa only [toTarget,source_chart_read x hx,source_chart_read w hw] using
    pairing_identity (sourceRead x) (sourceRead w)

theorem source_add_member (x w : Z8) (hx : sourceMember x) (hw : sourceMember w) :
    sourceMember (fun i => x i + w i) := by
  rcases hx with ⟨hx1,hx2⟩
  rcases hw with ⟨hw1,hw2⟩
  simp [sourceMember]
  <;> omega

theorem original_add (x w : Z8) (i : Fin 8) :
    originalM (fun j => x j + w j) i = originalM x i + originalM w i := by
  fin_cases i <;> simp [originalM] <;> ring

theorem full_lattice_add (x w : Z8) (hx : sourceMember x) (hw : sourceMember w) :
    toTarget (fun i => x i + w i) = fun i => toTarget x i + toTarget w i := by
  funext i
  have h := original_add x w i
  rw [full_lattice_map _ (source_add_member x w hx hw) i,
    full_lattice_map x hx i, full_lattice_map w hw i] at h
  omega

#print axioms full_lattice_pairing
#print axioms full_lattice_add

#print axioms latticeEquiv
#print axioms full_lattice_norm
#print axioms full_lattice_map

-- Cryptographic certificate comparison must transport the actual bound:
-- targetNorm4 is FOUR times the Euclidean squared norm. No raw bound copy.
theorem source_target_bound (x : Z8) (hx : sourceMember x) (beta : ℤ) :
    sourceNorm x ≤ beta ↔ 3 * targetNorm4 (toTarget x) ≤ 8 * beta := by
  rw [full_lattice_norm x hx]
  omega

def sourceBall (beta : ℤ) := {x : Z8 // sourceMember x ∧ sourceNorm x ≤ beta}
def targetBall (beta : ℤ) := {y : Z8 // targetMember y ∧ 3 * targetNorm4 y ≤ 8 * beta}

def boundedEquiv (beta : ℤ) : sourceBall beta ≃ targetBall beta where
  toFun x := ⟨toTarget x.val, target_admitted x.val,
    (source_target_bound x.val x.property.1 beta).mp x.property.2⟩
  invFun y := ⟨toSource y.val, source_admitted y.val,
    (source_target_bound (toSource y.val) (source_admitted y.val) beta).mpr
      (by simpa only [target_roundtrip y.val y.property.1] using y.property.2)⟩
  left_inv x := Subtype.ext (source_roundtrip x.val x.property.1)
  right_inv y := Subtype.ext (target_roundtrip y.val y.property.1)

#print axioms boundedEquiv

-- Actual degree-two cyclotomic action on the full E8 lattice, not a root-list
-- permutation. Quarter turn on each of the four coordinate planes.
def quarterTurn (y : Z8) : Z8 :=
  ![-y 1,y 0,-y 3,y 2,-y 5,y 4,-y 7,y 6]

theorem quarterTurn_member (y : Z8) (hy : targetMember y) :
    targetMember (quarterTurn y) := by
  rcases hy with ⟨h0,h1,h2,h3,h4,h5,h6,hs⟩
  unfold total at hs
  simp [targetMember, quarterTurn, total]
  <;> omega

theorem quarterTurn_square (y : Z8) :
    quarterTurn (quarterTurn y) = fun i => -y i := by
  funext i
  fin_cases i <;> simp [quarterTurn]

theorem quarterTurn_norm (y : Z8) :
    targetNorm4 (quarterTurn y) = targetNorm4 y := by
  simp [targetNorm4, quarterTurn]
  <;> ring

theorem quarterTurn_pair (y v : Z8) :
    targetPair4 (quarterTurn y) (quarterTurn v) = targetPair4 y v := by
  simp [targetPair4, quarterTurn]
  <;> ring

theorem quarterTurn_add (y v : Z8) :
    quarterTurn (fun i => y i + v i) =
      fun i => quarterTurn y i + quarterTurn v i := by
  funext i
  fin_cases i <;> simp [quarterTurn] <;> ring

def sourceTurn (x : Z8) : Z8 := toSource (quarterTurn (toTarget x))

theorem sourceTurn_member (x : Z8) : sourceMember (sourceTurn x) :=
  source_admitted _

theorem sourceTurn_commute (x : Z8) :
    toTarget (sourceTurn x) = quarterTurn (toTarget x) :=
  target_roundtrip _ (quarterTurn_member _ (target_admitted x))

theorem sourceTurn_norm (x : Z8) (hx : sourceMember x) :
    sourceNorm (sourceTurn x) = sourceNorm x := by
  have a := full_lattice_norm (sourceTurn x) (sourceTurn_member x)
  have b := full_lattice_norm x hx
  rw [sourceTurn_commute, quarterTurn_norm] at a
  omega

theorem sourceTurn_pair (x w : Z8) (hx : sourceMember x) (hw : sourceMember w) :
    sourcePair (sourceTurn x) (sourceTurn w) = sourcePair x w := by
  have a := full_lattice_pairing (sourceTurn x) (sourceTurn w)
    (sourceTurn_member x) (sourceTurn_member w)
  have b := full_lattice_pairing x w hx hw
  rw [sourceTurn_commute, sourceTurn_commute, quarterTurn_pair] at a
  omega

theorem source_neg_member (x : Z8) (hx : sourceMember x) :
    sourceMember (fun i => -x i) := by
  rcases hx with ⟨h1,h2⟩
  simp [sourceMember]
  <;> omega

theorem target_neg_commute (x : Z8) (hx : sourceMember x) :
    toTarget (fun i => -x i) = fun i => -toTarget x i := by
  funext i
  have h : originalM (fun j => -x j) i = -originalM x i := by
    fin_cases i <;> simp [originalM] <;> ring
  rw [full_lattice_map _ (source_neg_member x hx) i, full_lattice_map x hx i] at h
  omega

theorem sourceTurn_square (x : Z8) (hx : sourceMember x) :
    sourceTurn (sourceTurn x) = fun i => -x i := by
  have h : toTarget (sourceTurn (sourceTurn x)) = toTarget (fun i => -x i) := by
    rw [sourceTurn_commute, sourceTurn_commute, quarterTurn_square, target_neg_commute x hx]
  have h' := congrArg toSource h
  simpa only [source_roundtrip _ (sourceTurn_member _),
    source_roundtrip _ (source_neg_member x hx)] using h'

#print axioms quarterTurn_member
#print axioms sourceTurn_square
#print axioms sourceTurn_norm
#print axioms sourceTurn_pair

-- Coordinate matrices derived from the existing chart, not guessed from
-- root counts. Columns of doubledBasis are the actual targetChart ∘ forward
-- applied to the eight coefficient unit vectors. Physical basis = B/2.
def sourceAction (c : Z8) : Z8 :=
  ![c 1 - c 6 + c 7,
    c 1 + c 4 - c 5 - 2*c 6 + 2*c 7,
    -c 0 - c 1 - c 2 - c 6 - c 7,
    -2*c 0 - 2*c 1 - 2*c 2 - c 3 + c 4 + c 5 - 2*c 6 - 2*c 7,
    -c 1 - c 3 + c 4 - 2*c 6,
    -2*c 0 - c 1 - c 3 + c 5 - 2*c 7,
    c 0 + c 2 + c 6,
    -c 1 + c 2 - c 4 + c 5 + 3*c 6 - 2*c 7]

theorem sourceAction_conjugacy (c : Z8) :
    targetChart (forward (sourceAction c)) =
      quarterTurn (targetChart (forward c)) := by
  funext i
  fin_cases i <;> simp [targetChart, forward, sourceAction, quarterTurn] <;> ring

theorem sourceTurn_chart (c : Z8) :
    sourceTurn (sourceChart c) = sourceChart (sourceAction c) := by
  simp only [sourceTurn, toTarget, source_read_chart]
  rw [← sourceAction_conjugacy c]
  simp only [toSource, target_read_chart, backward_forward]

theorem sourceAction_square (c : Z8) :
    sourceAction (sourceAction c) = fun i => -c i := by
  funext i
  fin_cases i <;> simp [sourceAction] <;> ring

open Matrix in
def actionMatrix : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0,1,0,0,0,0,-1,1;
    0,1,0,0,1,-1,-2,2;
    -1,-1,-1,0,0,0,-1,-1;
    -2,-2,-2,-1,1,1,-2,-2;
    0,-1,0,-1,1,0,-2,0;
    -2,-1,0,-1,0,1,0,-2;
    1,0,1,0,0,0,1,0;
    0,-1,1,0,-1,1,3,-2]

open Matrix in
def doubledBasis : Matrix (Fin 8) (Fin 8) ℤ :=
  !![3,3,2,2,-1,-1,3,3;
    1,1,0,0,-1,-1,1,1;
    1,1,0,2,-1,-1,1,1;
    1,1,2,0,-1,-1,1,1;
    -1,-1,0,0,-1,1,3,-3;
    -1,-1,0,0,-1,1,1,-1;
    -1,1,0,0,-1,1,1,-1;
    1,-1,0,0,-1,1,1,-1]

open Matrix in
def gramMatrix : Matrix (Fin 8) (Fin 8) ℤ :=
  !![4,3,2,2,-1,-2,2,4;
    3,4,2,2,-1,-2,2,4;
    2,2,2,1,-1,-1,2,2;
    2,2,1,2,-1,-1,2,2;
    -1,-1,-1,-1,2,0,-3,0;
    -2,-2,-1,-1,0,2,0,-3;
    2,2,2,2,-3,0,6,0;
    4,4,2,2,0,-3,0,6]

open Matrix in
theorem matrix_action_exact (c : Z8) :
    actionMatrix *ᵥ c = sourceAction c := by
  funext i
  fin_cases i <;>
    simp [actionMatrix, sourceAction, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

open Matrix in
theorem matrix_basis_exact (c : Z8) :
    doubledBasis *ᵥ c = targetChart (forward c) := by
  funext i
  fin_cases i <;>
    simp [doubledBasis, targetChart, forward, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

-- Literal rational input matrices for the upstream definition, with the
-- physical (not doubled) Euclidean Gram. The full real-basis witness is
-- still to be assembled in the upstream Lake environment.
def actionQ : Matrix (Fin 8) (Fin 8) ℚ := actionMatrix.map (fun x => (x : ℚ))
def gramQ : Matrix (Fin 8) (Fin 8) ℚ := gramMatrix.map (fun x => (x : ℚ))

theorem actionQ_integral (i j : Fin 8) : ∃ z : ℤ, actionQ i j = z :=
  ⟨actionMatrix i j, rfl⟩

theorem actionQ_root : actionQ ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [actionQ, actionMatrix, pow_two, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem actionQ_isometry : actionQᵀ * gramQ * actionQ = gramQ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [actionQ, gramQ, actionMatrix, gramMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

theorem basis_gram_exact :
    doubledBasisᵀ * doubledBasis = 4 • gramMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [doubledBasis, gramMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

#print axioms sourceAction_conjugacy
#print axioms actionQ_root
#print axioms actionQ_isometry
#print axioms basis_gram_exact

end DASHI.TetracodeE8FullLattice

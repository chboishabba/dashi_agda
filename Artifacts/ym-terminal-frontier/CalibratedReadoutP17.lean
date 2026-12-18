import YM.Extraction.LatticeFamily

/-!
DASHI / Johl Brown, P.17, donor-side symbolic calibrated coefficient export.
Compile against yang-mills-group/OpenAI-YM-20261028
3456e5e75cf8d4cd558955a5c7638fba2d68f464, not a replacement donor.
The complex coefficients are exact mathematical data (noncomputable).
This does not assert that they can be serialized to finite rational literals.
No axioms, sorry, new Family, or new stress insertion.
-/

set_option autoImplicit false
noncomputable section
namespace DASHI.YMCalibratedExport
open scoped BigOperators
open YM YM.Lattice YM.Source MeasureTheory

variable {G : YM.Gauge} (C : YM.Family G)

def formula (N p : ℕ) (t : C.book.Token) :
    YM.Source.Formula G (C.localSection t.1).stencil :=
  (C.localSection t.1).evalC
    ((C.labels.level t.1).scaled (C.path.levels.clock.threshold N)⁻¹
      ((C.factory t.1 N p).terminal.symm t.2))

def prefactor (N : ℕ) (t : C.book.Token) : ℂ :=
  ((C.S.a N : ℂ)^t.1)⁻¹

theorem seen_formula (N p : ℕ) (t : C.book.Token)
    (o : Site (C.side N p)) (U : Config G (C.side N p)) :
    C.seen (N := N) (p := p) t o U =
      prefactor C N t *
        MvPolynomial.aeval (YM.Source.entry (expandAt o U)) (formula C N p t) := by
  simp only [YM.Family.seen, YM.Family.O, YM.Source.TransferData.cylinder,
    YM.Source.initial, Pi.smul_apply, smul_eq_mul, YM.Source.SectionData.places,
    YM.Source.SectionData.evaluate, prefactor, formula]

-- The sparse finite support is that of the ACTUAL calibrated polynomial.
-- Each exponent map retains its full support and each occurrence count.
theorem seen_sparse (N p : ℕ) (t : C.book.Token)
    (o : Site (C.side N p)) (U : Config G (C.side N p)) :
    C.seen (N := N) (p := p) t o U =
      prefactor C N t *
        (∑ e ∈ (formula C N p t).support,
          (formula C N p t).coeff e *
            ∏ i ∈ e.support, (YM.Source.entry (expandAt o U) i) ^ e i) := by
  rw [seen_formula, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  simp


/-- A literal sparse insertion, including the original mesh factor. -/
def sparseRead (N p : ℕ) (t : C.book.Token)
    (o : Site (C.side N p)) (U : Config G (C.side N p)) : ℂ :=
  prefactor C N t *
    (∑ e ∈ (formula C N p t).support,
      (formula C N p t).coeff e *
        ∏ i ∈ e.support, (YM.Source.entry (expandAt o U) i) ^ e i)

theorem sparseRead_eq (N p : ℕ) (t : C.book.Token)
    (o : Site (C.side N p)) (U : Config G (C.side N p)) :
    sparseRead C N p t o U = C.seen (N := N) (p := p) t o U :=
  (seen_sparse C N p t o U).symm

/-- All joint words, including repeated labels and arbitrary positions. -/
theorem joint_sparse (N p n : ℕ) (v : Fin n → C.book.Token)
    (x : Fin n → Site (C.side N p)) (U : Config G (C.side N p)) :
    (∏ i, sparseRead C N p (v i) (x i) U) =
    ∏ i, C.seen (N := N) (p := p) (v i) (x i) U := by
  apply Finset.prod_congr rfl
  intro i _
  exact sparseRead_eq C N p (v i) (x i) U

/-- The original normalized Wilson law, not a product of marginals. -/
theorem joint_sparse_moment (N p n : ℕ) (v : Fin n → C.book.Token)
    (x : Fin n → Site (C.side N p)) :
    (∫ U, (∏ i, sparseRead C N p (v i) (x i) U)
      ∂YM.Wilson.law G (C.side N p) (C.beta N p)) = C.numeric N p v x := by
  rw [C.num]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall (joint_sparse C N p n v x)


/-- Literal integrated sparse word, with the actual original token/position
    geometry retained. -/
def sparseNumeric (N p : ℕ) {n : ℕ} (v : Fin n → C.book.Token)
    (x : Fin n → Site (C.side N p)) : ℂ :=
  ∫ U, (∏ i, sparseRead C N p (v i) (x i) U)
    ∂YM.Wilson.law G (C.side N p) (C.beta N p)

theorem sparseNumeric_eq (N p : ℕ) {n : ℕ} (v : Fin n → C.book.Token)
    (x : Fin n → Site (C.side N p)) :
    sparseNumeric C N p v x = C.numeric N p v x :=
  joint_sparse_moment C N p n v x

/-- Preserve the actual calibrated complex conjugation law. -/
theorem sparse_real_eval {N p n : ℕ} (H : C.Makes)
    (v : Fin n → C.book.Token) (hv : ∀ i, C.ref (v i).1 ≤ N)
    (x : Fin n → Site (C.side N p)) :
    sparseNumeric C N p (C.book.conjugate ∘ v) x =
      star (sparseNumeric C N p v x) := by
  simp only [sparseNumeric_eq]
  exact C.real_eval H v hv x

/-- Preserve the donor's actual signed Euclidean action, including time
    reflection when s is the corresponding signed transformation. -/
theorem sparse_oriented {N p n : ℕ} (H : C.Makes)
    (v : Fin n → C.book.Token) (hv : ∀ i, C.ref (v i).1 ≤ N)
    (s : Signed) (t : Site (C.side N p))
    (x : Fin n → Site (C.side N p)) :
    sparseNumeric C N p (C.book.move s ∘ v) (affine s t ∘ x) =
      sparseNumeric C N p v x := by
  simp only [sparseNumeric_eq]
  exact C.oriented H v hv s t x

theorem sparse_anchored {N p n : ℕ} (H : C.Makes)
    (v : Fin n → C.book.Token) (hv : C.sufficient N v)
    (t : Site (C.side N p)) (x : Fin n → Site (C.side N p)) :
    sparseNumeric C N p v (fun i => x i + t) =
      sparseNumeric C N p v x := by
  simp only [sparseNumeric_eq]
  exact C.anchored H v hv t x

end DASHI.YMCalibratedExport

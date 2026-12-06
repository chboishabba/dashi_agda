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
open YM YM.Lattice YM.Source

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

end DASHI.YMCalibratedExport

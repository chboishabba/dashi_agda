import ShorDenseFactorFamilyExact
import ShorCanonicalComplexCharacterExact

/-!
Mathematical list-to-complex interpretation using the SAME primitive
root and AdjoinRoot owner as the original complex character. This is
not an Agda proof or a cross-kernel coercion.
-/
namespace DASHI.ShorDenseRootInterpretationExact
open Polynomial
open DASHI.ShorPolynomialReceiptWeldExact
open DASHI.ShorDenseFactorFamilyExact
open DASHI.ShorCanonicalComplexCharacterExact
noncomputable section

def complexEval (z : ℂ) : List ℚ → ℂ
  | [] => 0
  | a :: as => (algebraMap ℚ ℂ a) * z^as.length + complexEval z as

theorem complexEval_encode (z : ℂ) (as : List ℚ) :
    (encode as).eval₂ (algebraMap ℚ ℂ) z = complexEval z as := by
  induction as with
  | nil => simp [encode, complexEval]
  | cons a as ih =>
    simp [encode, complexEval, ih, eval₂_add, eval₂_mul, eval₂_pow]

def modulusList (N : ℕ+) : List ℚ := 1 :: monicTail (cyclo N)

theorem modulusList_encoding (N : ℕ+) :
    encode (modulusList N) = cyclo N :=
  monic_encoding _ (cyclotomic.monic _ _)

theorem modulusList_root (N : ℕ+) :
    complexEval (root N) (modulusList N) = 0 := by
  rw [← complexEval_encode, modulusList_encoding]
  exact cycloRootEval N

theorem modulusList_degree (N : ℕ+) :
    (cyclo N).degree = ((modulusList N).length - 1 : ℕ) := by
  rw [← modulusList_encoding, modulusList]
  simpa using monic_list_degree (monicTail (cyclo N))

def listBase (N : ℕ+) (as : List ℚ) : CycloBase N :=
  AdjoinRoot.mk (cyclo N) (encode as)

theorem listBase_eval (N : ℕ+) (as : List ℚ) :
    evalBase N (listBase N as) = complexEval (root N) as := by
  unfold listBase evalBase
  rw [AdjoinRoot.lift_mk, complexEval_encode]

theorem bounded_degree (N : ℕ+) (as : List ℚ)
    (h : as.length < (modulusList N).length) :
    (encode as).degree < (cyclo N).degree := by
  have hb : as.length ≤ (monicTail (cyclo N)).length := by
    simpa [modulusList] using h
  rw [← modulusList_encoding, modulusList, monic_list_degree]
  exact (encode_degree as).trans_le (by exact_mod_cast hb)

theorem bounded_representative (N : ℕ+) (as : List ℚ)
    (h : as.length < (modulusList N).length) :
    representative N (listBase N as) = encode as := by
  unfold representative listBase
  rw [AdjoinRoot.modByMonicHom_mk]
  exact (modByMonic_eq_self_iff (cyclotomic.monic _ _)).2 (bounded_degree N as h)

-- Actual complex interpretation cannot collapse distinct canonical
-- reduced lists. This is stronger than equality at finitely many
-- test points; it uses the existing faithful primitive-root field.
theorem bounded_root_injective (N : ℕ+) (as bs : List ℚ)
    (ha : Trimmed as) (hb : Trimmed bs)
    (hsa : as.length < (modulusList N).length)
    (hsb : bs.length < (modulusList N).length)
    (he : complexEval (root N) as = complexEval (root N) bs) :
    as = bs := by
  have h : listBase N as = listBase N bs := by
    apply evalBase_injective N
    simpa only [listBase_eval] using he
  have hr := congrArg (representative N) h
  rw [bounded_representative N as hsa, bounded_representative N bs hsb] at hr
  exact trimmed_encode_injective as bs ha hb hr

#print axioms modulusList_root
#print axioms bounded_root_injective
end
end DASHI.ShorDenseRootInterpretationExact

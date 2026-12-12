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

-- Exact scalar correspondence on the actual native-style list family.
-- No theorem is cast into Agda: this is the mathematical interpreter's
-- own proof of the literal results of supplied, conserved operations.
theorem modulus_nonconstant (M : ℕ+) : 1 < (modulusList M).length := by
  cases h : monicTail (cyclo M) with
  | nil =>
    have hz := modulusList_root M
    simp [modulusList, h, complexEval] at hz
  | cons c cs => simp [modulusList, h]

theorem supplied_modulus (f : ℕ → List ℚ) (law : SuppliedLaw f) (M : ℕ+) :
    1 :: f ((M : ℕ)-1) = modulusList M := by
  have hm : (M : ℕ)-1+1 = (M : ℕ) := by
    have hp := M.pos
    omega
  apply trimmed_encode_injective
  · simp [Trimmed]
  · simp [modulusList, Trimmed]
  · rw [suppliedFamily_encoding f law, hm, modulusList_encoding]
    rfl

theorem supplied_degree_positive (f : ℕ → List ℚ) (law : SuppliedLaw f) (M : ℕ+) :
    0 < (f ((M : ℕ)-1)).length := by
  have h := modulus_nonconstant M
  rw [← supplied_modulus f law M] at h
  simpa using h

-- The actual quotient receipt, rather than an assumed interpretation
-- of the returned list, identifies the result at the primitive root.
theorem conserved_root_eval (M : ℕ+) (raw : ℚ[X]) (out q : List ℚ)
    (h : raw = encode out + encode (modulusList M) * encode q) :
    raw.eval₂ (algebraMap ℚ ℂ) (root M) = complexEval (root M) out := by
  rw [h, eval₂_add, eval₂_mul, modulusList_encoding, cycloRootEval,
    zero_mul, add_zero, complexEval_encode]

theorem constant_root_eval (M : ℕ+) (a : ℚ) :
    complexEval (root M) [a] = algebraMap ℚ ℂ a := by
  simp [complexEval]

-- Recover reciprocal root from the ORIGINAL character's conjugation
-- and the primitive cycle, including the order-one boundary.
theorem root_star_power (M : ℕ+) :
    star (root M) = root M ^ ((M : ℕ)-1) := by
  have h1 : character M (1 : ZMod M) = root M := by
    change root M ^ (1 : ZMod M).val = root M
    rw [show (1 : ZMod M) = ((1 : ℕ) : ZMod M) by simp, ZMod.val_natCast]
    simpa using (pow_eq_pow_mod 1 (rootPrimitive M).pow_eq_one).symm
  have hu : star (root M) * root M = 1 := by
    rw [← h1, characterStar, ← characterAdd, neg_add_cancel, characterZero]
  have hp : root M ^ ((M : ℕ)-1) * root M = 1 := by
    rw [← pow_succ, show (M : ℕ)-1+1 = (M : ℕ) by
      have h := M.pos
      omega, (rootPrimitive M).pow_eq_one]
  calc
    star (root M) = star (root M) * 1 := by simp
    _ = star (root M) * (root M ^ ((M : ℕ)-1) * root M) := by rw [hp]
    _ = root M ^ ((M : ℕ)-1) * (star (root M) * root M) := by ring
    _ = _ := by rw [hu, mul_one]

def reciprocalRaw (M : ℕ+) : List ℚ → ℚ[X]
  | [] => 0
  | a :: as => C a * X ^ (((M : ℕ)-1)*as.length) + reciprocalRaw M as

theorem reciprocalRaw_eval (M : ℕ+) (a : List ℚ) :
    (reciprocalRaw M a).eval₂ (algebraMap ℚ ℂ) (root M) =
      star (complexEval (root M) a) := by
  induction a with
  | nil => simp [reciprocalRaw,complexEval]
  | cons c cs ih =>
    rw [reciprocalRaw,eval₂_add,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,
      pow_mul,← root_star_power,ih]
    simp [complexEval, map_add, map_mul, map_pow]

-- The two scalar equalities reflect to literal coefficient equality.
-- The analytic input is ONLY the positive Gauss evaluation of the
-- actual a, supplied by foldedReceiptNormalization in the donor.
-- All operation results must supply their own polynomial conservation.
theorem scalar_square_literal (M N : ℕ+) (a out q : List ℚ)
    (ha : complexEval (root M) a = alpha N)
    (hc : Trimmed out) (hb : out.length < (modulusList M).length)
    (hr : encode a * encode a = encode out + encode (modulusList M) * encode q) :
    out = [1 / (N : ℚ)] := by
  have h := conserved_root_eval M _ out q hr
  rw [eval₂_mul, complexEval_encode, ha, ← pow_two, alphaSquared] at h
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast N.ne_zero
  apply bounded_root_injective M out [1/(N : ℚ)] hc
    (by simp [Trimmed, hn]) hb
  · simpa using modulus_nonconstant M
  · rw [constant_root_eval]
    push_cast
    exact h.symm

theorem scalar_real_literal (M N : ℕ+) (a out q : List ℚ)
    (ha : complexEval (root M) a = alpha N)
    (ca : Trimmed a) (co : Trimmed out)
    (ba : a.length < (modulusList M).length)
    (bo : out.length < (modulusList M).length)
    (hr : reciprocalRaw M a = encode out + encode (modulusList M) * encode q) :
    out = a := by
  have h := conserved_root_eval M _ out q hr
  rw [reciprocalRaw_eval, ha, alphaReal] at h
  exact bounded_root_injective M out a co ca bo ba (h.symm.trans ha.symm)

#print axioms supplied_degree_positive
#print axioms conserved_root_eval
#print axioms root_star_power
#print axioms scalar_square_literal
#print axioms scalar_real_literal


end
end DASHI.ShorDenseRootInterpretationExact

"""Emit candidate Lean certificates from accepted *public* native receipt bytes.

No synthetic fixture generation, external Lean code, or cryptanalytic
workload. All emitted terms are from fixed templates and bounded integer
rational lists. Lean, not this generator, must check each proof.
"""
import argparse
import json
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from check_shor_native_receipt import CASES, MAX_BYTES, unique_object, require, coefficient, receive
from check_shor_original_execution import compile_wire_qft, public_wire_phase_check, public_terminal_swap_check

def rat(pair):
    x=coefficient(pair)
    return f"({x.numerator} / {x.denominator} : ℚ)"

def poly(xs):
    return "["+", ".join(map(rat,xs))+"]"

def rows(xs):
    return "["+", ".join(map(poly,xs))+"]"

def table(xs):
    return "["+", ".join(map(rows,xs))+"]"

def fixture(obj,derived):
    n,w=obj["dimensions"]
    M=4*n
    e=n.bit_length()-1
    p,a,_,beta,aq,bq=obj["scalars"]
    T,U,O,F,_,pq,_,oq=obj["tables"]
    masses=derived["mass_reduced"]
    mquot=derived["mass_quotients"]
    # Conservative fixed public check budgets. Do not select an event
    # predicate by running a recovery search: the theorem is universal.
    S=sum((abs(coefficient(c)) for row in masses for c in row),Fraction())
    D=4096
    # Common fixed public loss budget; scale cut tolerance by row count.
    eps=Fraction(1,128*(n+1))
    depth=max(1,max(1,(8*S/eps).__ceil__()).bit_length())
    delta=Fraction(1,16)
    require(8*S<=eps*2**depth and 4*(n+1)*eps<=delta and
            Fraction(4*(n+1),D)<=delta,"public proof budgets")
    def mat(name,data):
        return f"def {name}Data : List (List (List ℚ)) := {table(data)}\ndef {name} : Matrix (ZMod N) (Fin {w}) (List ℚ) := fun i j => (({name}Data.getD i.val []).getD j.val [])"
    def vec(name,data):
        return f"def {name}Data : List (List ℚ) := {rows(data)}\ndef {name} : ZMod N → List ℚ := fun i => {name}Data.getD i.val []"
    defs="\n".join(f"def {name} : List ℚ := {poly(data)}" for name,data in
                   (("modulus",p),("a",a),("beta",beta),("aq",aq),("bq",bq)))
    mats="\n".join(mat(name,data) for name,data in
                   (("input",T),("prep",U),("out",F),("prepQ",pq),("outQ",oq)))
    targets=[row[0] for row in obj["oracle"]]
    # Concrete serialization of the existing public compiler output,
    # not a second compiler used to construct the proof witness.
    trace=compile_wire_qft(n)
    public_wire_phase_check(n,trace)
    public_terminal_swap_check(n,trace,F)
    core=[];swaps=[]
    for op,t,c,power in trace:
        if op=="H":core.append(f"AddressTag.H {t}")
        elif op=="CP":
            require(power%4==0,"enlarged root exponent")
            core.append(f"AddressTag.CP {t} {c} {power//4}")
        elif op=="SWAP":swaps.append(f"({t}, {c})")
        else:raise ValueError("wire tag")
    core_literal="["+", ".join(core)+"]"
    swap_literal="["+", ".join(swaps)+"]"
    et=f"({eps.numerator}/{eps.denominator}:ℝ)"
    dt=f"({delta.numerator}/{delta.denominator}:ℝ)"
    # All concrete finite equalities are goals checked by Lean. Ring
    # normalization is a proof-producing tactic, never an axiom.
    simplify="norm_num [N,M,input,inputData,prep,prepData,out,outData,prepQ,prepQData,outQ,outQData,a,beta,aq,bq,modulus,mass,massData,massQ,massQData,chart,chartData,encode,reciprocalRaw,forwardRaw,rowMassRaw,sum_zmod_fin,Fin.sum_univ_succ,Equiv.swap_apply_def,ZMod.val_natCast] <;> ring"
    return f"""
namespace Fixture{n}
def N : ℕ+ := {n}
def M : ℕ+ := {M}
{defs}
{mats}
{vec("mass",masses)}
{vec("massQ",mquot)}
def literalCore : List AddressTag := {core_literal}
def literalSwaps : List (ℕ × ℕ) := {swap_literal}

theorem coreMatchesTyped : literalCore = addressTrace {e} := by decide

theorem swapsMatchAddresses : literalSwaps = reversalAddresses {e} := by decide

theorem swapsActExactly (i : ℕ) (hi : i < {e}) :
    replayAddressPairs literalSwaps i = {e}-1-i := by
  rw [swapsMatchAddresses]
  exact reversalAddresses_action {e} i hi

#print axioms swapsActExactly

#print axioms coreMatchesTyped
#print axioms swapsMatchAddresses

def chartData : List (Fin {w}) := {targets}
def chart (i : ZMod N) : Fin {w} ≃ Fin {w} :=
  Equiv.swap 0 (chartData.getD i.val 0)

theorem modulus_exact : encode (modulusList M) = encode modulus := by
  rw [modulusList_encoding]
  change cyclotomic (2^({e+1}+1)) ℚ = encode modulus
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  norm_num [modulus,encode,Finset.sum_range_succ] <;> ring

theorem scalar_square : encode a*encode a=encode beta+encode (modulusList M)*encode aq := by
  rw [modulus_exact]
  {simplify}

theorem reciprocal_dimension : encode [1/(N:ℚ)]=encode beta+encode (modulusList M)*encode bq := by
  rw [modulus_exact]
  {simplify}

theorem preparation : ∀ i j, forwardRaw a input i j =
    encode (prep i j)+encode (modulusList M)*encode (prepQ i j) := by
  intro i j
  rw [modulus_exact]
  fin_cases i <;> fin_cases j <;> ({simplify})

theorem finalStage : ∀ i j, forwardRaw a (fun k l => prep k (chart k l)) i j =
    encode (out i j)+encode (modulusList M)*encode (outQ i j) := by
  intro i j
  rw [modulus_exact]
  fin_cases i <;> fin_cases j <;> ({simplify})

theorem rowReceipts : ∀ i, rowMassRaw M N out i =
    encode (mass i)+encode (modulusList M)*encode (massQ i) := by
  intro i
  rw [modulus_exact]
  fin_cases i <;> ({simplify})

theorem cleanMass : totalMass (representedTable M N input)=1 := by
  norm_num [totalMass,rowMass,representedTable,sum_zmod_fin,Fin.sum_univ_succ,
    N,M,input,inputData,complexEval,ZMod.val_natCast]

def rootWitness : Rect := angleRect (splitAngle 2 24 (2/(M:ℚ))) 36

theorem rootWitness_sound : rootWitness.sound (root M) := by
  apply actual_split_root_sound M 2 24 36 rootWitness
  unfold splitAngleRect rootWitness
  have h : |(splitAngle 2 24 (2/(M:ℚ))).center|/(36+1:ℕ) ≤ 1/2 := by decide
  simp [h]

theorem positiveNormalization : 0 < (lower (enclose rootWitness a).re:ℝ) := by
  have h : 0 < lower (enclose rootWitness a).re := by decide
  exact_mod_cast h

theorem allocation : 8*(massL1 (massLists N mass):ℝ) ≤ {et}*(2:ℝ)^{depth} := by
  norm_num [massL1,massLists,mass,massData,coefficientL1,N,List.ofFn,Fin.sum_univ_succ,ZMod.val_natCast]

theorem eventCertificate (pred : ℕ → Bool) :
    let original := transform N (permuteTarget chart (transform N (representedTable M N input)))
    let ws := weights original
    let c := unitCuts (clippedUnitBounds (massBalls M {depth} (massLists N mass)))
    gridLaw ws.length c {D} none ≤ ENNReal.ofReal {dt} ∧
      uniformUnit (gridPredicateEvent ws.length c {D} pred) ≤
        uniformUnit (originalPredicateEvent ws pred) ∧
      uniformUnit (originalPredicateEvent ws pred) ≤
        uniformUnit (gridPredicateEvent ws.length c {D} pred)+ENNReal.ofReal {dt} := by
  exact originalNative_event_budget M N (by decide) a beta aq bq scalar_square
    reciprocal_dimension rootWitness rootWitness_sound positiveNormalization
    chart input prep prepQ out outQ preparation finalStage cleanMass mass massQ rowReceipts
    {depth} (by decide) {et} {dt} (by norm_num) allocation {D}
    (by norm_num [N]) (by norm_num [N]) pred

#print axioms eventCertificate
end Fixture{n}
"""

HEADER="""import ShorNativeMassProjectionExact
import ShorWireFourierPhaseExact
open Polynomial
open DASHI.ShorPolynomialReceiptWeldExact
open DASHI.ShorDenseRootInterpretationExact
open DASHI.ShorCanonicalComplexCharacterExact
open DASHI.ShorBornCumulativeWeldExact
open DASHI.ShorBornMassEnclosureExact
open DASHI.ShorEnclosedMassCutExact
open DASHI.ShorCertifiedAngleEnclosureExact
open DASHI.ShorRationalEnclosureAlgebraExact
open DASHI.ShorNativeMassProjectionExact
open DASHI.ShorWireFourierPhaseExact
open DASHI.ShorGridLawCouplingExact
open DASHI.ShorCertifiedIntervalObservationExact
open DASHI.ShorFiniteTicketMeasurementExact
open scoped BigOperators ENNReal
noncomputable section
theorem sum_zmod_fin (N : ℕ+) {A : Type*} [AddCommMonoid A] (f : ZMod N → A) :
    (∑ i : ZMod N, f i) = ∑ i : Fin (N:ℕ), f (ZMod.finEquiv N i) := by
  symm
  exact Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ (fun _ => rfl)
"""

def emit(native,derived,out):
    require(native.stat().st_size<=MAX_BYTES and derived.stat().st_size<=MAX_BYTES,"receipt size")
    raw=native.read_bytes()
    ns=json.loads(raw,object_pairs_hook=unique_object)
    ds=json.loads(derived.read_bytes(),object_pairs_hook=unique_object)
    require(set(ds)=={"schema","native_sha256","fixtures"} and
            ds["schema"]=="dashi-shor-derived-mass-v1" and
            ds["native_sha256"]==sha256(raw).hexdigest(),"derived identity")
    require(type(ns) is list and len(ns)==len(CASES) and
            type(ds["fixtures"]) is list and len(ds["fixtures"])==len(CASES),"fixture scope")
    seen=set();parts=[]
    for obj,der in zip(ns,ds["fixtures"]):
        key,_,expected=receive(obj)
        require(key not in seen and der==expected,"derived fixture mismatch")
        seen.add(key)
        parts.append(fixture(obj,der))
    require(seen==CASES,"public fixtures")
    with out.open("x") as f:
        f.write("-- Native receipt SHA256: "+sha256(raw).hexdigest()+"\n"+HEADER+
                "\n".join(parts)+"\nend\n")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("native",type=Path);p.add_argument("derived",type=Path)
    p.add_argument("output",type=Path)
    a=p.parse_args();emit(a.native,a.derived,a.output)

import GRHJournalEuclideanExact
import PrimeCert.Pocklington
import Mathlib.FieldTheory.Finite.Basic

/-! Johl Brown / DASHI. Original DPR1/DPJ1 byte-specific proof receiver.
Classical Pocklington and Fermat/prime-field strong rejection. Uses
Kenny Lau and Bhavik Mehta's PrimeCert.Pocklington (Apache-2.0),
in particular the actual per-factor-witness pocklington_test and
kernel-reducible modular exponentiation. No primality oracle, GRH,
native_decide or trusted serialized count. Source candidate.
The literal decoder and proof relation are distinct from a proved
refinement of the external Rust/C decoder or filesystem durability. -/
namespace Dashi.GRHWireTraceExact
open Dashi.GRHJournalEuclideanExact Dashi.GRHDirichletWeightedPrimeExact

structure Scope where
  q : Nat
  a : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

structure Factor where
  child : Nat
  exponent : Nat
  witness : Nat
  deriving DecidableEq, Repr

structure Node where
  value : Nat
  factors : List Factor
  deriving DecidableEq, Repr

structure Decision where
  kind : Nat
  candidate : Nat
  payload : Nat
  deriving DecidableEq, Repr

structure Snapshot where
  scope : Scope
  nodes : List Node
  decisions : List Decision
  deriving DecidableEq, Repr

structure Cell where
  graph : List Node
  decision : Decision
  deriving DecidableEq, Repr

structure Packet where
  -- Preserve the global DPR1 graph even for zero decisions.
  -- DPJ1 has an empty header graph and local graphs in the cells.
  rootGraph : List Node
  cells : List Cell
  deriving DecidableEq, Repr

abbrev Bytes := List Nat
abbrev Parser (α : Type) := Bytes → Option (α × Bytes)

def takeExact (n : Nat) : Parser Bytes := fun xs =>
  if n ≤ xs.length then some (xs.take n, xs.drop n) else none

def be (xs : Bytes) : Nat := xs.foldl (fun a b => 256*a+b) 0

def u32 : Parser Nat := fun xs => do
  let (v,rest) ← takeExact 4 xs
  return (be v,rest)

def natural : Parser Nat := fun xs => do
  let (n,rest) ← u32 xs
  if n>512 then none else do
    let (v,tail) ← takeExact n rest
    if v.head?=some 0 then none else return (be v,tail)

def many {α : Type} (p : Parser α) : Nat → Parser (List α)
  | 0 => fun xs => some ([],xs)
  | n+1 => fun xs => do
    let (a,rest) ← p xs
    let (ys,tail) ← many p n rest
    return (a::ys,tail)

def boundedList {α : Type} (cap : Nat) (p : Parser α) : Parser (List α) := fun xs => do
  let (n,rest) ← u32 xs
  if n>cap then none else many p n rest

def scopeParser : Parser Scope := fun xs => do
  let (q,xs) ← natural xs
  let (a,xs) ← natural xs
  let (l,xs) ← natural xs
  let (h,xs) ← natural xs
  return (⟨q,a,l,h⟩,xs)

def factorParser : Parser Factor := fun xs => do
  let (c,xs) ← u32 xs
  let (e,xs) ← u32 xs
  let (w,xs) ← u32 xs
  return (⟨c,e,w⟩,xs)

def nodeParser : Parser Node := fun xs => do
  let (n,xs) ← natural xs
  let (fs,xs) ← boundedList 64 factorParser xs
  return (⟨n,fs⟩,xs)

def decisionParser : Parser Decision := fun xs => do
  let (k,xs) ← u32 xs
  let (n,xs) ← natural xs
  let (v,xs) ← (if k=1 then u32 else if k=2 ∨ k=3 then natural else fun _ => none) xs
  return (⟨k,n,v⟩,xs)

def decodeSnapshot (expected : Scope) (xs : Bytes) : Option Snapshot := do
  if xs.length>4194304 then none else do
    let (magic,xs) ← takeExact 4 xs
    if magic≠[68,80,82,49] then none else do
      let (sc,xs) ← scopeParser xs
      if sc≠expected then none else do
        let (g,xs) ← boundedList 512 nodeParser xs
        let (ds,xs) ← boundedList 8192 decisionParser xs
        if xs.isEmpty then some ⟨sc,g,ds⟩ else none

def frameParser : Parser Bytes := fun xs => do
  let (n,xs) ← u32 xs
  if n=0 ∨ n>4194304 then none else takeExact n xs

-- The expected one-candidate scope is derived from the original
-- Euclidean progression, never from a saved cursor or count.
def journalTail (sc : Scope) : Nat → Nat → Bytes → Option (List Cell)
  | 0,_,xs => if xs.isEmpty then some [] else none
  | fuel+1,next,xs =>
    if xs.isEmpty then some [] else if next>sc.hi then none else do
      let (raw,rest) ← frameParser xs
      let snap ← decodeSnapshot ⟨sc.q,sc.a,next-1,next⟩ raw
      match snap.decisions with
      | [d] =>
        if d.candidate≠next then none else do
          let tail ← journalTail sc fuel (next+sc.q) rest
          return ⟨snap.nodes,d⟩::tail
      | _ => none

def decodeJournal (sc : Scope) (xs : Bytes) : Option (List Cell) := do
  if xs.length>67108864 then none else do
    let (magic,xs) ← takeExact 4 xs
    if magic≠[68,80,74,49] then none else do
      let (raw,rest) ← frameParser xs
      let header ← decodeSnapshot sc raw
      if header.nodes.isEmpty && header.decisions.isEmpty then
        journalTail sc 8192 (first sc.q sc.a sc.lo) rest
      else none

-- Both formats share the literal record carrier; a DPJ1 cell keeps its
-- own graph and its own local root indices. No graph remap is trusted.
def decodeWire (sc : Scope) (xs : Bytes) : Option Packet := do
  if !(xs.all (fun b => decide (b<256))) then none
  else if sc.q=0 ∨ sc.a≥sc.q ∨ sc.lo>sc.hi then none
  else if xs.take 4=[68,80,82,49] then do
    let snap ← decodeSnapshot sc xs
    return ⟨snap.nodes,snap.decisions.map (fun d => ⟨snap.nodes,d⟩)⟩
  else do
    let cells ← decodeJournal sc xs
    return ⟨[],cells⟩

structure Claim where
  p : Nat
  e : Nat
  a : Nat
  deriving DecidableEq, Repr

def resolveFactors (prev : List Node) : List Factor → Option (List Claim)
  | [] => some []
  | f::fs => do
    let child ← prev[f.child]?
    let tail ← resolveFactors prev fs
    return ⟨child.value,f.exponent,f.witness⟩::tail

def factorProduct : List Claim → Nat
  | [] => 1
  | f::fs => f.p^f.e * factorProduct fs

-- Original wire uses one witness PER factor, not necessarily a common
-- primitive root. PrimeCert's per-factor test is the correct donor.
def FactorProof (n : Nat) (f : Claim) : Prop :=
  f.p.Prime ∧ 0<f.e ∧ 2≤f.a ∧ f.a<n ∧
  (powModTR f.a (n-1) n).beq 1 = true ∧
  ((predModKR (powModTR f.a ((n-1)/f.p) n) n).gcd n).beq 1 = true

def FactorsProof (n : Nat) : List Claim → Prop
  | [] => True
  | f::fs => FactorProof n f ∧ FactorsProof n fs

theorem factorProduct_ne_zero {n : Nat} {fs : List Claim}
    (h : FactorsProof n fs) : factorProduct fs≠0 := by
  induction fs with
  | nil => simp [factorProduct]
  | cons f fs ih =>
    exact mul_ne_zero (pow_ne_zero _ h.1.1.ne_zero) (ih h.2)

theorem factorPrimitive {n : Nat} (hn : 2≤n) {f : Claim}
    (h : FactorProof n f) :
    ∃ a : Nat, a^(n-1) ≡ 1 [MOD n] ∧
      Nat.gcd (a^((n-1)/f.p)-1) n=1 := by
  obtain ⟨hp,he,ha,han,hfer,hg⟩ := h
  refine ⟨f.a,?_,?_⟩
  · have H := powMod_eq_of_powModTR _ _ _ _ hfer
    change f.a^(n-1)%n=1%n
    rw [Nat.mod_eq_of_lt (show 1<n by omega)]
    exact H
  · have H : PocklingtonPred n f.a f.p :=
      PocklingtonPred.base hp (by simpa only [Nat.pred_eq_sub_one,Nat.div_eq_div] using hg)
        (by simp [Nat.blt_eq]; omega)
    exact H f.p (Nat.mem_primeFactors.mpr ⟨hp,dvd_rfl,hp.ne_zero⟩)

theorem factorProduct_primitive {n : Nat} (hn : 2≤n) {fs : List Claim}
    (h : FactorsProof n fs) :
    ∀ p ∈ (factorProduct fs).primeFactors, ∃ a : Nat,
      a^(n-1) ≡ 1 [MOD n] ∧ Nat.gcd (a^((n-1)/p)-1) n=1 := by
  induction fs with
  | nil => simp [factorProduct]
  | cons f fs ih =>
    intro p hp
    change p ∈ (f.p^f.e * factorProduct fs).primeFactors at hp
    rw [Nat.primeFactors_mul (pow_ne_zero _ h.1.1.ne_zero) (factorProduct_ne_zero h.2),
      Nat.primeFactors_prime_pow h.1.2.1.ne' h.1.1,Finset.mem_union,Finset.mem_singleton] at hp
    rcases hp with rfl | hp
    · exact factorPrimitive hn h.1
    · exact ih h.2 p hp

-- Same final argument as PrimeCert.pocklington_certify (Lau/Mehta),
-- but consumes the donor's general per-factor witness hypothesis.
theorem multiPocklington (n : Nat) (fs : List Claim) (hn : 2≤n)
    (hd : factorProduct fs ∣ n-1) (hF : n<factorProduct fs^2)
    (hf : FactorsProof n fs) : n.Prime := by
  by_contra hnp
  have H := pocklington_test n (factorProduct fs) (by omega) hd
    (factorProduct_primitive hn hf) n.minFac (n.minFac_prime (by omega)) n.minFac_dvd
  have hp : 2≤n.minFac := (n.minFac_prime (by omega)).two_le
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (by omega : 1≤n.minFac)] at H
  have hle := Nat.le_of_dvd (by omega : 0<n.minFac-1) H
  have hlt : factorProduct fs<n.minFac := by omega
  exact lt_asymm hF (((Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mpr hlt).trans_le
    (Nat.minFac_sq_le_self (by omega) hnp))

-- The first two-adic power equal to one either starts at one or has
-- a preceding root -1. This holds over the actual prime field.
theorem squareChain {K : Type*} [Field K] (x : K) (s : Nat)
    (h : x^(2^s : Nat)=1) :
    x=1 ∨ ∃ j<s, x^(2^j : Nat) = -1 := by
  induction s with
  | zero => left; simpa using h
  | succ s ih =>
    have H : x^(2^s : Nat)*x^(2^s : Nat)=1 := by
      simpa only [pow_succ (2:Nat),pow_mul,pow_two] using h
    rcases mul_self_eq_one_iff.mp H with H | H
    · rcases ih H with H | ⟨j,hj,H⟩
      · exact Or.inl H
      · exact Or.inr ⟨j,by omega,H⟩
    · exact Or.inr ⟨s,by omega,H⟩

theorem strongReject (n a d s : Nat) (hn : 3≤n) (ha : 1<a) (han : a<n)
    (hdecomp : n-1=d*2^s)
    (h0 : (powModTR a d n).beq 1=false)
    (hneg : ∀ j<s, (powModTR a (d*2^j) n).beq (n-1)=false) :
    ¬ n.Prime := by
  intro hp
  letI : Fact n.Prime := ⟨hp⟩
  have haz : (a:ZMod n)≠0 := by
    intro hz
    have H := (ZMod.natCast_eq_zero_iff a n).mp hz
    exact (not_le_of_gt han) (Nat.le_of_dvd (by omega) H)
  have hf := ZMod.pow_card_sub_one_eq_one haz
  rw [hdecomp,pow_mul] at hf
  rcases squareChain ((a:ZMod n)^d) s hf with H | ⟨j,hj,H⟩
  · have H' : ((a^d : Nat):ZMod n)=(1:Nat) := by simpa only [Nat.cast_pow,Nat.cast_one] using H
    have Hr := (ZMod.natCast_eq_natCast_iff' _ _ _).mp H'
    rw [Nat.mod_eq_of_lt (show 1<n by omega)] at Hr
    exact powMod_ne_of_powModTR _ _ _ _ h0 Hr
  · have hminus : ((n-1:Nat):ZMod n) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_one,← Nat.cast_add,show n-1+1=n by omega,ZMod.natCast_self]
    have H' : ((a^(d*2^j):Nat):ZMod n)=((n-1:Nat):ZMod n) := by
      rw [Nat.cast_pow,pow_mul,hminus]
      exact H
    have Hr := (ZMod.natCast_eq_natCast_iff' _ _ _).mp H'
    rw [Nat.mod_eq_of_lt (show n-1<n by omega)] at Hr
    exact powMod_ne_of_powModTR _ _ _ _ (hneg j hj) Hr

-- A node is proved from precisely its resolved wire factor labels;
-- previous graph proof may be reused across records, never across an
-- unrelated root index. GraphProof checks every node, even unused ones.
def strictlyIncreasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a::b::rest => decide (a<b) && strictlyIncreasing (b::rest)

def nodeShape (prev : List Node) (v : Node) : Bool :=
  decide (2≤v.value) &&
  (match prev.getLast? with | none => true | some p => decide (p.value<v.value)) &&
  (if v.value=2 then prev.isEmpty && v.factors.isEmpty
   else decide (v.value%2=1) && !v.factors.isEmpty &&
     strictlyIncreasing (v.factors.map Factor.child) &&
     v.factors.all (fun f => decide (f.child<prev.length ∧
       0<f.exponent ∧ f.exponent≤v.value.log2+1)))

def NodeProof (prev : List Node) (v : Node) : Prop :=
  nodeShape prev v=true ∧
    ((v.value=2 ∧ v.factors=[]) ∨
    ∃ fs, resolveFactors prev v.factors=some fs ∧ 2≤v.value ∧
      factorProduct fs ∣ v.value-1 ∧ v.value<factorProduct fs^2 ∧ FactorsProof v.value fs)

theorem nodePrime {prev : List Node} {v : Node} (h : NodeProof prev v) : v.value.Prime := by
  rcases h.2 with ⟨h,_⟩ | ⟨fs,_,hn,hd,hF,hf⟩
  · rw [h]; exact Nat.prime_two
  · exact multiPocklington v.value fs hn hd hF hf

inductive GraphProof : List Node → List Node → Prop
  | nil (prev : List Node) : GraphProof prev []
  | cons {prev : List Node} {v : Node} {vs : List Node} :
    NodeProof prev v → GraphProof (prev++[v]) vs → GraphProof prev (v::vs)

theorem graphPrime {prev vs : List Node} (h : GraphProof prev vs) :
    ∀ v ∈ vs, v.value.Prime := by
  induction h with
  | nil => simp
  | cons hv ht ih =>
    intro v hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact nodePrime hv
    · exact ih v hm

def bit (c : Cell) : Bool := c.decision.kind==1
def bits (cs : List Cell) : List Bool := cs.map bit

def CellProof (c : Cell) : Prop :=
  GraphProof [] c.graph ∧
    ((c.decision.kind=1 ∧ ∃ v, c.graph[c.decision.payload]?=some v ∧ v.value=c.decision.candidate) ∨
    (c.decision.kind=2 ∧ 2≤c.decision.payload ∧ c.decision.payload<c.decision.candidate ∧
      c.decision.payload ∣ c.decision.candidate) ∨
    (c.decision.kind=3 ∧ ∃ d s, 3≤c.decision.candidate ∧ c.decision.candidate%2=1 ∧ 1<c.decision.payload ∧
      c.decision.payload<c.decision.candidate ∧ c.decision.candidate-1=d*2^s ∧
      (powModTR c.decision.payload d c.decision.candidate).beq 1=false ∧
      ∀ j<s, (powModTR c.decision.payload (d*2^j) c.decision.candidate).beq
        (c.decision.candidate-1)=false))

theorem cellSound {c : Cell} (h : CellProof c) :
    bit c=true ↔ c.decision.candidate.Prime := by
  obtain ⟨hg,h⟩ := h
  rcases h with ⟨hk,v,hr,hv⟩ | ⟨hk,hd,hlt,hdvd⟩ | ⟨hk,d,s,hn,hodd,ha,han,hdecomp,h0,hneg⟩
  · have hp := graphPrime hg v (List.mem_of_getElem? hr)
    simp [bit,hk,← hv,hp]
  · have hp := Nat.not_prime_of_dvd_of_lt hdvd hd hlt
    simp [bit,hk,hp]
  · have hp := strongReject _ _ d s hn ha han hdecomp h0 hneg
    simp [bit,hk,hp]

-- Proof construction follows the same original first and next addresses,
-- not a list of caller-supplied primality Booleans.
inductive WireTrace (sc : Scope) : List Cell → Nat → Prop
  | empty : WireTrace sc [] sc.lo
  | first (c : Cell) : c.decision.candidate=Dashi.GRHJournalEuclideanExact.first sc.q sc.a sc.lo →
    CellProof c → WireTrace sc [c] c.decision.candidate
  | step {cs : List Cell} {cur : Nat} (c : Cell) : cs≠[] →
    WireTrace sc cs cur → c.decision.candidate=cur+sc.q →
    CellProof c → WireTrace sc (cs++[c]) c.decision.candidate

theorem wireTrace_frame {sc : Scope} {cs : List Cell} {cur : Nat}
    (h : WireTrace sc cs cur) : FrameTrace sc.q sc.a sc.lo (bits cs) cur := by
  induction h with
  | empty => exact FrameTrace.empty
  | first c he hc =>
    have hp := cellSound hc
    rw [he] at hp ⊢
    exact FrameTrace.first (bit c) hp
  | @step cs cur c hn ht he hc ih =>
    have hp := cellSound hc
    rw [he] at hp ⊢
    have hb : bits cs ≠ [] := by
      cases cs <;> simp_all [bits]
    simpa only [bits,List.map_append,List.map_cons,List.map_nil] using
      (FrameTrace.step (bit c) hb ih hp)

-- A concrete receiver emits this statement on literal original bytes,
-- proving the decoder equality and all actual wire evidence separately.
-- This does not yet prove general Rust/C implementation refinement.
theorem byte_exhausted_count (sc : Scope) (raw : Bytes) (packet : Packet) (cur : Nat)
    (hd : decodeWire sc raw=some packet) (hq : 0<sc.q)
    (hg : GraphProof [] packet.rootGraph) (ht : WireTrace sc packet.cells cur)
    (hc : cur≤sc.hi) (he : sc.hi<nextAddress sc.q sc.a sc.lo (bits packet.cells)) :
    decodeWire sc raw=some packet ∧ GraphProof [] packet.rootGraph ∧
      publicCount sc.q sc.a sc.hi-publicCount sc.q sc.a sc.lo=hits (bits packet.cells) :=
  ⟨hd,hg,frameTrace_exhausted hq (wireTrace_frame ht) hc he⟩

-- An unrestricted wire trace determines every residue bin, including
-- nonunits. No extra primality search or per-residue proof input.
open Dashi.GRHJournalReceiptExact

def binBit (q a : Nat) (c : Cell) : Bool :=
  bit c && decide (c.decision.candidate%q=a%q)

def wireBin (q a : Nat) (cs : List Cell) : Nat :=
  hits (cs.map (binBit q a))

theorem wireBin_snoc (q a : Nat) (cs : List Cell) (c : Cell) :
    wireBin q a (cs++[c])=wireBin q a cs+(if binBit q a c then 1 else 0) := by
  simp only [wireBin,List.map_append,List.map_cons,List.map_nil,hits_snoc]

theorem binBit_sound (q a : Nat) {c : Cell} (hc : CellProof c) :
    binBit q a c=true ↔
      c.decision.candidate.Prime ∧ c.decision.candidate%q=a%q := by
  simp [binBit,cellSound hc]

-- Reuse the original sparse Prefix constructor. A prime in a different
-- residue is a miss for this consumer, not a claim of compositeness.
theorem binPrefix_cell {q a lo cur k : Nat} {c : Cell}
    (hp : Prefix q a lo cur k) (hc : CellProof c)
    (hpos : 0<c.decision.candidate)
    (hle : cur≤c.decision.candidate-1)
    (hg : NoHit q a cur (c.decision.candidate-1)) :
    Prefix q a lo c.decision.candidate (k+if binBit q a c then 1 else 0) := by
  have hn : c.decision.candidate-1+1=c.decision.candidate := by omega
  have hs := binBit_sound q a hc
  by_cases hb : binBit q a c=true
  · have h := hs.mp hb
    have H := Prefix.hit (n:=c.decision.candidate-1) hp hle hg
      (by simpa only [hn] using h.1) (by simpa only [hn] using h.2)
    simpa only [hb,if_true,hn] using H
  · have hfalse : binBit q a c=false := by
      cases h : binBit q a c <;> simp_all
    have H := Prefix.miss (n:=c.decision.candidate-1) hp hle hg
      (fun h => hb (hs.mpr (by simpa only [hn] using h)))
    simpa only [hfalse,Bool.false_eq_true,if_false,add_zero,hn] using H

theorem wireTrace_bin_prefix {sc : Scope} {cs : List Cell} {cur : Nat}
    (hq : sc.q=1) (ht : WireTrace sc cs cur) (q a : Nat) :
    Prefix q a sc.lo cur (wireBin q a cs) := by
  induction ht with
  | empty => exact Prefix.empty
  | first c he hc =>
    have hn : c.decision.candidate=start sc.lo := by
      rw [he,hq]
      simp [Dashi.GRHJournalEuclideanExact.first,offset]
    have hpos : 0<c.decision.candidate := by rw [hn]; unfold start; omega
    have hle : sc.lo≤c.decision.candidate-1 := by rw [hn]; unfold start; omega
    have hg : NoHit q a sc.lo (c.decision.candidate-1) := by
      rintro ⟨p,hp1,hp2,hp3,_⟩
      rw [hn] at hp2
      have h := hp3.two_le
      unfold start at hp2
      omega
    have H := binPrefix_cell (Prefix.empty (q:=q) (a:=a) (lo:=sc.lo)) hc hpos hle hg
    simpa [wireBin,hits] using H
  | @step cs cur c hne htr he hc ih =>
    have hn : c.decision.candidate=cur+1 := by simpa [hq] using he
    have hg : NoHit q a cur (c.decision.candidate-1) := by
      rintro ⟨p,hp1,hp2,_,_⟩
      omega
    rw [wireBin_snoc]
    exact binPrefix_cell ih hc (by omega) (by omega) hg

theorem wireTrace_empty_cursor {sc : Scope} {cs : List Cell} {cur : Nat}
    (ht : WireTrace sc cs cur) : cs=[] → cur=sc.lo := by
  induction ht with
  | empty => intro _; rfl
  | first c he hc => simp
  | step c hne htr he hc ih => simp

theorem wireTrace_bin_exact {sc : Scope} {cs : List Cell} {cur : Nat}
    (hq : sc.q=1) (ht : WireTrace sc cs cur)
    (hc : cur≤sc.hi) (he : sc.hi<nextAddress sc.q sc.a sc.lo (bits cs))
    (q a : Nat) :
    publicCount q a sc.hi-publicCount q a sc.lo=wireBin q a cs := by
  have hp := wireTrace_bin_prefix hq ht q a
  apply exhausted_exact hp hc
  by_cases hn : cs=[]
  · subst cs
    have hcur : cur=sc.lo := wireTrace_empty_cursor ht rfl
    have hend : sc.hi<start sc.lo := by
      simpa [nextAddress,bits,hq,Dashi.GRHJournalEuclideanExact.first,offset] using he
    rintro ⟨p,hp1,hp2,hp3,_⟩
    have h := hp3.two_le
    unfold start at hend
    omega
  · have hb : bits cs≠[] := by
      cases cs <;> simp_all [bits]
    have H := frameTrace_next (wireTrace_frame ht) hb
    rw [hq] at H he
    rintro ⟨p,hp1,hp2,_,_⟩
    omega

-- Concrete byte equality and all exact bins, on the same carrier used by
-- the Rust Histogram. The theorem takes the actual proved wire trace;
-- no assertion that the external Rust decoder itself is verified.
theorem byte_exhausted_histogram (sc : Scope) (raw : Bytes) (packet : Packet)
    (cur Q : Nat) (hd : decodeWire sc raw=some packet) (hq : sc.q=1)
    (hg : GraphProof [] packet.rootGraph) (ht : WireTrace sc packet.cells cur)
    (hc : cur≤sc.hi) (he : sc.hi<nextAddress sc.q sc.a sc.lo (bits packet.cells)) :
    decodeWire sc raw=some packet ∧ GraphProof [] packet.rootGraph ∧
      ∀ a : Fin Q, publicCount Q a.val sc.hi-publicCount Q a.val sc.lo=
        wireBin Q a.val packet.cells :=
  ⟨hd,hg,fun a => wireTrace_bin_exact hq ht hc he Q a.val⟩

theorem byte_histogram_character (sc : Scope) (raw : Bytes) (packet : Packet)
    (cur Q : Nat) {R : Type*} [Semiring R] (weight : Fin Q → R)
    (hd : decodeWire sc raw=some packet) (hq : sc.q=1)
    (hg : GraphProof [] packet.rootGraph) (ht : WireTrace sc packet.cells cur)
    (hc : cur≤sc.hi) (he : sc.hi<nextAddress sc.q sc.a sc.lo (bits packet.cells)) :
    fixedMode weight (fun a => publicCount Q a.val sc.hi-publicCount Q a.val sc.lo)=
      fixedMode weight (fun a => wireBin Q a.val packet.cells) := by
  apply congrArg (fixedMode weight)
  funext a
  exact (byte_exhausted_histogram sc raw packet cur Q hd hq hg ht hc he).2.2 a

-- Divisor rechart on the retained INTEGER census, not on modular
-- coefficients. The original binBit includes nonunits and zero.
def cellHistogram (Q : Nat) (c : Cell) : Fin Q → Nat :=
  fun i => if binBit Q i.val c then 1 else 0

theorem wireBin_cons (Q : Nat) (c : Cell) (cs : List Cell) :
    (fun i : Fin Q => wireBin Q i.val (c::cs)) =
      histAdd (cellHistogram Q c) (fun i => wireBin Q i.val cs) := by
  rfl

theorem coarse_cellHistogram {Q q : Nat} (hQ : 0<Q) (hd : q∣Q)
    (c : Cell) (a : Fin q) :
    coarseBin (cellHistogram Q c) a=cellHistogram q c a := by
  classical
  let i0 : Fin Q := ⟨c.decision.candidate%Q,Nat.mod_lt _ hQ⟩
  have hmod : i0.val%q=c.decision.candidate%q := Nat.mod_mod_of_dvd _ hd
  unfold coarseBin
  rw [Finset.sum_eq_single i0]
  · cases hb : bit c <;> by_cases hr : c.decision.candidate%q=a.val <;>
      simp [cellHistogram,binBit,i0,Nat.mod_mod_of_dvd _ hd,Nat.mod_eq_of_lt a.isLt,hb,hr]
  · intro i _ hi
    have hn : c.decision.candidate%Q≠i.val := by
      intro h
      apply hi
      apply Fin.ext
      exact h.symm
    simp [cellHistogram,binBit,Nat.mod_eq_of_lt i.isLt,hn]
  · simp

theorem wireBin_divisor_rechart {Q q : Nat} (hQ : 0<Q) (hd : q∣Q)
    (cs : List Cell) (a : Fin q) :
    coarseBin (fun i : Fin Q => wireBin Q i.val cs) a=wireBin q a.val cs := by
  induction cs with
  | nil => simp [coarseBin,wireBin,hits]
  | cons c cs ih =>
    rw [wireBin_cons,coarseBin_add,coarse_cellHistogram hQ hd,ih] <;> rfl

-- Nested divisor charts retain the identical source trace. This is
-- not an inverse to the many-to-one histogram projection.
theorem wireBin_divisor_nested {Q d q : Nat} (hQ : 0<Q)
    (hd0 : 0<d) (hd : d∣Q) (hq : q∣d) (cs : List Cell) (a : Fin q) :
    coarseBin (fun j : Fin d => coarseBin (fun i : Fin Q => wireBin Q i.val cs) j) a =
      coarseBin (fun i : Fin Q => wireBin Q i.val cs) a := by
  have H : (fun j : Fin d => coarseBin (fun i : Fin Q => wireBin Q i.val cs) j) =
      (fun j : Fin d => wireBin d j.val cs) :=
    funext (wireBin_divisor_rechart hQ hd cs)
  rw [H,wireBin_divisor_rechart hd0 hq,wireBin_divisor_rechart hQ (dvd_trans hq hd)]

-- Native coarsening is correct for the SAME decoded/exhausted trace,
-- including primes which move from a fine nonunit to a coarse unit.
theorem byte_divisor_rechart (sc : Scope) (raw : Bytes) (packet : Packet)
    (cur Q q : Nat) (hQ : 0<Q) (hd : q∣Q)
    (hdecode : decodeWire sc raw=some packet) (hq : sc.q=1)
    (hg : GraphProof [] packet.rootGraph) (ht : WireTrace sc packet.cells cur)
    (hc : cur≤sc.hi) (he : sc.hi<nextAddress sc.q sc.a sc.lo (bits packet.cells)) :
    ∀ a : Fin q,
      coarseBin (fun i : Fin Q => publicCount Q i.val sc.hi-publicCount Q i.val sc.lo) a =
        publicCount q a.val sc.hi-publicCount q a.val sc.lo := by
  intro a
  have H := byte_exhausted_histogram sc raw packet cur Q hdecode hq hg ht hc he
  have hfun : (fun i : Fin Q => publicCount Q i.val sc.hi-publicCount Q i.val sc.lo) =
      (fun i : Fin Q => wireBin Q i.val packet.cells) := funext H.2.2
  rw [hfun,wireBin_divisor_rechart hQ hd]
  exact (wireTrace_bin_exact hq ht hc he q a.val).symm

-- A scalar in the old field does not descend to the new-field readout,
-- even when integer mass is known and less than both field primes.
-- Three coordinates of a cyclic order-three character, roots 2 and 3.
def oldWeight (i : Fin 3) : ZMod 7 := 2^i.val
def newWeight (i : Fin 3) : ZMod 13 := 3^i.val
def collisionA : Fin 3 → Nat := ![0,3,0]
def collisionB : Fin 3 → Nat := ![2,0,1]

theorem field_rechart_nonDescent :
    ¬ ∃ f : ZMod 7 → ZMod 13, ∀ H : Fin 3 → Nat, histMass H=3 →
      f (fixedMode oldWeight H)=fixedMode newWeight H := by
  rintro ⟨f,hf⟩
  have ha := hf collisionA (by decide)
  have hb := hf collisionB (by decide)
  have he : fixedMode oldWeight collisionA=fixedMode oldWeight collisionB := by decide
  have hn : fixedMode newWeight collisionA≠fixedMode newWeight collisionB := by decide
  exact hn (ha.symm.trans ((congrArg f he).trans hb))

-- Selected order-three character. Reuse the pleccative chart
-- T(p+n*w+t*w^2)=(p-n,p-t), PR #1590 at 50fbcea2:
-- PleccativeTrialecticDivisionExact.synthesisChart/conjugateSwaps.
-- Classical Eisenstein arithmetic, not a new field or analytic zeta.
def cubicU (p n : ℤ) : ℤ := p-n
def cubicV (p t : ℤ) : ℤ := p-t

theorem cubic_recover_three (p n t : ℤ) :
    (p+n+t)+cubicU p n+cubicV p t=3*p ∧
    (p+n+t)+cubicV p t-2*cubicU p n=3*n ∧
    (p+n+t)+cubicU p n-2*cubicV p t=3*t := by
  unfold cubicU cubicV
  constructor
  · ring
  constructor <;> ring

theorem cubic_mass_coordinates_injective (p n t P N T : ℤ)
    (hm : p+n+t=P+N+T)
    (hu : cubicU p n=cubicU P N)
    (hv : cubicV p t=cubicV P T) :
    p=P ∧ n=N ∧ t=T := by
  unfold cubicU at hu
  unfold cubicV at hv
  omega

theorem cubic_coordinate_add (p n t P N T : ℤ) :
    cubicU (p+P) (n+N)=cubicU p n+cubicU P N ∧
    cubicV (p+P) (t+T)=cubicV p t+cubicV P T := by
  unfold cubicU cubicV
  constructor <;> ring

theorem cubic_conjugate_coordinates (p n t : ℤ) :
    (cubicU p t,cubicV p n)=(cubicV p t,cubicU p n) := rfl

-- Difference coordinates alone forget the diagonal augmentation.
theorem cubic_diagonal_nonDescent :
    ¬ ∃ f : ℤ → ℤ → ℤ, ∀ p n t : ℤ,
      f (cubicU p n) (cubicV p t)=p+n+t := by
  rintro ⟨f,h⟩
  have h0 := h 0 0 0
  have h1 := h 1 1 1
  norm_num [cubicU,cubicV] at h0 h1
  omega

-- Field-independent signed coordinates evaluated at the target root.
-- The root relation must come from the target chart's certificate.
theorem cubic_eisenstein_readout {R : Type*} [CommRing R]
    (p n t z : R) (hz : 1+z+z*z=0) :
    p+n*z+t*(z*z)=(p-t)+((p-t)-(p-n))*z := by
  linear_combination t * hz

-- Literal residue partition; 3 is the nonunit sideband. The actual CRT
-- exponent-to-label validation remains the native chart obligation.
def cubicBucket {Q : Nat} (label : Fin Q → Fin 4)
    (H : Fin Q → Nat) (j : Fin 4) : Nat :=
  ∑ i : Fin Q, if label i=j then H i else 0

def cubicWeight {R : Type*} [Semiring R] (z : R) (j : Fin 4) : R :=
  if j=0 then 1 else if j=1 then z else if j=2 then z*z else 0

theorem cubicBucket_add {Q : Nat} (label : Fin Q → Fin 4)
    (A B : Fin Q → Nat) (j : Fin 4) :
    cubicBucket label (histAdd A B) j=cubicBucket label A j+cubicBucket label B j := by
  unfold cubicBucket histAdd
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : label i=j <;> simp [h]

theorem cubic_partition_readout {Q : Nat} {R : Type*} [Semiring R]
    (label : Fin Q → Fin 4) (H : Fin Q → Nat) (z : R) :
    fixedMode (fun i => cubicWeight z (label i)) H =
      (cubicBucket label H 0 : R)+(cubicBucket label H 1 : R)*z+
        (cubicBucket label H 2 : R)*(z*z) := by
  unfold fixedMode cubicBucket
  push_cast
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  generalize he : label i = j
  fin_cases j <;> simp [cubicWeight]

-- Bind the four-fibre readout to the original literal wire census.
-- No separate per-phase primality search; no generic chart correctness
-- inferred just from this finite partition lemma.
theorem byte_cubic_readout (sc : Scope) (raw : Bytes) (packet : Packet)
    (cur Q : Nat) {R : Type*} [Semiring R] (label : Fin Q → Fin 4) (z : R)
    (hd : decodeWire sc raw=some packet) (hq : sc.q=1)
    (hg : GraphProof [] packet.rootGraph) (ht : WireTrace sc packet.cells cur)
    (hc : cur≤sc.hi) (he : sc.hi<nextAddress sc.q sc.a sc.lo (bits packet.cells)) :
    fixedMode (fun i => cubicWeight z (label i))
        (fun i => publicCount Q i.val sc.hi-publicCount Q i.val sc.lo) =
      (cubicBucket label (fun i => wireBin Q i.val packet.cells) 0 : R)+
      (cubicBucket label (fun i => wireBin Q i.val packet.cells) 1 : R)*z+
      (cubicBucket label (fun i => wireBin Q i.val packet.cells) 2 : R)*(z*z) := by
  rw [byte_histogram_character sc raw packet cur Q
    (fun i => cubicWeight z (label i)) hd hq hg ht hc he]
  exact cubic_partition_readout label (fun i => wireBin Q i.val packet.cells) z

-- Joint C3 x C3: four projective directions of the dual.
-- Point i has row-major coordinates (i/3,i%3). This is the
-- nine-fibre census, not an identification with the ordered word.
def jointPhase (l : Fin 4) (i : Fin 9) : Fin 3 :=
  ⟨(if l.val=0 then i.val/3 else if l.val=1 then i.val%3
    else if l.val=2 then i.val/3+i.val%3 else i.val/3+2*(i.val%3))%3,
    Nat.mod_lt _ (by decide)⟩

def jointLine {R : Type*} [AddCommMonoid R]
    (H : Fin 9 → R) (l : Fin 4) (j : Fin 3) : R :=
  ∑ i : Fin 9, if jointPhase l i=j then H i else 0

def jointU {R : Type*} [AddCommGroup R] (H : Fin 9 → R) (l : Fin 4) : R :=
  jointLine H l 0-jointLine H l 1

def jointV {R : Type*} [AddCommGroup R] (H : Fin 9 → R) (l : Fin 4) : R :=
  jointLine H l 0-jointLine H l 2

-- Every distinct pair of points belongs to exactly one of the
-- four equal-phase relations. Each point belongs to all four.
theorem joint_line_incidence (x y : Fin 9) :
    (∑ l : Fin 4, if jointPhase l x=jointPhase l y then (1:ℕ) else 0)
      = if x=y then 4 else 1 := by
  fin_cases x <;> fin_cases y <;> decide

theorem joint_line_reconstruction (H : Fin 9 → ℤ) (x : Fin 9) :
    (∑ l : Fin 4, jointLine H l (jointPhase l x)) =
      3*H x+(∑ i : Fin 9,H i) := by
  fin_cases x <;>
    simp [jointLine,jointPhase,Fin.sum_univ_succ] <;> ring

theorem joint_line_mass (H : Fin 9 → ℤ) (l : Fin 4) :
    jointLine H l 0+jointLine H l 1+jointLine H l 2=∑ i : Fin 9,H i := by
  fin_cases l <;> simp [jointLine,jointPhase,Fin.sum_univ_succ] <;> ring

theorem joint_four_blocks_injective (H K : Fin 9 → ℤ)
    (hm : (∑ i,H i)=(∑ i,K i))
    (hu : ∀ l, jointU H l=jointU K l)
    (hv : ∀ l, jointV H l=jointV K l) : H=K := by
  have hl : ∀ l : Fin 4, ∀ j : Fin 3, jointLine H l j=jointLine K l j := by
    intro l j
    have hmass : jointLine H l 0+jointLine H l 1+jointLine H l 2 =
        jointLine K l 0+jointLine K l 1+jointLine K l 2 :=
      (joint_line_mass H l).trans (hm.trans (joint_line_mass K l).symm)
    have hh := cubic_mass_coordinates_injective
      (jointLine H l 0) (jointLine H l 1) (jointLine H l 2)
      (jointLine K l 0) (jointLine K l 1) (jointLine K l 2)
      hmass (hu l) (hv l)
    fin_cases j
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2
  funext x
  have hs : (∑ l : Fin 4,jointLine H l (jointPhase l x)) =
      (∑ l : Fin 4,jointLine K l (jointPhase l x)) :=
    Finset.sum_congr rfl (fun l _ => hl l (jointPhase l x))
  rw [joint_line_reconstruction,joint_line_reconstruction,hm] at hs
  omega

-- For a mass-zero mod 3 source, the four coefficient residues
-- satisfy the tetracode equations. If F=a+b*w is divisible by
-- lambda=1-w, F/lambda=c+d*w, then c+d=a. Here a=jointV.
theorem joint_tetracode (H : Fin 9 → ZMod 3)
    (hm : (∑ i,H i)=0) :
    jointV H 2=jointV H 0+jointV H 1 ∧
    jointV H 3=jointV H 0+2*jointV H 1 := by
  simp [Fin.sum_univ_succ] at hm
  constructor
  · simp [jointV,jointLine,jointPhase,Fin.sum_univ_succ]
    linear_combination -hm
  · simp [jointV,jointLine,jointPhase,Fin.sum_univ_succ]
    linear_combination -2*hm

-- Literal coefficient-chart matrices from original
-- T5E8DirectionalLatticeExact (50fbcea2, blob b998f387).
-- The donor is not on the specialist branch; these equations
-- are the cross-kernel coordinate comparison, not a metric proof.
def jointE8Decode (x : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![x 0-x 1-x 3,-x 1+x 2-2*x 3-x 5+x 7,
    -2*x 1-2*x 3+x 4-2*x 5+x 7,-x 1-2*x 3-x 5+x 6,
    -x 1-x 3-x 5,-x 1-x 3,-x 3,-x 1-x 3-x 5+x 7]

def jointE8Encode (x : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![x 0-x 5,-x 5+x 6,x 1-x 6-x 7,-x 6,x 2-x 4-x 7,
    -x 4+x 5,x 3-x 4-x 6,-x 4+x 7]

theorem jointE8_chart_roundtrip (x : Fin 8 → ℤ) :
    jointE8Encode (jointE8Decode x)=x := by
  funext i
  fin_cases i <;> simp [jointE8Encode,jointE8Decode] <;> ring

theorem jointE8_chart_reverse (x : Fin 8 → ℤ) :
    jointE8Decode (jointE8Encode x)=x := by
  funext i
  fin_cases i <;> simp [jointE8Encode,jointE8Decode] <;> ring

-- Exact Parseval on the four conjugate Eisenstein pairs. No
-- arbitrary identification of this induced metric with the original
-- E8 donor's coordinate metric.
theorem joint_parseval_integer (H : Fin 9 → ℤ) :
    2*(∑ l : Fin 4, (jointU H l)^2-jointU H l*jointV H l+(jointV H l)^2) =
      9*(∑ i : Fin 9,(H i)^2)-(∑ i : Fin 9,H i)^2 := by
  simp [jointU,jointV,jointLine,jointPhase,Fin.sum_univ_succ] <;> ring

-- The two coordinates of F/(1-w) are b0-M/3 and M/3-b2
-- when M=3*m. Both equations are integral, and their sum is v.
theorem joint_ramified_block (H : Fin 9 → ℤ) (l : Fin 4) (m : ℤ)
    (hm : (∑ i : Fin 9,H i)=3*m) :
    jointV H l+jointU H l=3*(jointLine H l 0-m) ∧
    2*jointV H l-jointU H l=3*(m-jointLine H l 2) ∧
    (jointLine H l 0-m)+(m-jointLine H l 2)=jointV H l := by
  have h := (joint_line_mass H l).trans hm
  unfold jointV jointU
  constructor
  · omega
  constructor <;> omega

-- Original root-frame repair. P is selected from the original root
-- orbit; C3=3P D^-1, K=3P D^-2. Exact integer certificates for
-- the rational metric and phase crosswalk; not inferred from rank.
-- Donor pins b998f387, 2990316f, 1d70c08b at 50fbcea2.
def jMatMul {m n k : Nat} (A : Fin m → Fin n → ℤ) (B : Fin n → Fin k → ℤ)
    (i : Fin m) (j : Fin k) : ℤ := ∑ t : Fin n,A i t*B t j

def jTranspose {m n : Nat} (A : Fin m → Fin n → ℤ) (i : Fin n) (j : Fin m) := A j i

def metricFrame : Fin 8 → Fin 8 → ℤ := ![![-2,0,1,0,-1,0,0,0],
  ![-4,0,2,-1,-1,0,-1,0],
  ![-6,1,4,-2,-1,0,-1,0],
  ![-5,1,3,-2,-1,0,-1,1],
  ![-4,1,2,-2,-1,0,0,0],
  ![-3,1,1,-1,-1,1,0,0],
  ![-2,1,0,0,0,0,0,0],
  ![-3,1,2,-1,-1,0,-1,0]]

def metricK : Fin 8 → Fin 8 → ℤ := ![![-2,2,1,-1,-1,1,0,0],
  ![-4,4,1,-2,-1,1,-1,1],
  ![-5,6,2,-4,-1,1,-1,1],
  ![-4,5,1,-3,-1,1,0,1],
  ![-3,4,0,-2,-1,1,0,0],
  ![-2,3,0,-1,0,1,0,0],
  ![-1,2,0,0,0,0,0,0],
  ![-2,3,1,-2,-1,1,-1,1]]

def metricC3 : Fin 8 → Fin 8 → ℤ := ![![-4,2,2,-1,-2,1,0,0],
  ![-8,4,3,-3,-2,1,-2,1],
  ![-11,7,6,-6,-2,1,-2,1],
  ![-9,6,4,-5,-2,1,-1,2],
  ![-7,5,2,-4,-2,1,0,0],
  ![-5,4,1,-2,-1,2,0,0],
  ![-3,3,0,0,0,0,0,0],
  ![-5,4,3,-3,-2,1,-2,1]]

def metricCinv : Fin 8 → Fin 8 → ℤ := ![![0,-1,0,0,0,0,0,1],
  ![0,-1,0,0,0,0,1,1],
  ![1,-1,1,0,-1,0,0,0],
  ![1,0,0,0,-1,0,1,0],
  ![-1,0,1,0,-1,1,0,-1],
  ![0,0,0,0,-1,2,-1,0],
  ![1,-1,0,1,0,0,0,-1],
  ![0,0,-1,2,-1,0,0,0]]

def originalPhase : Fin 8 → Fin 8 → ℤ := ![![-1,-1,0,0,0,1,0,1],
  ![-1,-2,-1,1,0,1,1,2],
  ![-2,-2,-2,1,1,1,1,3],
  ![-1,-2,-1,0,1,1,1,2],
  ![-1,-1,-1,0,0,1,1,2],
  ![-1,-1,0,0,0,0,1,1],
  ![0,-1,0,0,0,0,0,1],
  ![-1,-1,-1,1,0,1,0,1]]

def originalGram : Fin 8 → Fin 8 → ℤ := ![![2,-1,0,0,0,0,0,0],
  ![-1,2,-1,0,0,0,0,0],
  ![0,-1,2,-1,0,0,0,-1],
  ![0,0,-1,2,-1,0,0,0],
  ![0,0,0,-1,2,-1,0,0],
  ![0,0,0,0,-1,2,-1,0],
  ![0,0,0,0,0,-1,2,0],
  ![0,0,-1,0,0,0,0,2]]

def blockGram : Fin 8 → Fin 8 → ℤ := ![![2,-1,0,0,0,0,0,0],
  ![-1,2,0,0,0,0,0,0],
  ![0,0,2,-1,0,0,0,0],
  ![0,0,-1,2,0,0,0,0],
  ![0,0,0,0,2,-1,0,0],
  ![0,0,0,0,-1,2,0,0],
  ![0,0,0,0,0,0,2,-1],
  ![0,0,0,0,0,0,-1,2]]

def blockPhase : Fin 8 → Fin 8 → ℤ := ![![0,-1,0,0,0,0,0,0],
  ![1,-1,0,0,0,0,0,0],
  ![0,0,0,-1,0,0,0,0],
  ![0,0,1,-1,0,0,0,0],
  ![0,0,0,0,0,-1,0,0],
  ![0,0,0,0,1,-1,0,0],
  ![0,0,0,0,0,0,0,-1],
  ![0,0,0,0,0,0,1,-1]]

def originalA : Fin 8 → Fin 8 → ℤ := ![![1,0,0,0,0,0,0,0],
  ![1,0,0,1,0,0,0,-1],
  ![1,0,-1,2,0,0,0,0],
  ![1,0,-1,1,1,0,0,0],
  ![1,0,-1,1,0,1,0,0],
  ![0,0,0,0,0,1,0,0],
  ![0,0,0,0,0,0,1,0],
  ![1,-1,0,1,0,0,0,0]]

def originalB : Fin 8 → Fin 8 → ℤ := ![![-1,1,0,0,0,0,0,0],
  ![-1,0,1,0,0,0,0,0],
  ![-1,0,0,1,0,0,0,1],
  ![-1,0,0,0,1,0,0,1],
  ![-1,0,0,0,0,1,0,1],
  ![-1,0,0,0,0,0,1,1],
  ![-1,0,0,0,0,0,0,1],
  ![-1,0,0,1,0,0,0,0]]

def originalN : Fin 8 → Fin 8 → ℤ := ![![0,0,-1,1,0,0,0,1],
  ![0,-1,0,1,0,0,0,1],
  ![-1,0,0,1,0,0,0,1],
  ![0,0,0,1,0,0,0,0],
  ![0,0,0,1,0,0,-1,0],
  ![0,0,0,1,0,-1,0,0],
  ![0,0,0,1,-1,0,0,0],
  ![0,0,0,0,0,0,0,1]]

def originalActor (a : Fin 3) : Fin 8 → Fin 8 → ℤ :=
  if a=0 then originalA else if a=1 then originalB else originalN

def jointNormalizerNum : Fin 3 → Fin 9 → Fin 9 → ℤ :=
  ![![![-2,4,7,1,-2,1,1,1,-2],
  ![7,4,-2,1,-2,1,1,1,-2],
  ![4,1,4,-2,4,-2,-2,-2,4],
  ![1,-2,1,4,1,4,4,-5,1],
  ![-2,4,-2,1,7,1,1,1,-2],
  ![1,-2,1,4,1,4,-5,4,1],
  ![1,-2,1,4,1,-5,4,4,1],
  ![1,-2,1,-5,1,4,4,4,1],
  ![-2,4,-2,1,-2,1,1,1,7]],
![![-2,4,4,1,4,-5,1,1,1],
  ![4,1,1,-2,1,1,-2,7,-2],
  ![4,1,1,-2,1,1,-2,-2,7],
  ![-2,-5,4,1,4,4,1,1,1],
  ![-2,4,4,1,-5,4,1,1,1],
  ![4,1,1,7,1,1,-2,-2,-2],
  ![1,-2,-2,4,-2,-2,4,4,4],
  ![4,1,1,-2,1,1,7,-2,-2],
  ![-2,4,-5,1,4,4,1,1,1]],
![![-2,1,1,-2,4,1,1,7,-2],
  ![1,4,4,1,-2,-5,4,1,1],
  ![1,4,-5,1,-2,4,4,1,1],
  ![-2,1,1,7,4,1,1,-2,-2],
  ![4,-2,-2,4,1,-2,-2,4,4],
  ![1,-5,4,1,-2,4,4,1,1],
  ![1,4,4,1,-2,4,-5,1,1],
  ![7,1,1,-2,4,1,1,-2,-2],
  ![-2,1,1,-2,4,1,1,-2,7]]]

def jointCoeffMatrix (i : Fin 8) (j : Fin 9) : ℤ :=
  (if (jointPhase ⟨i.val/2,by omega⟩ j).val=i.val%2 then 1 else 0) -
  (if (jointPhase ⟨i.val/2,by omega⟩ j).val=2 then 1 else 0)

theorem original_frame_gram : ∀ i j,
    jMatMul (jMatMul (jTranspose metricFrame) originalGram) metricFrame i j=blockGram i j := by decide

theorem original_frame_phase : ∀ i j,
    jMatMul originalPhase metricFrame i j=jMatMul metricFrame blockPhase i j := by decide

theorem original_metric_crosswalk : ∀ i j,
    jMatMul (jMatMul (jTranspose metricC3) originalGram) metricC3 i j=3*blockGram i j := by decide

theorem original_metric_inverse : ∀ i j,
    jMatMul metricC3 metricCinv i j=(if i=j then 3 else 0) ∧
    jMatMul metricCinv metricC3 i j=(if i=j then 3 else 0) := by decide

theorem original_metric_K : ∀ i j,
    jMatMul (jMatMul (jTranspose metricK) originalGram) metricK i j=blockGram i j := by decide

theorem original_actor_metric : ∀ a i j,
    jMatMul (jMatMul (jTranspose (originalActor a)) originalGram) (originalActor a) i j=originalGram i j := by decide

-- Exact signed population transport, numerator denominator 9.
-- K maps the residual to three times the actual lattice point.
theorem joint_normalizer_intertwines : ∀ a i j,
    jMatMul (jMatMul metricK jointCoeffMatrix) (jointNormalizerNum a) i j =
    9*jMatMul (jMatMul (originalActor a) metricK) jointCoeffMatrix i j := by decide

theorem joint_normalizer_orthogonal : ∀ a i j,
    jMatMul (jTranspose (jointNormalizerNum a)) (jointNormalizerNum a) i j =
      (if i=j then 81 else 0) := by decide

theorem joint_normalizer_mass : ∀ a j, (∑ i : Fin 9,jointNormalizerNum a i j)=9 := by decide

-- All three actual generators send the first mass-three impulse
-- to a negative fractional population. This is NOT a census rechart.
theorem joint_normalizer_not_census : ∀ a : Fin 3,
    jointNormalizerNum a 0 0<0 ∧ (3*jointNormalizerNum a 0 0)%9≠0 := by decide



-- All-augmentation scaled metric crosswalk. z=3*original metric root.
-- Retaining M is essential. This is not prime source admission.
def scaledA : Fin 8 → Fin 9 → ℤ := ![![-2,-2,-2,4,1,1,1,-2,1],
  ![-5,-5,-2,7,1,4,1,-2,1],
  ![-5,-8,-2,10,1,7,1,-5,1],
  ![-4,-7,-1,8,2,5,-1,-4,2],
  ![-4,-4,-1,5,2,5,-1,-4,2],
  ![-2,-2,-2,4,1,4,-2,-2,1],
  ![-1,-1,-1,2,2,2,-1,-1,-1],
  ![-3,-3,0,6,0,3,0,-3,0]]
def scaledB : Fin 9 → Fin 8 → ℤ := ![![1,-3,2,1,-2,1,0,-1],
  ![1,0,-1,-2,1,1,0,2],
  ![-2,0,-1,1,1,-2,0,2],
  ![1,0,-1,1,-2,1,0,2],
  ![1,0,-1,1,1,-2,3,-1],
  ![-2,0,2,-2,1,1,0,-1],
  ![1,0,2,-2,1,-2,0,-1],
  ![-2,3,-1,1,-2,1,0,-1],
  ![1,0,-1,1,1,1,-3,-1]]
def jApply {m n : Nat} (A : Fin m → Fin n → ℤ) (v : Fin n → ℤ)
    (i : Fin m) : ℤ := ∑ j : Fin n,A i j*v j
def scaledNumerator (M : ℤ) (z : Fin 8 → ℤ) (i : Fin 9) : ℤ :=
  M+jApply scaledB z i
def scaledCompatible (M : ℤ) (z : Fin 8 → ℤ) : Prop :=
  ∀ i, 9 ∣ scaledNumerator M z i

theorem scaled_from_original_metric : ∀ i j,
    scaledA i j=jMatMul metricK jointCoeffMatrix i j := by decide

theorem scaled_inverse_BA : ∀ i j,
    jMatMul scaledB scaledA i j=(if i=j then 8 else -1) := by decide

theorem scaled_inverse_AB : ∀ i j,
    jMatMul scaledA scaledB i j=(if i=j then 9 else 0) := by decide

theorem scaled_center_rows : ∀ i, (∑ j : Fin 9,scaledA i j)=0 := by decide

theorem scaled_center_cols : ∀ j, (∑ i : Fin 9,scaledB i j)=0 := by decide

theorem scaled_reopen_source (h : Fin 9 → ℤ) (i : Fin 9) :
    scaledNumerator (∑ j,h j) (jApply scaledA h) i=9*h i := by
  fin_cases i <;> simp [scaledNumerator,jApply,scaledA,scaledB,Fin.sum_univ_succ] <;> ring

theorem scaled_reopen_reverse (M : ℤ) (z : Fin 8 → ℤ) (i : Fin 8) :
    jApply scaledA (scaledNumerator M z) i=9*z i := by
  fin_cases i <;> simp [scaledNumerator,jApply,scaledA,scaledB,Fin.sum_univ_succ] <;> ring

theorem scaled_numerator_mass (M : ℤ) (z : Fin 8 → ℤ) :
    (∑ i,scaledNumerator M z i)=9*M := by
  simp [scaledNumerator,jApply,scaledB,Fin.sum_univ_succ] <;> ring

-- On a source vector, integral metric root iff M divisible by 3.
-- All columns of A share a nonzero mod-3 vector.
theorem scaled_column_congruence : ∀ i j,
    (scaledA i j-scaledA i 0)%3=0 := by decide

theorem scaled_mass_necessity (h : Fin 9 → ℤ)
    (hz : ∀ i,3 ∣ jApply scaledA h i) : 3 ∣ ∑ j,h j := by
  obtain ⟨k,hk⟩ := hz 0
  simp [jApply,scaledA,Fin.sum_univ_succ] at hk ⊢
  exact ⟨k+h 0+h 1+h 2-h 3+h 7,by omega⟩

theorem scaled_mass_sufficiency (h : Fin 9 → ℤ)
    (hm : 3 ∣ ∑ j,h j) : ∀ i,3 ∣ jApply scaledA h i := by
  obtain ⟨k,hk⟩ := hm
  simp [Fin.sum_univ_succ] at hk
  intro i
  fin_cases i <;> simp [jApply,scaledA,Fin.sum_univ_succ] <;> omega

-- A common mod-3 row determines the integral-root augmentation charge.
theorem scaled_common_charge : ∀ i j,
    (scaledB i j-scaledB 0 j)%3=0 := by decide

def rootD (i j : Fin 8) : ℤ := (if i=j then 1 else 0)-originalPhase i j
def rootD2 := jMatMul rootD rootD
def rootD3 := jMatMul rootD2 rootD
def rootD4 := jMatMul rootD2 rootD2

theorem rootD2_phase : ∀ i j, rootD2 i j= -3*originalPhase i j := by decide

theorem rootD4_phase : ∀ i j,
    rootD4 i j=9*jMatMul originalPhase originalPhase i j := by decide

-- General integral congruence, no finite-state lookup or positivity premise.
theorem scaled_numerator_shift (M : ℤ) (z t : Fin 8 → ℤ) (i : Fin 9) :
    scaledNumerator M (fun j => z j+9*t j) i =
      scaledNumerator M z i+9*jApply scaledB t i := by
  fin_cases i <;> simp [scaledNumerator,jApply,scaledB,Fin.sum_univ_succ] <;> ring

theorem scaled_compatible_shift (M : ℤ) (z t : Fin 8 → ℤ) :
    scaledCompatible M (fun j => z j+9*t j) ↔ scaledCompatible M z := by
  constructor
  · intro h i
    obtain ⟨k,hk⟩ := h i
    rw [scaled_numerator_shift] at hk
    exact ⟨k-jApply scaledB t i,by omega⟩
  · intro h i
    obtain ⟨k,hk⟩ := h i
    rw [scaled_numerator_shift]
    exact ⟨k+jApply scaledB t i,by omega⟩

-- Actual D^2 lattice differences suffice for INTEGRAL root coordinates,
-- and actual D^4 differences suffice for the all-mass scaled carrier.
theorem integral_root_depth_two (M : ℤ) (r t : Fin 8 → ℤ) :
    scaledCompatible M (fun j => 3*(r j+jApply rootD2 t j)) ↔
      scaledCompatible M (fun j => 3*r j) := by
  have he : (fun j => 3*(r j+jApply rootD2 t j)) =
      (fun j => 3*r j+9*(-jApply originalPhase t j)) := by
    funext j
    simp only [jApply,rootD2_phase,Fin.sum_univ_succ] <;> ring
  rw [he]
  exact scaled_compatible_shift M (fun j => 3*r j)
    (fun j => -jApply originalPhase t j)

theorem scaled_root_depth_four (M : ℤ) (z t : Fin 8 → ℤ) :
    scaledCompatible M (fun j => z j+jApply rootD4 t j) ↔
      scaledCompatible M z := by
  have he : (fun j => z j+jApply rootD4 t j) =
      (fun j => z j+9*jApply (jMatMul originalPhase originalPhase) t j) := by
    funext j
    simp only [jApply,rootD4_phase,Fin.sum_univ_succ] <;> ring
  rw [he]
  exact scaled_compatible_shift M z
    (jApply (jMatMul originalPhase originalPhase) t)

-- Sharp failures at the preceding depths, with zero mass and two points
-- in the same quotient. The other point is the origin (compatible).
theorem integral_root_depth_one_not_enough :
    scaledCompatible 0 (fun _ => 0) ∧
      ¬ scaledCompatible 0 (fun j => 3*rootD j 0) := by
  unfold scaledCompatible
  decide

theorem scaled_root_depth_three_not_enough :
    scaledCompatible 0 (fun _ => 0) ∧
      ¬ scaledCompatible 0 (fun j => rootD3 j 0) := by
  unfold scaledCompatible
  decide



-- Single actor on the admitted source: all six numerator matrices
-- (including the inverse transposes) are entrywise 1 modulo 3.
def jointActorNum (a : Fin 3) (inv : Bool) : Fin 9 → Fin 9 → ℤ :=
  if inv then jTranspose (jointNormalizerNum a) else jointNormalizerNum a

theorem joint_actor_num_mod_three : ∀ (a : Fin 3) (inv : Bool) i j,
    (jointActorNum a inv i j)%3=1 := by decide

theorem scaled_actor_numerator_matrix : ∀ a i j,
    1+jMatMul (jMatMul scaledB (originalActor a)) scaledA i j =
      jointNormalizerNum a i j := by decide

theorem joint_actor_source_mass_congruence (a : Fin 3) (inv : Bool)
    (h : Fin 9 → ℤ) (i : Fin 9) :
    3 ∣ jApply (jointActorNum a inv) h i-(∑ j,h j) := by
  fin_cases a <;> cases inv <;> fin_cases i <;>
    simp [jointActorNum,jApply,jointNormalizerNum,jTranspose,Fin.sum_univ_succ] <;> omega

theorem joint_actor_source_integrality_necessity (a : Fin 3) (inv : Bool)
    (h : Fin 9 → ℤ) (i : Fin 9)
    (hn : 9 ∣ jApply (jointActorNum a inv) h i) : 3 ∣ ∑ j,h j := by
  obtain ⟨k,hk⟩ := hn
  obtain ⟨l,hl⟩ := joint_actor_source_mass_congruence a inv h i
  exact ⟨3*k-l,by omega⟩

-- Both source fixtures are nonnegative, have mass nine and integral
-- metric roots. They are NOT asserted to be actual prime intervals.
def sameMassSource0 : Fin 9 → ℤ := ![1,1,1,1,1,1,1,1,1]
def sameMassSource1 : Fin 9 → ℤ := ![1,0,2,0,2,1,2,1,0]
def sameMassTail : Fin 8 → ℤ := ![-1,-1,-1,-1,-1,-1,0,-1]

theorem same_mass_source_depth_one_collision :
    (∀ i,0≤sameMassSource0 i ∧ 0≤sameMassSource1 i) ∧
    (∑ i,sameMassSource0 i)=9 ∧ (∑ i,sameMassSource1 i)=9 ∧
    (∀ i,jApply scaledA sameMassSource0 i=0) ∧
    (∀ i,jApply scaledA sameMassSource1 i=3*jApply rootD sameMassTail i) ∧
    (∀ i,9 ∣ jApply (jointActorNum 0 false) sameMassSource0 i) ∧
    (¬ 9 ∣ jApply (jointActorNum 0 false) sameMassSource1 0) := by decide

#print axioms joint_actor_num_mod_three
#print axioms scaled_actor_numerator_matrix
#print axioms joint_actor_source_mass_congruence
#print axioms joint_actor_source_integrality_necessity
#print axioms same_mass_source_depth_one_collision
#print axioms scaled_from_original_metric
#print axioms scaled_inverse_BA
#print axioms scaled_inverse_AB
#print axioms scaled_center_rows
#print axioms scaled_center_cols
#print axioms scaled_reopen_source
#print axioms scaled_reopen_reverse
#print axioms scaled_numerator_mass
#print axioms scaled_column_congruence
#print axioms scaled_mass_necessity
#print axioms scaled_mass_sufficiency
#print axioms scaled_common_charge
#print axioms rootD2_phase
#print axioms rootD4_phase
#print axioms scaled_numerator_shift
#print axioms scaled_compatible_shift
#print axioms integral_root_depth_two
#print axioms scaled_root_depth_four
#print axioms integral_root_depth_one_not_enough
#print axioms scaled_root_depth_three_not_enough


-- Exact original DPJ1 framing is prefix-stable: a complete parsed
-- frame cannot consume bytes from a later append. The proof applies to
-- the actual takeExact/u32/frameParser definitions, not a new format.
theorem takeExact_append_source {n : Nat} {raw head rest : Bytes}
    (h : takeExact n raw=some (head,rest)) (suffix : Bytes) :
    takeExact n (raw++suffix)=some (head,rest++suffix) := by
  by_cases hn : n≤raw.length
  · have hlen : n≤(raw++suffix).length := by
      simp only [List.length_append]
      omega
    simp only [takeExact,if_pos hn,Option.some.injEq,Prod.mk.injEq] at h
    simp only [takeExact,if_pos hlen,List.take_append,List.drop_append,
      Nat.sub_eq_zero_of_le hn,List.take_zero,List.drop_zero,List.append_nil]
    rw [h.1,h.2]
  · simp [takeExact,hn] at h

theorem u32_append_source {raw rest : Bytes} {n : Nat}
    (h : u32 raw=some (n,rest)) (suffix : Bytes) :
    u32 (raw++suffix)=some (n,rest++suffix) := by
  cases he : takeExact 4 raw with
  | none => simp [u32,he] at h
  | some p =>
    rcases p with ⟨head,tail⟩
    have hh := takeExact_append_source he suffix
    have hp : (be head,tail)=(n,rest) := by simpa [u32,he] using h
    have h₁ := congrArg Prod.fst hp
    have h₂ := congrArg Prod.snd hp
    simp [u32,hh,h₁,h₂]

theorem frameParser_append_source {raw head rest : Bytes}
    (h : frameParser raw=some (head,rest)) (suffix : Bytes) :
    frameParser (raw++suffix)=some (head,rest++suffix) := by
  cases hu : u32 raw with
  | none => simp [frameParser,hu] at h
  | some p =>
    rcases p with ⟨n,tail⟩
    by_cases hn : n=0 ∨ n>4194304
    · simp [frameParser,hu,hn] at h
    · have ht : takeExact n tail=some (head,rest) := by
        simpa [frameParser,hu,hn] using h
      simp [frameParser,u32_append_source hu suffix,hn,
        takeExact_append_source ht suffix]

-- The actual journal decoder composes at a complete frame boundary.
-- The remaining fuel and address are derived from the accepted cells.
-- No caller-supplied count can replace the original parser equality.
theorem journalTail_append_source (sc : Scope) (fuel next : Nat)
    (raw suffix : Bytes) (cells more : List Cell)
    (hp : journalTail sc fuel next raw=some cells)
    (hs : journalTail sc (fuel-cells.length)
      (next+cells.length*sc.q) suffix=some more) :
    journalTail sc fuel next (raw++suffix)=some (cells++more) := by
  induction fuel generalizing next raw cells with
  | zero =>
    cases raw with
    | nil =>
      have he : cells=[] := by simpa [journalTail] using hp.symm
      subst cells
      simpa using hs
    | cons b bs => simp [journalTail] at hp
  | succ fuel ih =>
    cases raw with
    | nil =>
      have he : cells=[] := by simpa [journalTail] using hp.symm
      subst cells
      simpa using hs
    | cons b bs =>
      by_cases hn : next>sc.hi
      · simp [journalTail,hn] at hp
      · cases hf : frameParser (b::bs) with
        | none => simp [journalTail,hn,hf] at hp
        | some p =>
          rcases p with ⟨head,rest⟩
          cases hd : decodeSnapshot ⟨sc.q,sc.a,next-1,next⟩ head with
          | none => simp [journalTail,hn,hf,hd] at hp
          | some snap =>
            cases hds : snap.decisions with
            | nil => simp [journalTail,hn,hf,hd,hds] at hp
            | cons d ds =>
              cases ds with
              | cons d' ds' => simp [journalTail,hn,hf,hd,hds] at hp
              | nil =>
                by_cases hc : d.candidate=next
                · cases ht : journalTail sc fuel (next+sc.q) rest with
                  | none => simp [journalTail,hn,hf,hd,hds,hc,ht] at hp
                  | some tail =>
                    have he : cells=⟨snap.nodes,d⟩::tail := by
                      simpa [journalTail,hn,hf,hd,hds,hc,ht] using hp.symm
                    subst cells
                    have hs' : journalTail sc (fuel-tail.length)
                        (next+sc.q+tail.length*sc.q) suffix=some more := by
                      simpa [List.length_cons,Nat.add_mul,Nat.add_assoc,
                        Nat.add_comm,Nat.add_left_comm] using hs
                    have ha := ih (next+sc.q) rest tail ht hs'
                    have hf' := frameParser_append_source hf suffix
                    change journalTail sc (fuel+1) next ((b::bs)++suffix)=
                      some ((⟨snap.nodes,d⟩::tail)++more)
                    simp [journalTail,hn,hf',hd,hds,hc,ha]
                · simp [journalTail,hn,hf,hd,hds,hc] at hp

-- Outer header weld, with the literal header parse and the actual
-- remaining byte cap. These hypotheses are produced by decodeJournal
-- on the anchor; the theorem makes no filesystem or native claim.
theorem decodeJournal_append_source (sc : Scope) (raw suffix rest header body : Bytes)
    (snap : Snapshot) (cells more : List Cell)
    (hm : takeExact 4 raw=some ([68,80,74,49],rest))
    (hf : frameParser rest=some (header,body))
    (hd : decodeSnapshot sc header=some snap)
    (hn : snap.nodes=[]) (hs : snap.decisions=[])
    (ht : journalTail sc 8192 (first sc.q sc.a sc.lo) body=some cells)
    (he : journalTail sc (8192-cells.length)
      (first sc.q sc.a sc.lo+cells.length*sc.q) suffix=some more)
    (cap : (raw++suffix).length≤67108864) :
    decodeJournal sc (raw++suffix)=some (cells++more) := by
  have hmagic := takeExact_append_source hm suffix
  have hframe := frameParser_append_source hf suffix
  have htail := journalTail_append_source sc 8192 _ body suffix cells more ht he
  have hcap : ¬ (raw++suffix).length>67108864 := by omega
  simp [decodeJournal,hcap,hmagic,hframe,hd,hn,hs,htail]

-- The old arithmetic observer is additive under literal cell append,
-- regardless of differing valid certificate encodings for a decision.
theorem wireBin_append_source (q a : Nat) (cs ds : List Cell) :
    wireBin q a (cs++ds)=wireBin q a cs+wireBin q a ds := by
  have hh : ∀ (xs ys : List Bool), hits (xs++ys)=hits xs+hits ys := by
    intro xs ys
    induction xs with
    | nil => simp [hits]
    | cons x xs ih => simp [hits,ih,Nat.add_assoc]
  simp [wireBin,List.map_append,hh]



-- Original 90-byte DPJ1 journals for the single candidate 9.
-- Both use actual canonical framing. The independent reference checks
-- both certificates; these lemmas concern literal decoding and loss of
-- proof identity under the bit observation.
def anchorExampleScope : Scope := ⟨2,1,8,9⟩
def anchorExampleHeader : Bytes :=
  [68,80,74,49,0,0,0,32,68,80,82,49,0,0,0,1,2,0,0,0,1,1,
   0,0,0,1,8,0,0,0,1,9,0,0,0,0,0,0,0,0]
def anchorExampleFrame (kind payload : Nat) : Bytes :=
  [0,0,0,46,68,80,82,49,0,0,0,1,2,0,0,0,1,1,0,0,0,1,8,
   0,0,0,1,9,0,0,0,0,0,0,0,1,0,0,0,kind,0,0,0,1,9,
   0,0,0,1,payload]
def anchorExampleA := anchorExampleHeader++anchorExampleFrame 3 2
def anchorExampleB := anchorExampleHeader++anchorExampleFrame 2 3

theorem anchor_example_literal_decode :
    decodeJournal anchorExampleScope anchorExampleA=some [⟨[],⟨3,9,2⟩⟩] ∧
    decodeJournal anchorExampleScope anchorExampleB=some [⟨[],⟨2,9,3⟩⟩] := by decide

theorem anchor_example_bit_nonDescent :
    anchorExampleA≠anchorExampleB ∧
    (decodeJournal anchorExampleScope anchorExampleA).map bits=some [false] ∧
    (decodeJournal anchorExampleScope anchorExampleB).map bits=some [false] ∧
    anchorExampleA.length=anchorExampleB.length := by decide

#print axioms anchor_example_literal_decode
#print axioms anchor_example_bit_nonDescent
#print axioms takeExact_append_source
#print axioms u32_append_source
#print axioms frameParser_append_source
#print axioms journalTail_append_source
#print axioms decodeJournal_append_source
#print axioms wireBin_append_source
#print axioms factorPrimitive
#print axioms factorProduct_primitive
#print axioms multiPocklington
#print axioms squareChain
#print axioms strongReject
#print axioms nodePrime
#print axioms graphPrime
#print axioms cellSound
#print axioms wireTrace_frame
#print axioms byte_exhausted_count
#print axioms wireBin_snoc
#print axioms binBit_sound
#print axioms binPrefix_cell
#print axioms wireTrace_bin_prefix
#print axioms wireTrace_empty_cursor
#print axioms wireTrace_bin_exact
#print axioms byte_exhausted_histogram
#print axioms byte_histogram_character
#print axioms wireBin_cons
#print axioms coarse_cellHistogram
#print axioms wireBin_divisor_rechart
#print axioms wireBin_divisor_nested
#print axioms byte_divisor_rechart
#print axioms field_rechart_nonDescent
#print axioms cubic_recover_three
#print axioms cubic_mass_coordinates_injective
#print axioms cubic_coordinate_add
#print axioms cubic_conjugate_coordinates
#print axioms cubic_diagonal_nonDescent
#print axioms cubic_eisenstein_readout
#print axioms cubicBucket_add
#print axioms cubic_partition_readout
#print axioms byte_cubic_readout
#print axioms joint_line_incidence
#print axioms joint_line_reconstruction
#print axioms joint_line_mass
#print axioms joint_four_blocks_injective
#print axioms joint_tetracode
#print axioms jointE8_chart_roundtrip
#print axioms jointE8_chart_reverse
#print axioms joint_parseval_integer
#print axioms joint_ramified_block
#print axioms original_frame_gram
#print axioms original_frame_phase
#print axioms original_metric_crosswalk
#print axioms original_metric_inverse
#print axioms original_metric_K
#print axioms original_actor_metric
#print axioms joint_normalizer_intertwines
#print axioms joint_normalizer_orthogonal
#print axioms joint_normalizer_mass
#print axioms joint_normalizer_not_census

end Dashi.GRHWireTraceExact

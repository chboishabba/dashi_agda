import GRHJournalReceiptExact
import Mathlib.Data.Nat.ModEq

/-! Johl Brown / DASHI. Eliminate supplied NoHit premises by the actual
Euclidean candidate geometry of DPR1/DPJ1. No primality oracle or GRH
assumption. Source-written; kernel acceptance remains outstanding. -/
namespace Dashi.GRHJournalEuclideanExact
open Dashi.GRHJournalReceiptExact Dashi.GRHDirichletWeightedPrimeExact

-- Same residue, positive distance: distance at least the modulus.
theorem residue_separation {q p n : ℕ} (hlt : p < n)
    (hr : p % q = n % q) : q ≤ n-p := by
  have hm : p ≡ n [MOD q] := hr
  exact Nat.le_of_dvd (by omega) (hm.dvd')

def start (lo : ℕ) : ℕ := max 2 (lo+1)

-- Branch form of the actual offset; no truncated negative remainder.
def offset (q a s : ℕ) : ℕ :=
  if s % q ≤ a % q then a % q-s % q else q-(s % q-a % q)

def first (q a lo : ℕ) : ℕ := start lo+offset q a (start lo)

theorem offset_lt {q a s : ℕ} (hq : 0 < q) :
    offset q a s < q := by
  have ha := Nat.mod_lt a hq
  have hs := Nat.mod_lt s hq
  unfold offset
  split <;> omega

theorem first_residue {q a lo : ℕ} (hq : 0 < q) :
    first q a lo % q = a % q := by
  let s := start lo
  have hs := Nat.mod_lt s hq
  have ha := Nat.mod_lt a hq
  unfold first offset
  change (s+(if s%q≤a%q then a%q-s%q else q-(s%q-a%q)))%q = a%q
  rw [Nat.add_mod]
  by_cases h : s%q≤a%q
  · rw [if_pos h]
    have hd : a%q-s%q < q := by omega
    rw [Nat.mod_eq_of_lt hd,show s%q+(a%q-s%q)=a%q by omega,Nat.mod_mod]
  · rw [if_neg h]
    have hd : q-(s%q-a%q)<q := by omega
    rw [Nat.mod_eq_of_lt hd,show s%q+(q-(s%q-a%q))=q+a%q by omega]
    simp

theorem first_bounds {q a lo : ℕ} (hq : 0 < q) :
    start lo ≤ first q a lo ∧ first q a lo < start lo+q := by
  unfold first
  have h := offset_lt (a:=a) (s:=start lo) hq
  omega

theorem first_gap {q a lo : ℕ} (hq : 0 < q) :
    NoHit q a lo (first q a lo-1) := by
  rintro ⟨p,hlo,hhi,hp,hr⟩
  have hstart : start lo ≤ p := by
    unfold start
    exact max_le hp.two_le (by omega)
  have hb := first_bounds (a:=a) (lo:=lo) hq
  have hf := first_residue (a:=a) (lo:=lo) hq
  have hn : p < first q a lo := by
    have hs : 2 ≤ start lo := le_max_left _ _
    omega
  have hsep := residue_separation hn (hr.trans hf.symm)
  omega

theorem next_residue {q a cur : ℕ} (hr : cur%q=a%q) :
    (cur+q)%q=a%q := by simpa using hr

theorem next_gap {q a cur : ℕ} (hr : cur%q=a%q) :
    NoHit q a cur (cur+q-1) := by
  rintro ⟨p,hlo,hhi,_,hp⟩
  have hsep := residue_separation hlo (hr.trans hp.symm)
  omega

theorem subgap {q a lo h H : ℕ} (hh : h ≤ H)
    (hgap : NoHit q a lo H) : NoHit q a lo h := by
  rintro ⟨p,hl,hu,hp,hr⟩
  exact hgap ⟨p,hl,hu.trans hh,hp,hr⟩

-- Construct the original Prefix directly from first candidate evidence.
theorem first_prefix {q a lo : ℕ} (hq : 0 < q) :
    Prefix q a lo (first q a lo) (if (first q a lo).Prime then 1 else 0) := by
  classical
  have hb := first_bounds (a:=a) (lo:=lo) hq
  have hstart : lo+1 ≤ start lo := le_max_right _ _
  have hf : first q a lo-1+1=first q a lo := by omega
  have hgap := first_gap (a:=a) (lo:=lo) hq
  have hr := first_residue (a:=a) (lo:=lo) hq
  by_cases hp : (first q a lo).Prime
  · simp only [if_pos hp]
    have h := Prefix.hit (q:=q) (a:=a) (lo:=lo) (cur:=lo) (c:=0)
      (n:=first q a lo-1) Prefix.empty (by omega) hgap
      (by simpa only [hf] using hp) (by simpa only [hf] using hr)
    simpa only [hf,zero_add] using h
  · simp only [if_neg hp]
    have h := Prefix.miss (q:=q) (a:=a) (lo:=lo) (cur:=lo) (c:=0)
      (n:=first q a lo-1) Prefix.empty (by omega) hgap
      (fun hc => hp (by simpa only [hf] using hc.1))
    simpa only [hf] using h

theorem step_prefix {q a lo cur c : ℕ} (hq : 0 < q)
    (h : Prefix q a lo cur c) (hr : cur%q=a%q) :
    Prefix q a lo (cur+q) (c+if (cur+q).Prime then 1 else 0) := by
  classical
  have hf : cur+q-1+1=cur+q := by omega
  have hg := next_gap hr
  have hs := next_residue hr
  by_cases hp : (cur+q).Prime
  · simp only [if_pos hp]
    have H := Prefix.hit (n:=cur+q-1) h (by omega) hg
      (by simpa only [hf] using hp) (by simpa only [hf] using hs)
    simpa only [hf] using H
  · simp only [if_neg hp,add_zero]
    have H := Prefix.miss (n:=cur+q-1) h (by omega) hg
      (fun hc => hp (by simpa only [hf] using hc.1))
    simpa only [hf] using H

theorem exhausted_empty {q a lo hi : ℕ} (hq : 0 < q)
    (hl : lo ≤ hi) (hend : hi < first q a lo) :
    publicCount q a hi-publicCount q a lo=0 :=
  exhausted_exact Prefix.empty hl (subgap (by omega) (first_gap hq))

theorem exhausted_step {q a lo cur hi c : ℕ}
    (h : Prefix q a lo cur c) (hr : cur%q=a%q)
    (hl : cur ≤ hi) (hend : hi < cur+q) :
    publicCount q a hi-publicCount q a lo=c :=
  exhausted_exact h hl (subgap (by omega) (next_gap hr))

-- Ordered frame trace at the original first candidate. Each Boolean is
-- admitted only with the actual prime/nonprime decision of that candidate.
-- The external DPR1/DPJ1 decoder must still establish this premise.
def hits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0)+hits bs

theorem hits_snoc (bs : List Bool) (b : Bool) :
    hits (bs++[b])=hits bs+(if b then 1 else 0) := by
  induction bs with
  | nil => simp [hits]
  | cons a as ih => simp [hits,ih,Nat.add_assoc]

inductive FrameTrace (q a lo : ℕ) : List Bool → ℕ → Prop
  | empty : FrameTrace q a lo [] lo
  | first (b : Bool) :
      (b=true ↔ (first q a lo).Prime) →
      FrameTrace q a lo [b] (first q a lo)
  | step {bs : List Bool} {cur : ℕ} (b : Bool) :
      bs ≠ [] → FrameTrace q a lo bs cur →
      (b=true ↔ (cur+q).Prime) →
      FrameTrace q a lo (bs++[b]) (cur+q)

theorem frameTrace_residue {q a lo cur : ℕ} {bs : List Bool}
    (hq : 0<q) (h : FrameTrace q a lo bs cur) (hne : bs≠[]) :
    cur%q=a%q := by
  induction h with
  | empty => exact False.elim (hne rfl)
  | first b hb => exact first_residue hq
  | step b hn _ hb ih => exact next_residue (ih hn)

theorem frameTrace_prefix {q a lo cur : ℕ} {bs : List Bool}
    (hq : 0<q) (h : FrameTrace q a lo bs cur) :
    Prefix q a lo cur (hits bs) := by
  classical
  induction h with
  | empty => exact Prefix.empty
  | first b hb =>
    have H := first_prefix (a:=a) (lo:=lo) hq
    cases b <;> simp_all [hits]
  | step b hn htr hb ih =>
    have hr := frameTrace_residue hq htr hn
    have H := step_prefix hq ih hr
    rw [hits_snoc]
    cases b <;> simp_all

-- The cursor is derived from the number of verified frames; it is not
-- an independent receipt field. For a nonempty trace it is cur+q.
def nextAddress (q a lo : ℕ) (bs : List Bool) : ℕ :=
  first q a lo+bs.length*q

theorem frameTrace_next {q a lo cur : ℕ} {bs : List Bool}
    (h : FrameTrace q a lo bs cur) (hne : bs≠[]) :
    cur+q=nextAddress q a lo bs := by
  induction h with
  | empty => exact False.elim (hne rfl)
  | first b hb => simp [nextAddress]
  | step b hn _ hb ih =>
    have H := ih hn
    simp only [nextAddress] at H ⊢
    simp only [List.length_append,List.length_cons,List.length_nil,zero_add,Nat.add_mul,one_mul]
    omega

theorem frameTrace_exact {q a lo cur : ℕ} {bs : List Bool}
    (hq : 0<q) (h : FrameTrace q a lo bs cur) :
    lo≤cur ∧ publicCount q a cur-publicCount q a lo=hits bs :=
  prefix_exact (frameTrace_prefix hq h)

-- Same terminal predicate for an empty trace and an exhausted nonempty
-- trace. No supplied NoHit assumption and no inferred analytic count.
theorem frameTrace_exhausted {q a lo cur hi : ℕ} {bs : List Bool}
    (hq : 0<q) (h : FrameTrace q a lo bs cur)
    (hcur : cur≤hi) (hend : hi<nextAddress q a lo bs) :
    publicCount q a hi-publicCount q a lo=hits bs := by
  cases h with
  | empty =>
    exact exhausted_empty hq hcur (by simpa [nextAddress] using hend)
  | first b hb =>
    have H := frameTrace_prefix hq (FrameTrace.first b hb)
    exact exhausted_step H (first_residue hq) hcur (by simpa [nextAddress] using hend)
  | step b hn htr hb =>
    have tr := FrameTrace.step b hn htr hb
    have hr := frameTrace_residue hq tr (by simp)
    have H := frameTrace_prefix hq tr
    have hc := frameTrace_next tr (by simp)
    exact exhausted_step H hr hcur (by rwa [hc])

-- All residues are indexed by Fin q, so nonunits and residue zero are
-- included. The histogram is a projection of exhausted original traces,
-- not of analytical lower bounds or unverified supplied counts.
theorem frameTrace_histogram_exact {q lo hi : ℕ} (hq : 0<q)
    (bs : Fin q → List Bool) (cur : Fin q → ℕ)
    (ht : ∀ a, FrameTrace q a.val lo (bs a) (cur a))
    (hc : ∀ a, cur a≤hi)
    (he : ∀ a, hi<nextAddress q a.val lo (bs a)) :
    (fun a : Fin q => hits (bs a)) =
      (fun a : Fin q => publicCount q a.val hi-publicCount q a.val lo) := by
  funext a
  exact (frameTrace_exhausted hq (ht a) (hc a) (he a)).symm

-- Any character/linear readout of that vector has the same value on the
-- literal prime census. Root/field admission and actual FFT equivalence
-- remain distinct obligations of the original Fourier owner.
theorem frameTrace_character_readout {q lo hi : ℕ} {R : Type*}
    [Semiring R] (hq : 0<q) (bs : Fin q → List Bool) (cur : Fin q → ℕ)
    (ht : ∀ a, FrameTrace q a.val lo (bs a) (cur a))
    (hc : ∀ a, cur a≤hi)
    (he : ∀ a, hi<nextAddress q a.val lo (bs a))
    (weight : Fin q → R) :
    (∑ a : Fin q, (hits (bs a) : R)*weight a) =
      ∑ a : Fin q, ((publicCount q a.val hi-publicCount q a.val lo : ℕ) : R)*weight a := by
  classical
  apply Finset.sum_congr rfl
  intro a _
  rw [← frameTrace_exhausted hq (ht a) (hc a) (he a)]

end Dashi.GRHJournalEuclideanExact

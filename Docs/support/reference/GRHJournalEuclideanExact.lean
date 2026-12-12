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

end Dashi.GRHJournalEuclideanExact

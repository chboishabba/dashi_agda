import Mathlib

/-!
Paper 9 finite-field companion. Classical NTT, modular arithmetic and
square-and-multiply prior art. Source-written for the matching Mathlib
environment; no native_decide, sorry, or new axioms. The separate Agda
spectral owner still needs an exact finite-field representation weld.
-/
namespace Paper9.NTTPrimeLane

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem prime0 : Nat.Prime 998244353 := by
  first | norm_num | decide
theorem prime1 : Nat.Prime 1004535809 := by
  first | norm_num | decide

def exponent : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * exponent bs

def binaryPow {M : Type*} [Monoid M] (a : M) : List Bool → M
  | [] => 1
  | b :: bs => (if b then a else 1) * binaryPow (a*a) bs

theorem binaryPowCorrect {M : Type*} [Monoid M] (a : M) (bs : List Bool) :
    binaryPow a bs = a ^ exponent bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have hs : binaryPow (a*a) bs = a ^ (2 * exponent bs) := calc
      binaryPow (a*a) bs = (a*a) ^ exponent bs := ih (a*a)
      _ = (a^2) ^ exponent bs := by rw [pow_two]
      _ = a ^ (2 * exponent bs) := by rw [pow_mul]
    cases b <;> simp [binaryPow, exponent, hs, pow_add]

theorem certPow {M : Type*} [Monoid M] (a result : M) (n : Nat)
    (bs : List Bool) (ex : exponent bs = n) (checked : binaryPow a bs = result) :
    a^n = result := by
  rw [← ex, ← binaryPowCorrect]
  exact checked

structure StageWitness (p b : Nat) where
  root inverse normalizer : ZMod p
  generator : (3 : ZMod p) ^ ((p-1)/(2^b)) = root
  full : root ^ (2^b) = 1
  half : root ^ (2^(b-1)) ≠ 1
  inverseComputed : root ^ (p-2) = inverse
  inverseExact : root * inverse = 1
  normalizerComputed : ((2^b : Nat) : ZMod p) ^ (p-2) = normalizer
  normalizerExact : normalizer * ((2^b : Nat) : ZMod p) = 1

-- The ordinary field fixed-point law used by Agda geomCancel.
theorem nontrivialFixedPoint {p : Nat} [Fact (Nat.Prime p)]
    (a b : ZMod p) (hne : a ≠ 1) (h : a*b = b) : b = 0 := by
  have hz : (a-1)*b = 0 := by rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

def lane0Stage1 : StageWitness 998244353 1 where
  root := 998244352
  inverse := 998244352
  normalizer := 499122177
  generator := certPow (3 : ZMod 998244353) (998244352 : ZMod 998244353) ((998244353-1)/(2^1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (998244352 : ZMod 998244353) (1 : ZMod 998244353) (2^1) [false, true] (by decide) (by decide)
  half := by
    have halfValue : (998244352 : ZMod 998244353) ^ (2^(1-1)) = (998244352 : ZMod 998244353) :=
      certPow (998244352 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(1-1)) [true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (998244352 : ZMod 998244353) (998244352 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (2 : ZMod 998244353) (499122177 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage2 : StageWitness 998244353 2 where
  root := 911660635
  inverse := 86583718
  normalizer := 748683265
  generator := certPow (3 : ZMod 998244353) (911660635 : ZMod 998244353) ((998244353-1)/(2^2)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (911660635 : ZMod 998244353) (1 : ZMod 998244353) (2^2) [false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (911660635 : ZMod 998244353) ^ (2^(2-1)) = (998244352 : ZMod 998244353) :=
      certPow (911660635 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(2-1)) [false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (911660635 : ZMod 998244353) (86583718 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (4 : ZMod 998244353) (748683265 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage3 : StageWitness 998244353 3 where
  root := 372528824
  inverse := 509520358
  normalizer := 873463809
  generator := certPow (3 : ZMod 998244353) (372528824 : ZMod 998244353) ((998244353-1)/(2^3)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (372528824 : ZMod 998244353) (1 : ZMod 998244353) (2^3) [false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (372528824 : ZMod 998244353) ^ (2^(3-1)) = (998244352 : ZMod 998244353) :=
      certPow (372528824 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(3-1)) [false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (372528824 : ZMod 998244353) (509520358 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (8 : ZMod 998244353) (873463809 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage4 : StageWitness 998244353 4 where
  root := 929031873
  inverse := 337190230
  normalizer := 935854081
  generator := certPow (3 : ZMod 998244353) (929031873 : ZMod 998244353) ((998244353-1)/(2^4)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (929031873 : ZMod 998244353) (1 : ZMod 998244353) (2^4) [false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (929031873 : ZMod 998244353) ^ (2^(4-1)) = (998244352 : ZMod 998244353) :=
      certPow (929031873 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(4-1)) [false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (929031873 : ZMod 998244353) (337190230 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (16 : ZMod 998244353) (935854081 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage5 : StageWitness 998244353 5 where
  root := 452798380
  inverse := 87557064
  normalizer := 967049217
  generator := certPow (3 : ZMod 998244353) (452798380 : ZMod 998244353) ((998244353-1)/(2^5)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (452798380 : ZMod 998244353) (1 : ZMod 998244353) (2^5) [false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (452798380 : ZMod 998244353) ^ (2^(5-1)) = (998244352 : ZMod 998244353) :=
      certPow (452798380 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(5-1)) [false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (452798380 : ZMod 998244353) (87557064 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (32 : ZMod 998244353) (967049217 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage6 : StageWitness 998244353 6 where
  root := 922799308
  inverse := 609441965
  normalizer := 982646785
  generator := certPow (3 : ZMod 998244353) (922799308 : ZMod 998244353) ((998244353-1)/(2^6)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (922799308 : ZMod 998244353) (1 : ZMod 998244353) (2^6) [false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (922799308 : ZMod 998244353) ^ (2^(6-1)) = (998244352 : ZMod 998244353) :=
      certPow (922799308 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(6-1)) [false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (922799308 : ZMod 998244353) (609441965 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (64 : ZMod 998244353) (982646785 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage7 : StageWitness 998244353 7 where
  root := 781712469
  inverse := 135236158
  normalizer := 990445569
  generator := certPow (3 : ZMod 998244353) (781712469 : ZMod 998244353) ((998244353-1)/(2^7)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (781712469 : ZMod 998244353) (1 : ZMod 998244353) (2^7) [false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (781712469 : ZMod 998244353) ^ (2^(7-1)) = (998244352 : ZMod 998244353) :=
      certPow (781712469 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(7-1)) [false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (781712469 : ZMod 998244353) (135236158 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (128 : ZMod 998244353) (990445569 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage8 : StageWitness 998244353 8 where
  root := 476477967
  inverse := 304459705
  normalizer := 994344961
  generator := certPow (3 : ZMod 998244353) (476477967 : ZMod 998244353) ((998244353-1)/(2^8)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (476477967 : ZMod 998244353) (1 : ZMod 998244353) (2^8) [false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (476477967 : ZMod 998244353) ^ (2^(8-1)) = (998244352 : ZMod 998244353) :=
      certPow (476477967 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(8-1)) [false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (476477967 : ZMod 998244353) (304459705 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (256 : ZMod 998244353) (994344961 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage9 : StageWitness 998244353 9 where
  root := 166035806
  inverse := 685443576
  normalizer := 996294657
  generator := certPow (3 : ZMod 998244353) (166035806 : ZMod 998244353) ((998244353-1)/(2^9)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (166035806 : ZMod 998244353) (1 : ZMod 998244353) (2^9) [false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (166035806 : ZMod 998244353) ^ (2^(9-1)) = (998244352 : ZMod 998244353) :=
      certPow (166035806 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(9-1)) [false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (166035806 : ZMod 998244353) (685443576 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (512 : ZMod 998244353) (996294657 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage10 : StageWitness 998244353 10 where
  root := 258648936
  inverse := 381598368
  normalizer := 997269505
  generator := certPow (3 : ZMod 998244353) (258648936 : ZMod 998244353) ((998244353-1)/(2^10)) [false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (258648936 : ZMod 998244353) (1 : ZMod 998244353) (2^10) [false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (258648936 : ZMod 998244353) ^ (2^(10-1)) = (998244352 : ZMod 998244353) :=
      certPow (258648936 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(10-1)) [false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (258648936 : ZMod 998244353) (381598368 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (1024 : ZMod 998244353) (997269505 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage11 : StageWitness 998244353 11 where
  root := 584193783
  inverse := 335559352
  normalizer := 997756929
  generator := certPow (3 : ZMod 998244353) (584193783 : ZMod 998244353) ((998244353-1)/(2^11)) [false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (584193783 : ZMod 998244353) (1 : ZMod 998244353) (2^11) [false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (584193783 : ZMod 998244353) ^ (2^(11-1)) = (998244352 : ZMod 998244353) :=
      certPow (584193783 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(11-1)) [false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (584193783 : ZMod 998244353) (335559352 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (2048 : ZMod 998244353) (997756929 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage12 : StageWitness 998244353 12 where
  root := 63912897
  inverse := 129292727
  normalizer := 998000641
  generator := certPow (3 : ZMod 998244353) (63912897 : ZMod 998244353) ((998244353-1)/(2^12)) [false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (63912897 : ZMod 998244353) (1 : ZMod 998244353) (2^12) [false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (63912897 : ZMod 998244353) ^ (2^(12-1)) = (998244352 : ZMod 998244353) :=
      certPow (63912897 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(12-1)) [false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (63912897 : ZMod 998244353) (129292727 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (4096 : ZMod 998244353) (998000641 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage13 : StageWitness 998244353 13 where
  root := 350007156
  inverse := 358024708
  normalizer := 998122497
  generator := certPow (3 : ZMod 998244353) (350007156 : ZMod 998244353) ((998244353-1)/(2^13)) [false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (350007156 : ZMod 998244353) (1 : ZMod 998244353) (2^13) [false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (350007156 : ZMod 998244353) ^ (2^(13-1)) = (998244352 : ZMod 998244353) :=
      certPow (350007156 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(13-1)) [false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (350007156 : ZMod 998244353) (358024708 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (8192 : ZMod 998244353) (998122497 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage14 : StageWitness 998244353 14 where
  root := 666702199
  inverse := 814576206
  normalizer := 998183425
  generator := certPow (3 : ZMod 998244353) (666702199 : ZMod 998244353) ((998244353-1)/(2^14)) [false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (666702199 : ZMod 998244353) (1 : ZMod 998244353) (2^14) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (666702199 : ZMod 998244353) ^ (2^(14-1)) = (998244352 : ZMod 998244353) :=
      certPow (666702199 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(14-1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (666702199 : ZMod 998244353) (814576206 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (16384 : ZMod 998244353) (998183425 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage15 : StageWitness 998244353 15 where
  root := 968855178
  inverse := 708402881
  normalizer := 998213889
  generator := certPow (3 : ZMod 998244353) (968855178 : ZMod 998244353) ((998244353-1)/(2^15)) [false, false, false, false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (968855178 : ZMod 998244353) (1 : ZMod 998244353) (2^15) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (968855178 : ZMod 998244353) ^ (2^(15-1)) = (998244352 : ZMod 998244353) :=
      certPow (968855178 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(15-1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (968855178 : ZMod 998244353) (708402881 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (32768 : ZMod 998244353) (998213889 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage16 : StageWitness 998244353 16 where
  root := 629671588
  inverse := 283043518
  normalizer := 998229121
  generator := certPow (3 : ZMod 998244353) (629671588 : ZMod 998244353) ((998244353-1)/(2^16)) [false, false, false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (629671588 : ZMod 998244353) (1 : ZMod 998244353) (2^16) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (629671588 : ZMod 998244353) ^ (2^(16-1)) = (998244352 : ZMod 998244353) :=
      certPow (629671588 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(16-1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (629671588 : ZMod 998244353) (283043518 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (65536 : ZMod 998244353) (998229121 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage17 : StageWitness 998244353 17 where
  root := 24514907
  inverse := 3707709
  normalizer := 998236737
  generator := certPow (3 : ZMod 998244353) (24514907 : ZMod 998244353) ((998244353-1)/(2^17)) [false, false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (24514907 : ZMod 998244353) (1 : ZMod 998244353) (2^17) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (24514907 : ZMod 998244353) ^ (2^(17-1)) = (998244352 : ZMod 998244353) :=
      certPow (24514907 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(17-1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (24514907 : ZMod 998244353) (3707709 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (131072 : ZMod 998244353) (998236737 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage18 : StageWitness 998244353 18 where
  root := 996173970
  inverse := 121392023
  normalizer := 998240545
  generator := certPow (3 : ZMod 998244353) (996173970 : ZMod 998244353) ((998244353-1)/(2^18)) [false, false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (996173970 : ZMod 998244353) (1 : ZMod 998244353) (2^18) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (996173970 : ZMod 998244353) ^ (2^(18-1)) = (998244352 : ZMod 998244353) :=
      certPow (996173970 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(18-1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (996173970 : ZMod 998244353) (121392023 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (262144 : ZMod 998244353) (998240545 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage19 : StageWitness 998244353 19 where
  root := 363395222
  inverse := 704923114
  normalizer := 998242449
  generator := certPow (3 : ZMod 998244353) (363395222 : ZMod 998244353) ((998244353-1)/(2^19)) [false, false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (363395222 : ZMod 998244353) (1 : ZMod 998244353) (2^19) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (363395222 : ZMod 998244353) ^ (2^(19-1)) = (998244352 : ZMod 998244353) :=
      certPow (363395222 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(19-1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (363395222 : ZMod 998244353) (704923114 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (524288 : ZMod 998244353) (998242449 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage20 : StageWitness 998244353 20 where
  root := 565042129
  inverse := 950391366
  normalizer := 998243401
  generator := certPow (3 : ZMod 998244353) (565042129 : ZMod 998244353) ((998244353-1)/(2^20)) [false, false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (565042129 : ZMod 998244353) (1 : ZMod 998244353) (2^20) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (565042129 : ZMod 998244353) ^ (2^(20-1)) = (998244352 : ZMod 998244353) :=
      certPow (565042129 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(20-1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (565042129 : ZMod 998244353) (950391366 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (1048576 : ZMod 998244353) (998243401 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stage21 : StageWitness 998244353 21 where
  root := 733596141
  inverse := 428961804
  normalizer := 998243877
  generator := certPow (3 : ZMod 998244353) (733596141 : ZMod 998244353) ((998244353-1)/(2^21)) [false, false, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (733596141 : ZMod 998244353) (1 : ZMod 998244353) (2^21) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (733596141 : ZMod 998244353) ^ (2^(21-1)) = (998244352 : ZMod 998244353) :=
      certPow (733596141 : ZMod 998244353) (998244352 : ZMod 998244353) (2^(21-1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (998244352 : ZMod 998244353) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (733596141 : ZMod 998244353) (428961804 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (2097152 : ZMod 998244353) (998243877 : ZMod 998244353) (998244353-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane0Stages : List (Σ b : Nat, StageWitness 998244353 b) :=
  [⟨1, lane0Stage1⟩,
   ⟨2, lane0Stage2⟩,
   ⟨3, lane0Stage3⟩,
   ⟨4, lane0Stage4⟩,
   ⟨5, lane0Stage5⟩,
   ⟨6, lane0Stage6⟩,
   ⟨7, lane0Stage7⟩,
   ⟨8, lane0Stage8⟩,
   ⟨9, lane0Stage9⟩,
   ⟨10, lane0Stage10⟩,
   ⟨11, lane0Stage11⟩,
   ⟨12, lane0Stage12⟩,
   ⟨13, lane0Stage13⟩,
   ⟨14, lane0Stage14⟩,
   ⟨15, lane0Stage15⟩,
   ⟨16, lane0Stage16⟩,
   ⟨17, lane0Stage17⟩,
   ⟨18, lane0Stage18⟩,
   ⟨19, lane0Stage19⟩,
   ⟨20, lane0Stage20⟩,
   ⟨21, lane0Stage21⟩]

theorem lane0Coverage : lane0Stages.map (fun s => s.1) = List.range' 1 21 := by decide

def lane1Stage1 : StageWitness 1004535809 1 where
  root := 1004535808
  inverse := 1004535808
  normalizer := 502267905
  generator := certPow (3 : ZMod 1004535809) (1004535808 : ZMod 1004535809) ((1004535809-1)/(2^1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (1004535808 : ZMod 1004535809) (1 : ZMod 1004535809) (2^1) [false, true] (by decide) (by decide)
  half := by
    have halfValue : (1004535808 : ZMod 1004535809) ^ (2^(1-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (1004535808 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(1-1)) [true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (1004535808 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (2 : ZMod 1004535809) (502267905 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage2 : StageWitness 1004535809 2 where
  root := 483363861
  inverse := 521171948
  normalizer := 753401857
  generator := certPow (3 : ZMod 1004535809) (483363861 : ZMod 1004535809) ((1004535809-1)/(2^2)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (483363861 : ZMod 1004535809) (1 : ZMod 1004535809) (2^2) [false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (483363861 : ZMod 1004535809) ^ (2^(2-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (483363861 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(2-1)) [false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (483363861 : ZMod 1004535809) (521171948 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (4 : ZMod 1004535809) (753401857 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage3 : StageWitness 1004535809 3 where
  root := 395918948
  inverse := 181280972
  normalizer := 878968833
  generator := certPow (3 : ZMod 1004535809) (395918948 : ZMod 1004535809) ((1004535809-1)/(2^3)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (395918948 : ZMod 1004535809) (1 : ZMod 1004535809) (2^3) [false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (395918948 : ZMod 1004535809) ^ (2^(3-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (395918948 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(3-1)) [false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (395918948 : ZMod 1004535809) (181280972 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (8 : ZMod 1004535809) (878968833 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage4 : StageWitness 1004535809 4 where
  root := 691095095
  inverse := 440257849
  normalizer := 941752321
  generator := certPow (3 : ZMod 1004535809) (691095095 : ZMod 1004535809) ((1004535809-1)/(2^4)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (691095095 : ZMod 1004535809) (1 : ZMod 1004535809) (2^4) [false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (691095095 : ZMod 1004535809) ^ (2^(4-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (691095095 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(4-1)) [false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (691095095 : ZMod 1004535809) (440257849 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (16 : ZMod 1004535809) (941752321 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage5 : StageWitness 1004535809 5 where
  root := 67253981
  inverse := 236219887
  normalizer := 973144065
  generator := certPow (3 : ZMod 1004535809) (67253981 : ZMod 1004535809) ((1004535809-1)/(2^5)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (67253981 : ZMod 1004535809) (1 : ZMod 1004535809) (2^5) [false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (67253981 : ZMod 1004535809) ^ (2^(5-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (67253981 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(5-1)) [false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (67253981 : ZMod 1004535809) (236219887 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (32 : ZMod 1004535809) (973144065 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage6 : StageWitness 1004535809 6 where
  root := 89059135
  inverse := 412852222
  normalizer := 988839937
  generator := certPow (3 : ZMod 1004535809) (89059135 : ZMod 1004535809) ((1004535809-1)/(2^6)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (89059135 : ZMod 1004535809) (1 : ZMod 1004535809) (2^6) [false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (89059135 : ZMod 1004535809) ^ (2^(6-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (89059135 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(6-1)) [false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (89059135 : ZMod 1004535809) (412852222 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (64 : ZMod 1004535809) (988839937 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage7 : StageWitness 1004535809 7 where
  root := 337291080
  inverse := 174881506
  normalizer := 996687873
  generator := certPow (3 : ZMod 1004535809) (337291080 : ZMod 1004535809) ((1004535809-1)/(2^7)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (337291080 : ZMod 1004535809) (1 : ZMod 1004535809) (2^7) [false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (337291080 : ZMod 1004535809) ^ (2^(7-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (337291080 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(7-1)) [false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (337291080 : ZMod 1004535809) (174881506 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (128 : ZMod 1004535809) (996687873 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage8 : StageWitness 1004535809 8 where
  root := 317143553
  inverse := 581383828
  normalizer := 1000611841
  generator := certPow (3 : ZMod 1004535809) (317143553 : ZMod 1004535809) ((1004535809-1)/(2^8)) [false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (317143553 : ZMod 1004535809) (1 : ZMod 1004535809) (2^8) [false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (317143553 : ZMod 1004535809) ^ (2^(8-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (317143553 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(8-1)) [false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (317143553 : ZMod 1004535809) (581383828 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (256 : ZMod 1004535809) (1000611841 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage9 : StageWitness 1004535809 9 where
  root := 8295483
  inverse := 870703586
  normalizer := 1002573825
  generator := certPow (3 : ZMod 1004535809) (8295483 : ZMod 1004535809) ((1004535809-1)/(2^9)) [false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (8295483 : ZMod 1004535809) (1 : ZMod 1004535809) (2^9) [false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (8295483 : ZMod 1004535809) ^ (2^(9-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (8295483 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(9-1)) [false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (8295483 : ZMod 1004535809) (870703586 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (512 : ZMod 1004535809) (1002573825 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage10 : StageWitness 1004535809 10 where
  root := 327081633
  inverse := 216733913
  normalizer := 1003554817
  generator := certPow (3 : ZMod 1004535809) (327081633 : ZMod 1004535809) ((1004535809-1)/(2^10)) [false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (327081633 : ZMod 1004535809) (1 : ZMod 1004535809) (2^10) [false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (327081633 : ZMod 1004535809) ^ (2^(10-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (327081633 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(10-1)) [false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (327081633 : ZMod 1004535809) (216733913 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (1024 : ZMod 1004535809) (1003554817 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage11 : StageWitness 1004535809 11 where
  root := 714163887
  inverse := 278605116
  normalizer := 1004045313
  generator := certPow (3 : ZMod 1004535809) (714163887 : ZMod 1004535809) ((1004535809-1)/(2^11)) [false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (714163887 : ZMod 1004535809) (1 : ZMod 1004535809) (2^11) [false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (714163887 : ZMod 1004535809) ^ (2^(11-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (714163887 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(11-1)) [false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (714163887 : ZMod 1004535809) (278605116 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (2048 : ZMod 1004535809) (1004045313 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage12 : StageWitness 1004535809 12 where
  root := 295244910
  inverse := 200320826
  normalizer := 1004290561
  generator := certPow (3 : ZMod 1004535809) (295244910 : ZMod 1004535809) ((1004535809-1)/(2^12)) [false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (295244910 : ZMod 1004535809) (1 : ZMod 1004535809) (2^12) [false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (295244910 : ZMod 1004535809) ^ (2^(12-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (295244910 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(12-1)) [false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (295244910 : ZMod 1004535809) (200320826 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (4096 : ZMod 1004535809) (1004290561 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage13 : StageWitness 1004535809 13 where
  root := 2062645
  inverse := 58507845
  normalizer := 1004413185
  generator := certPow (3 : ZMod 1004535809) (2062645 : ZMod 1004535809) ((1004535809-1)/(2^13)) [false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (2062645 : ZMod 1004535809) (1 : ZMod 1004535809) (2^13) [false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (2062645 : ZMod 1004535809) ^ (2^(13-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (2062645 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(13-1)) [false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (2062645 : ZMod 1004535809) (58507845 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (8192 : ZMod 1004535809) (1004413185 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage14 : StageWitness 1004535809 14 where
  root := 524615618
  inverse := 191870395
  normalizer := 1004474497
  generator := certPow (3 : ZMod 1004535809) (524615618 : ZMod 1004535809) ((1004535809-1)/(2^14)) [false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (524615618 : ZMod 1004535809) (1 : ZMod 1004535809) (2^14) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (524615618 : ZMod 1004535809) ^ (2^(14-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (524615618 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(14-1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (524615618 : ZMod 1004535809) (191870395 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (16384 : ZMod 1004535809) (1004474497 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage15 : StageWitness 1004535809 15 where
  root := 333849333
  inverse := 411091405
  normalizer := 1004505153
  generator := certPow (3 : ZMod 1004535809) (333849333 : ZMod 1004535809) ((1004535809-1)/(2^15)) [false, false, false, false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (333849333 : ZMod 1004535809) (1 : ZMod 1004535809) (2^15) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (333849333 : ZMod 1004535809) ^ (2^(15-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (333849333 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(15-1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (333849333 : ZMod 1004535809) (411091405 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (32768 : ZMod 1004535809) (1004505153 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage16 : StageWitness 1004535809 16 where
  root := 50393163
  inverse := 755911120
  normalizer := 1004520481
  generator := certPow (3 : ZMod 1004535809) (50393163 : ZMod 1004535809) ((1004535809-1)/(2^16)) [false, false, false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (50393163 : ZMod 1004535809) (1 : ZMod 1004535809) (2^16) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (50393163 : ZMod 1004535809) ^ (2^(16-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (50393163 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(16-1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (50393163 : ZMod 1004535809) (755911120 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (65536 : ZMod 1004535809) (1004520481 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage17 : StageWitness 1004535809 17 where
  root := 925609281
  inverse := 816727090
  normalizer := 1004528145
  generator := certPow (3 : ZMod 1004535809) (925609281 : ZMod 1004535809) ((1004535809-1)/(2^17)) [false, false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (925609281 : ZMod 1004535809) (1 : ZMod 1004535809) (2^17) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (925609281 : ZMod 1004535809) ^ (2^(17-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (925609281 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(17-1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (925609281 : ZMod 1004535809) (816727090 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (131072 : ZMod 1004535809) (1004528145 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage18 : StageWitness 1004535809 18 where
  root := 615614863
  inverse := 689146186
  normalizer := 1004531977
  generator := certPow (3 : ZMod 1004535809) (615614863 : ZMod 1004535809) ((1004535809-1)/(2^18)) [false, false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (615614863 : ZMod 1004535809) (1 : ZMod 1004535809) (2^18) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (615614863 : ZMod 1004535809) ^ (2^(18-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (615614863 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(18-1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (615614863 : ZMod 1004535809) (689146186 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (262144 : ZMod 1004535809) (1004531977 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage19 : StageWitness 1004535809 19 where
  root := 862977694
  inverse := 353531124
  normalizer := 1004533893
  generator := certPow (3 : ZMod 1004535809) (862977694 : ZMod 1004535809) ((1004535809-1)/(2^19)) [false, false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (862977694 : ZMod 1004535809) (1 : ZMod 1004535809) (2^19) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (862977694 : ZMod 1004535809) ^ (2^(19-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (862977694 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(19-1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (862977694 : ZMod 1004535809) (353531124 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (524288 : ZMod 1004535809) (1004533893 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage20 : StageWitness 1004535809 20 where
  root := 848723745
  inverse := 97543274
  normalizer := 1004534851
  generator := certPow (3 : ZMod 1004535809) (848723745 : ZMod 1004535809) ((1004535809-1)/(2^20)) [false, true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (848723745 : ZMod 1004535809) (1 : ZMod 1004535809) (2^20) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (848723745 : ZMod 1004535809) ^ (2^(20-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (848723745 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(20-1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (848723745 : ZMod 1004535809) (97543274 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (1048576 : ZMod 1004535809) (1004534851 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stage21 : StageWitness 1004535809 21 where
  root := 702606812
  inverse := 700146880
  normalizer := 1004535330
  generator := certPow (3 : ZMod 1004535809) (702606812 : ZMod 1004535809) ((1004535809-1)/(2^21)) [true, true, true, true, true, false, true, true, true] (by decide) (by decide)
  full := certPow (702606812 : ZMod 1004535809) (1 : ZMod 1004535809) (2^21) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
  half := by
    have halfValue : (702606812 : ZMod 1004535809) ^ (2^(21-1)) = (1004535808 : ZMod 1004535809) :=
      certPow (702606812 : ZMod 1004535809) (1004535808 : ZMod 1004535809) (2^(21-1)) [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true] (by decide) (by decide)
    intro h
    exact (by decide : (1004535808 : ZMod 1004535809) ≠ 1) (halfValue.symm.trans h)
  inverseComputed := certPow (702606812 : ZMod 1004535809) (700146880 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  inverseExact := by decide
  normalizerComputed := certPow (2097152 : ZMod 1004535809) (1004535330 : ZMod 1004535809) (1004535809-2) [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true] (by decide) (by decide)
  normalizerExact := by decide

def lane1Stages : List (Σ b : Nat, StageWitness 1004535809 b) :=
  [⟨1, lane1Stage1⟩,
   ⟨2, lane1Stage2⟩,
   ⟨3, lane1Stage3⟩,
   ⟨4, lane1Stage4⟩,
   ⟨5, lane1Stage5⟩,
   ⟨6, lane1Stage6⟩,
   ⟨7, lane1Stage7⟩,
   ⟨8, lane1Stage8⟩,
   ⟨9, lane1Stage9⟩,
   ⟨10, lane1Stage10⟩,
   ⟨11, lane1Stage11⟩,
   ⟨12, lane1Stage12⟩,
   ⟨13, lane1Stage13⟩,
   ⟨14, lane1Stage14⟩,
   ⟨15, lane1Stage15⟩,
   ⟨16, lane1Stage16⟩,
   ⟨17, lane1Stage17⟩,
   ⟨18, lane1Stage18⟩,
   ⟨19, lane1Stage19⟩,
   ⟨20, lane1Stage20⟩,
   ⟨21, lane1Stage21⟩]

theorem lane1Coverage : lane1Stages.map (fun s => s.1) = List.range' 1 21 := by decide

end Paper9.NTTPrimeLane
#print axioms Paper9.NTTPrimeLane.prime0
#print axioms Paper9.NTTPrimeLane.prime1
#print axioms Paper9.NTTPrimeLane.lane0Stage21
#print axioms Paper9.NTTPrimeLane.lane1Stage21

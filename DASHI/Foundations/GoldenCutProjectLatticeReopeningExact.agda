module DASHI.Foundations.GoldenCutProjectLatticeReopeningExact where

-- Exact coefficient decoder on the original six-axis lattice over Z[phi].
-- Neither physical nor conjugate internal projection loses a lattice
-- point when its full algebraic coefficients are retained. Rounded real
-- coordinates and physical observation precision are different consumers.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _-_; _*_; -_)
import Data.Integer.Properties as IP
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
open import Data.Product using (_,_)
import Data.Integer.Tactic.RingSolver as IntRS
import Tactic.RingSolver.NonReflective as NR
import DASHI.Foundations.IcosahedralSO3RestrictionJ0To35Exact as G
import DASHI.Foundations.GoldenIcosahedralAxisActionExact as A
import DASHI.Foundations.GoldenIcosahedralCutProjectActionExact as C
import DASHI.Foundations.GoldenCutProjectWindowPhasonExact as W
module R = NR IntRS.ring
open R using (Κ; _⊕_; _⊗_; _⊝_; ⊝_)
open W using (Lattice6; lattice)
open A using (V3; vec)

vecCong : ∀ {a b c d e f A₀ B₀ C₀ D₀ E₀ F₀ : ℤ} →
  a ≡ A₀ → b ≡ B₀ → c ≡ C₀ → d ≡ D₀ → e ≡ E₀ → f ≡ F₀ →
  vec (G.phi-int a b) (G.phi-int c d) (G.phi-int e f) ≡
  vec (G.phi-int A₀ B₀) (G.phi-int C₀ D₀) (G.phi-int E₀ F₀)
vecCong refl refl refl refl refl refl = refl

literal : Lattice6 → V3
literal (lattice a b c d e f) =
  vec (G.phi-int (a + ((-[1+ 0 ]) * b)) (e + f))
      (G.phi-int (c + ((-[1+ 0 ]) * d)) (a + b))
      (G.phi-int (e + ((-[1+ 0 ]) * f)) (c + d))

physicalCoefficients : (n : Lattice6) → W.physical n ≡ literal n
physicalCoefficients (lattice a b c d e f) = vecCong
  (R.solve 6 (λ a b c d e f → (((a ⊗ Κ (+ 1)) ⊕ ((b ⊗ Κ (-[1+ 0 ])) ⊕ ((c ⊗ Κ (+ 0)) ⊕ ((d ⊗ Κ (+ 0)) ⊕ ((e ⊗ Κ (+ 0)) ⊕ (f ⊗ Κ (+ 0))))))) , (a ⊕ (Κ (-[1+ 0 ]) ⊗ b)))) refl a b c d e f)
  (R.solve 6 (λ a b c d e f → (((a ⊗ Κ (+ 0)) ⊕ ((b ⊗ Κ (+ 0)) ⊕ ((c ⊗ Κ (+ 0)) ⊕ ((d ⊗ Κ (+ 0)) ⊕ ((e ⊗ Κ (+ 1)) ⊕ (f ⊗ Κ (+ 1))))))) , (e ⊕ f))) refl a b c d e f)
  (R.solve 6 (λ a b c d e f → (((a ⊗ Κ (+ 0)) ⊕ ((b ⊗ Κ (+ 0)) ⊕ ((c ⊗ Κ (+ 1)) ⊕ ((d ⊗ Κ (-[1+ 0 ])) ⊕ ((e ⊗ Κ (+ 0)) ⊕ (f ⊗ Κ (+ 0))))))) , (c ⊕ (Κ (-[1+ 0 ]) ⊗ d)))) refl a b c d e f)
  (R.solve 6 (λ a b c d e f → (((a ⊗ Κ (+ 1)) ⊕ ((b ⊗ Κ (+ 1)) ⊕ ((c ⊗ Κ (+ 0)) ⊕ ((d ⊗ Κ (+ 0)) ⊕ ((e ⊗ Κ (+ 0)) ⊕ (f ⊗ Κ (+ 0))))))) , (a ⊕ b))) refl a b c d e f)
  (R.solve 6 (λ a b c d e f → (((a ⊗ Κ (+ 0)) ⊕ ((b ⊗ Κ (+ 0)) ⊕ ((c ⊗ Κ (+ 0)) ⊕ ((d ⊗ Κ (+ 0)) ⊕ ((e ⊗ Κ (+ 1)) ⊕ (f ⊗ Κ (-[1+ 0 ]))))))) , (e ⊕ (Κ (-[1+ 0 ]) ⊗ f)))) refl a b c d e f)
  (R.solve 6 (λ a b c d e f → (((a ⊗ Κ (+ 0)) ⊕ ((b ⊗ Κ (+ 0)) ⊕ ((c ⊗ Κ (+ 1)) ⊕ ((d ⊗ Κ (+ 1)) ⊕ ((e ⊗ Κ (+ 0)) ⊕ (f ⊗ Κ (+ 0))))))) , (c ⊕ d))) refl a b c d e f)

internalConjugate : (n : Lattice6) → W.internal n ≡ C.conjugateV (literal n)
internalConjugate (lattice a b c d e f) = vecCong
  (R.solve 6 (λ a b c d e f → (((a ⊗ Κ (+ 1)) ⊕ ((b ⊗ Κ (-[1+ 0 ])) ⊕ ((c ⊗ Κ (+ 0)) ⊕ ((d ⊗ Κ (+ 0)) ⊕ ((e ⊗ Κ (+ 1)) ⊕ (f ⊗ Κ (+ 1))))))) , ((a ⊕ (Κ (-[1+ 0 ]) ⊗ b)) ⊕ (e ⊕ f)))) refl a b c d e f)
  (R.solve 6 (λ a b c d e f → (((a ⊗ Κ (+ 0)) ⊕ ((b ⊗ Κ (+ 0)) ⊕ ((c ⊗ Κ (+ 0)) ⊕ ((d ⊗ Κ (+ 0)) ⊕ ((e ⊗ Κ (-[1+ 0 ])) ⊕ (f ⊗ Κ (-[1+ 0 ]))))))) , (⊝ (e ⊕ f)))) refl a b c d e f)
  (R.solve 6 (λ a b c d e f → (((a ⊗ Κ (+ 1)) ⊕ ((b ⊗ Κ (+ 1)) ⊕ ((c ⊗ Κ (+ 1)) ⊕ ((d ⊗ Κ (-[1+ 0 ])) ⊕ ((e ⊗ Κ (+ 0)) ⊕ (f ⊗ Κ (+ 0))))))) , ((c ⊕ (Κ (-[1+ 0 ]) ⊗ d)) ⊕ (a ⊕ b)))) refl a b c d e f)
  (R.solve 6 (λ a b c d e f → (((a ⊗ Κ (-[1+ 0 ])) ⊕ ((b ⊗ Κ (-[1+ 0 ])) ⊕ ((c ⊗ Κ (+ 0)) ⊕ ((d ⊗ Κ (+ 0)) ⊕ ((e ⊗ Κ (+ 0)) ⊕ (f ⊗ Κ (+ 0))))))) , (⊝ (a ⊕ b)))) refl a b c d e f)
  (R.solve 6 (λ a b c d e f → (((a ⊗ Κ (+ 0)) ⊕ ((b ⊗ Κ (+ 0)) ⊕ ((c ⊗ Κ (+ 1)) ⊕ ((d ⊗ Κ (+ 1)) ⊕ ((e ⊗ Κ (+ 1)) ⊕ (f ⊗ Κ (-[1+ 0 ]))))))) , ((e ⊕ (Κ (-[1+ 0 ]) ⊗ f)) ⊕ (c ⊕ d)))) refl a b c d e f)
  (R.solve 6 (λ a b c d e f → (((a ⊗ Κ (+ 0)) ⊕ ((b ⊗ Κ (+ 0)) ⊕ ((c ⊗ Κ (-[1+ 0 ])) ⊕ ((d ⊗ Κ (-[1+ 0 ])) ⊕ ((e ⊗ Κ (+ 0)) ⊕ (f ⊗ Κ (+ 0))))))) , (⊝ (c ⊕ d)))) refl a b c d e f)

decodeTwice : V3 → Lattice6
decodeTwice (vec (G.phi-int a b) (G.phi-int c d) (G.phi-int e f)) =
  lattice (d + a) (d - a) (f + c) (f - c) (b + e) (b - e)

twice : Lattice6 → Lattice6
twice (lattice a b c d e f) =
  lattice ((+ 2) * a) ((+ 2) * b) ((+ 2) * c) ((+ 2) * d) ((+ 2) * e) ((+ 2) * f)

latticeCong : ∀ {a b c d e f A₀ B₀ C₀ D₀ E₀ F₀ : ℤ} →
  a ≡ A₀ → b ≡ B₀ → c ≡ C₀ → d ≡ D₀ → e ≡ E₀ → f ≡ F₀ →
  lattice a b c d e f ≡ lattice A₀ B₀ C₀ D₀ E₀ F₀
latticeCong refl refl refl refl refl refl = refl

literalDecode : (n : Lattice6) → decodeTwice (literal n) ≡ twice n
literalDecode (lattice a b c d e f) = latticeCong
  (R.solve 6 (λ a b c d e f → (((a ⊕ b) ⊕ (a ⊕ (Κ (-[1+ 0 ]) ⊗ b))) , (Κ (+ 2) ⊗ a))) refl a b c d e f)
  (R.solve 6 (λ a b c d e f → (((a ⊕ b) ⊝ (a ⊕ (Κ (-[1+ 0 ]) ⊗ b))) , (Κ (+ 2) ⊗ b))) refl a b c d e f)
  (R.solve 6 (λ a b c d e f → (((c ⊕ d) ⊕ (c ⊕ (Κ (-[1+ 0 ]) ⊗ d))) , (Κ (+ 2) ⊗ c))) refl a b c d e f)
  (R.solve 6 (λ a b c d e f → (((c ⊕ d) ⊝ (c ⊕ (Κ (-[1+ 0 ]) ⊗ d))) , (Κ (+ 2) ⊗ d))) refl a b c d e f)
  (R.solve 6 (λ a b c d e f → (((e ⊕ f) ⊕ (e ⊕ (Κ (-[1+ 0 ]) ⊗ f))) , (Κ (+ 2) ⊗ e))) refl a b c d e f)
  (R.solve 6 (λ a b c d e f → (((e ⊕ f) ⊝ (e ⊕ (Κ (-[1+ 0 ]) ⊗ f))) , (Κ (+ 2) ⊗ f))) refl a b c d e f)

physicalReopens : (n : Lattice6) → decodeTwice (W.physical n) ≡ twice n
physicalReopens n = trans (cong decodeTwice (physicalCoefficients n)) (literalDecode n)

doubleConjugate : (v : V3) → C.conjugateV (C.conjugateV v) ≡ v
doubleConjugate (vec (G.phi-int a b) (G.phi-int c d) (G.phi-int e f)) = vecCong
  (R.solve 2 (λ a b → (((a ⊕ b) ⊕ (⊝ b)) , a)) refl a b)
  (R.solve 2 (λ a b → ((⊝ (⊝ b)) , b)) refl a b)
  (R.solve 2 (λ a b → (((a ⊕ b) ⊕ (⊝ b)) , a)) refl c d)
  (R.solve 2 (λ a b → ((⊝ (⊝ b)) , b)) refl c d)
  (R.solve 2 (λ a b → (((a ⊕ b) ⊕ (⊝ b)) , a)) refl e f)
  (R.solve 2 (λ a b → ((⊝ (⊝ b)) , b)) refl e f)

internalReopens : (n : Lattice6) → decodeTwice (C.conjugateV (W.internal n)) ≡ twice n
internalReopens n =
  trans (cong (λ v → decodeTwice (C.conjugateV v)) (internalConjugate n))
    (trans (cong decodeTwice (doubleConjugate (literal n))) (literalDecode n))

twiceInjective : (a b : Lattice6) → twice a ≡ twice b → a ≡ b
twiceInjective u@(lattice a b c d e f) v@(lattice j k l m n p) eq =
  latticeCong
    (IP.*-cancelˡ-≡ (+ 2) a j (λ ()) (cong W.Lattice6.n0 eq))
    (IP.*-cancelˡ-≡ (+ 2) b k (λ ()) (cong W.Lattice6.n1 eq))
    (IP.*-cancelˡ-≡ (+ 2) c l (λ ()) (cong W.Lattice6.n2 eq))
    (IP.*-cancelˡ-≡ (+ 2) d m (λ ()) (cong W.Lattice6.n3 eq))
    (IP.*-cancelˡ-≡ (+ 2) e n (λ ()) (cong W.Lattice6.n4 eq))
    (IP.*-cancelˡ-≡ (+ 2) f p (λ ()) (cong W.Lattice6.n5 eq))

physicalInjective : (a b : Lattice6) → W.physical a ≡ W.physical b → a ≡ b
physicalInjective a b h = twiceInjective a b
  (trans (sym (physicalReopens a)) (trans (cong decodeTwice h) (physicalReopens b)))

internalInjective : (a b : Lattice6) → W.internal a ≡ W.internal b → a ≡ b
internalInjective a b h = twiceInjective a b
  (trans (sym (internalReopens a))
    (trans (cong (λ v → decodeTwice (C.conjugateV v)) h) (internalReopens b)))

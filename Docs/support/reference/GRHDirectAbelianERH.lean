import Main
import AbelianERH
import Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.ClassFieldRamification.KwHom

/-! Only finite abelian extensions of Q, not arbitrary Hecke L-functions
or elliptic curve L-functions. Isolated 4.36 source only. -/
namespace Dashi.GRHDirectAbelianERH

theorem cyclotomic : AbelianERH.CyclotomicERHStatement :=
  AbelianERH.cyclotomicERH_of_GRH _root_.LFunction_eq_zero_re

theorem abelian : AbelianERH.AbelianERHStatement :=
  AbelianERH.abelianERH_of_GRH _root_.LFunction_eq_zero_re UpperTheory.V.CF.kwHom

#print axioms cyclotomic
#print axioms abelian

end Dashi.GRHDirectAbelianERH

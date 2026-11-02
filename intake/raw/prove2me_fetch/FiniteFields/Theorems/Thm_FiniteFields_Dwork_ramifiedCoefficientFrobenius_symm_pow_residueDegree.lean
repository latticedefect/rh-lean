import Mathlib
import Definitions.Def_FiniteFields_Dwork_NuclearOperator

open Filter Topology
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]
attribute [local instance] FiniteFields.Dwork.dw5bResiduePrimeAlgebra

theorem FiniteFields.Dwork.ramifiedCoefficientFrobenius_symm_pow_residueDegree (x : DworkCyclotomicField k p) :
    (ramifiedCoefficientFrobenius k p).symm^[Module.finrank (ZMod p) k] x = x := by sorry

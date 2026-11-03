import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_NuclearOperator
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_Dwork_ramifiedCoefficientFrobenius_symm_pow_residueDegree

open Filter Topology
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]
attribute [local instance] FiniteFields.Dwork.dw5bResiduePrimeAlgebra

theorem FiniteFields.Dwork.ramifiedCoefficientFrobenius_symm_pow_residueDegree (x : DworkCyclotomicField k p) :
    (ramifiedCoefficientFrobenius k p).symm^[Module.finrank (ZMod p) k] x = x := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_Dwork_ramifiedCoefficientFrobenius_symm_pow_residueDegree.solution

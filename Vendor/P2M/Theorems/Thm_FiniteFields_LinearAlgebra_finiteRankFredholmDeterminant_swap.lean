import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_TraceFormula
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_LinearAlgebra_finiteRankFredholmDeterminant_swap

open Module Polynomial PowerSeries
open FiniteFields.LinearAlgebra
universe u v w
variable {R : Type u} {M : Type v} [CommRing R]
variable [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
variable {N : Type w} [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]

theorem FiniteFields.LinearAlgebra.finiteRankFredholmDeterminant_swap (a : M →ₗ[R] N) (b : N →ₗ[R] M) :
    finiteRankFredholmDeterminant a b = finiteRankFredholmDeterminant b a := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_LinearAlgebra_finiteRankFredholmDeterminant_swap.solution

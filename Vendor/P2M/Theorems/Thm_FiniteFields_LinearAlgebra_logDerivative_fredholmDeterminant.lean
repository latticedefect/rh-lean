import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_TraceFormula
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_LinearAlgebra_logDerivative_fredholmDeterminant

open Module Polynomial PowerSeries
open FiniteFields.LinearAlgebra
universe u v w
variable {R : Type u} {M : Type v} [CommRing R]
variable [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

theorem FiniteFields.LinearAlgebra.logDerivative_fredholmDeterminant (u : Module.End R M)
    {ι : Type w} [Fintype ι] [DecidableEq ι] (b : Basis ι R M) :
    fredholmLogDerivative u =
      ((Matrix.trace
          ((1 - (X : R[X]) • (LinearMap.toMatrix b b u).map Polynomial.C).adjugate *
            (LinearMap.toMatrix b b u).map Polynomial.C) : R[X]) : R⟦X⟧) *
        PowerSeries.invOfUnit (fredholmDeterminant u : R⟦X⟧) 1 := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_LinearAlgebra_logDerivative_fredholmDeterminant.solution

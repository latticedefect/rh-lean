import Mathlib
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
set_option autoImplicit false
noncomputable section
namespace WeilDefect.WDT13
/-- The original native canonical ring inverse. -/
def operatorInverse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) : E →L[ℂ] E := Ring.inverse T
end WeilDefect.WDT13
namespace WeilDefect.MarkerStability
open WeilDefect.WDT13
variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
def selectedCost (A : H →L[ℂ] H) (N : K →L[ℂ] H) : K →L[ℂ] K :=
  N.adjoint ∘L operatorInverse A ∘L N
def marker (A : H →L[ℂ] H) (N : K →L[ℂ] H) : K →L[ℂ] K :=
  operatorInverse (1 + selectedCost A N)
end WeilDefect.MarkerStability

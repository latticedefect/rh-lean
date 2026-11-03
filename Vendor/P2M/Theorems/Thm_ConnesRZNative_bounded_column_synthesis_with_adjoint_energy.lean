import Mathlib
import P2M.Util
import Vendor.P2M.Sol.S_ConnesRZNative_bounded_column_synthesis_with_adjoint_energy
open scoped BigOperators InnerProductSpace lp ENNReal Classical

theorem ConnesRZNative.bounded_column_synthesis_with_adjoint_energy {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : ι → H) (hv : Summable (fun i => ‖v i‖ ^ 2)) :
    ∃ S : ℓ²(ι, ℂ) →L[ℂ] H,
      (∀ u, S u = ∑' i, u i • v i) ∧
      (∀ i, S (lp.single 2 i (1 : ℂ)) = v i) ∧
      (∀ h i, (ContinuousLinearMap.adjoint S) h i = ⟪v i, h⟫_ℂ) ∧
      (∀ h, ‖(ContinuousLinearMap.adjoint S) h‖ ^ 2 = ∑' i, ‖⟪v i, h⟫_ℂ‖ ^ 2) ∧
      ‖S‖ ^ 2 ≤ ∑' i, ‖v i‖ ^ 2 ∧
      (∀ T : ℓ²(ι, ℂ) →L[ℂ] H,
        (∀ i, T (lp.single 2 i (1 : ℂ)) = v i) → T = S) := by p2m_exact_reverting @_root_.P2MW.S_ConnesRZNative_bounded_column_synthesis_with_adjoint_energy.solution


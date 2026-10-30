-- NEW statement (no source declaration): written 2026-10-29, plan dag/plans/2026-10-29_closing_shot.md §7
-- (Tom: "try it in lean it will prove", Route 1 positivity transport); statement only, by sorry; proof in the plan.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_transport
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.InnerProductSpace.Adjoint

open scoped InnerProductSpace

namespace RH.Shot

/-- **Positivity transport (Route 1).** A norm limit of self-adjoint operators that are each `≥ 1/4` is self-adjoint and `≥ 1/4`. -/
@[blueprint "thm:shot-transport"]
theorem transport {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : ℕ → E →L[ℂ] E) (Alim : E →L[ℂ] E) (hlim : Filter.Tendsto A Filter.atTop (nhds Alim))
    (hsa : ∀ n, IsSelfAdjoint (A n)) (hpos : ∀ n v, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, A n v⟫_ℂ).re) :
    IsSelfAdjoint Alim ∧ ∀ v, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, Alim v⟫_ℂ).re := by p2m_exact_reverting @P2MW.S_RH_Shot_transport.solution

end RH.Shot

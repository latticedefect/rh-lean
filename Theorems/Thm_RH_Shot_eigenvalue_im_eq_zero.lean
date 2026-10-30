-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_closing_shot.md §3
-- (Tom: "we have so much for HSA", "put it in lean it will work"); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_eigenvalue_im_eq_zero
import Definitions.Def_RH_HilbertPolya_Tower
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace RH.Shot

/-- **An eigenvalue of a self-adjoint operator is real.** -/
@[blueprint "thm:shot-eigenvalue-im-eq-zero"]
theorem eigenvalue_im_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) {μ : ℂ} {v : E} (hv : v ≠ 0) (hAv : A v = μ • v) :
    μ.im = 0 := by p2m_exact_reverting @P2MW.S_RH_Shot_eigenvalue_im_eq_zero.solution

end RH.Shot

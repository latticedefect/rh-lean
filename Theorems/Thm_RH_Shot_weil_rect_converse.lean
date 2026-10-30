-- NEW statement (no source declaration): written 2026-10-29, plan dag/plans/2026-10-29_closing_shot.md §12
-- (Lemma R tidy: the converse and the zero symmetry); statement only, by sorry; proof in the plan.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_weil_rect_converse
import Definitions.Def_RH_Shot_Xi
import Definitions.Def_RH_Shot_TestH

open Complex RH.ArgumentPrinciple

namespace RH.Shot

/-- **Weil's criterion, converse.** If every zero of ξ in the rectangle is on the line, the explicit-formula pairing is
`≥ 0` for every polynomial test function. -/
@[blueprint "thm:shot-weil-rect-converse"]
theorem weil_rect_converse {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0)
    (hline : ∀ ρ ∈ rect z w, xi ρ = 0 → ρ.re = 1 / 2) (p : Polynomial ℂ) :
    0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re := by p2m_exact_reverting @P2MW.S_RH_Shot_weil_rect_converse.solution

end RH.Shot

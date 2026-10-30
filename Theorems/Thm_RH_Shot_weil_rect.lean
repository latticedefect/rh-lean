-- NEW statement (no source declaration): written 2026-10-29, plan dag/plans/2026-10-29_closing_shot.md §11
-- (Tom: "yes tie it together"); statement only, by sorry; proof in the plan.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_weil_rect
import Definitions.Def_RH_Shot_Xi
import Definitions.Def_RH_Shot_TestH
import Theorems.Thm_RH_ArgumentPrinciple_two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire

open Complex RH.ArgumentPrinciple

namespace RH.Shot

/-- **Weil's criterion for ζ on a rectangle.** Explicit-formula pairing ≥ 0 for every polynomial test function ⟹ every
zero of ξ in the rectangle has real part `1/2`. -/
@[blueprint "thm:shot-weil-rect"]
theorem weil_rect {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0)
    (hsym : ∀ ρ ∈ rect z w, xi ρ = 0 → (1 - starRingEnd ℂ ρ) ∈ rect z w ∧ xi (1 - starRingEnd ℂ ρ) = 0)
    (hpos : ∀ p : Polynomial ℂ,
      0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re)
    {ρ : ℂ} (hρ : ρ ∈ rect z w) (hz : xi ρ = 0) : ρ.re = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_Shot_weil_rect.solution

end RH.Shot

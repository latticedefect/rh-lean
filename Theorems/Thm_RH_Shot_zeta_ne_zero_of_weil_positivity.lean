-- NEW statement (no source declaration): written 2026-10-29, plan dag/plans/2026-10-29_closing_shot.md §11
-- (Tom: "yes tie it together"); statement only, by sorry; proof in the plan.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_zeta_ne_zero_of_weil_positivity
import Definitions.Def_RH_Shot_Xi
import Definitions.Def_RH_Shot_TestH
import Theorems.Thm_RH_ArgumentPrinciple_two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire

open Complex RH.ArgumentPrinciple

namespace RH.Shot

/-- **Weil positivity on rectangles gives the root's leaf.** -/
@[blueprint "thm:shot-zeta-ne-zero-of-weil-positivity"]
theorem zeta_ne_zero_of_weil_positivity
    (hW : ∀ s : ℂ, xi s = 0 → 1 / 2 < s.re → ∃ z w : ℂ, z.re ≤ w.re ∧ z.im ≤ w.im ∧ s ∈ rect z w ∧
      (∀ u ∈ bdry z w, xi u ≠ 0) ∧
      (∀ ρ ∈ rect z w, xi ρ = 0 → (1 - starRingEnd ℂ ρ) ∈ rect z w ∧ xi (1 - starRingEnd ℂ ρ) = 0) ∧
      ∀ p : Polynomial ℂ,
      0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Shot_zeta_ne_zero_of_weil_positivity.solution

end RH.Shot

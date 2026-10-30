-- NEW statement (no source declaration): written 2026-10-29, plan dag/plans/2026-10-29_closing_shot.md §10
-- (Tom: "we know what it should be and already have it"); statement only, by sorry; proof in the plan.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_zeta_explicit_formula_rect
import Definitions.Def_RH_Shot_Xi
import Theorems.Thm_RH_ArgumentPrinciple_two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire

open Complex RH.ArgumentPrinciple

namespace RH.Shot

/-- **ζ's explicit formula, zero side, from the sealed argument principle.** `(2πi)⁻¹ ∮ h · ξ'/ξ = Σ_ρ ord_ρ(ξ) h(ρ)`
over any rectangle whose boundary avoids the zeros of ξ, for `h` holomorphic on it. -/
@[blueprint "thm:shot-zeta-explicit-formula-rect"]
theorem zeta_explicit_formula_rect {h : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0) (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x)
    (hdiff : Differentiable ℂ xi) (hne : ∃ s, xi s ≠ 0) :
    (2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => h s * logDeriv xi s) z w =
      ∑ ρ ∈ (finite_zeros_rect hdiff hne z w).toFinset, (analyticOrderNatAt xi ρ : ℂ) * h ρ := by p2m_exact_reverting @P2MW.S_RH_Shot_zeta_explicit_formula_rect.solution

end RH.Shot

import Definitions.Def_RH_Shot_Xi
import Theorems.Thm_RH_ArgumentPrinciple_two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire

open Complex RH.ArgumentPrinciple

namespace RH.Shot

theorem zeta_explicit_formula_rect {h : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0) (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x)
    (hdiff : Differentiable ℂ xi) (hne : ∃ s, xi s ≠ 0) :
    (2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => h s * logDeriv xi s) z w =
      ∑ ρ ∈ (finite_zeros_rect hdiff hne z w).toFinset, (analyticOrderNatAt xi ρ : ℂ) * h ρ :=
  two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire hdiff hne hre him hbd hh

end RH.Shot

#print axioms RH.Shot.zeta_explicit_formula_rect

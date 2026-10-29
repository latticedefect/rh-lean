-- NEW definition (no source): written 2026-10-29, plan dag/plans/2026-10-29_closing_shot.md §10. Def bundle Def_RH_Shot_Xi: xi.
import Architect
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Theorems.Thm_RH_ArgumentPrinciple_two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire

open Complex RH.ArgumentPrinciple

namespace RH.Shot

/-- **ζ's entire completion** `ξ(s) = s(s − 1)Λ₀(s) + 1`. -/
noncomputable def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

end RH.Shot

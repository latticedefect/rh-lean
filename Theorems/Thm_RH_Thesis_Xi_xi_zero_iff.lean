-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/Xi.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Xi.lean @ new-physics d2df593fa; namespaces renamed) :: RiemannHypothesis.Xi.xi_zero_iff
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/Xi.lean; laid out at the pin as module Plans.Nov01.Xi = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Xi_xi_zero_iff
import Definitions.Def_RH_Thesis_Xi
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Data.Complex.Basic

namespace RH.Thesis.Xi

section
open Complex

/-- **The zeros of ξ are exactly the nontrivial zeros of ζ** (Γℝ never
vanishes; ζ's trivial zeros are cancelled; the pole factors are cleared
by `s(s−1)/2`). -/
@[blueprint "thm:thesis-xi-xi-zero-iff"]
theorem xi_zero_iff (ρ : ℂ) : xi ρ = 0 ↔ IsNontrivialZero ρ := by p2m_exact_reverting @P2MW.S_RH_Thesis_Xi_xi_zero_iff.solution

end

end RH.Thesis.Xi

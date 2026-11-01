-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/Reflection.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/Reflection.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.Reflection.reflect_involutive
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/Reflection.lean; laid out at the pin as module Plans.Nov01.Reflection = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Reflection_reflect_involutive
import Definitions.Def_RH_Thesis_Reflection
import Mathlib.Data.Complex.Basic

namespace RH.Thesis.Reflection

section
open Complex
open scoped ComplexConjugate

@[blueprint "thm:thesis-reflection-reflect-involutive"]
theorem reflect_involutive (s : ℂ) : reflect (reflect s) = s := by p2m_exact_reverting @P2MW.S_RH_Thesis_Reflection_reflect_involutive.solution

end

end RH.Thesis.Reflection

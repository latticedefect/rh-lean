-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/Reflection.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/Reflection.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.Reflection.reflect_fixed_iff
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/Reflection.lean; laid out at the pin as module Plans.Nov01.Reflection = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Reflection_reflect_fixed_iff
import Definitions.Def_RH_Thesis_Reflection
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Thesis.Reflection

section
open Complex
open scoped ComplexConjugate

/-- The fixed set of the reflection is exactly the critical line. -/
@[blueprint "thm:thesis-reflection-reflect-fixed-iff"]
theorem reflect_fixed_iff (s : ℂ) : reflect s = s ↔ s.re = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Reflection_reflect_fixed_iff.solution

end

end RH.Thesis.Reflection

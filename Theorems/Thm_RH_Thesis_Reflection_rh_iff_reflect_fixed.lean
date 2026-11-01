-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/Reflection.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/Reflection.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.Reflection.rh_iff_reflect_fixed
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/Reflection.lean; laid out at the pin as module Plans.Nov01.Reflection = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Reflection_rh_iff_reflect_fixed
import Definitions.Def_RH_Thesis_Reflection
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Data.Complex.Basic

namespace RH.Thesis.Reflection

section
open Complex
open scoped ComplexConjugate

/-- **RH is a fixed-point statement.** The Riemann Hypothesis holds if and only if the
reflection `s ↦ 1 - conj s` — a proved involution of the nontrivial zero set — has no free
orbits there: every zero is fixed, none is half of a mirror pair. -/
@[blueprint "thm:thesis-reflection-rh-iff-reflect-fixed"]
theorem rh_iff_reflect_fixed :
    RH.Thesis.RiemannHypothesis ↔
      ∀ s : ℂ, RH.Thesis.IsNontrivialZero s → reflect s = s := by p2m_exact_reverting @P2MW.S_RH_Thesis_Reflection_rh_iff_reflect_fixed.solution

end

end RH.Thesis.Reflection

-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/Reflection.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/Reflection.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.Reflection.isNontrivialZero_reflect
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/Reflection.lean; laid out at the pin as module Plans.Nov01.Reflection = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Reflection_isNontrivialZero_reflect
import Definitions.Def_RH_Thesis_Reflection
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Data.Complex.Basic

namespace RH.Thesis.Reflection

section
open Complex
open scoped ComplexConjugate

/-- **The zero set is invariant under the reflection** — unconditional: the conjugation symmetry
of `ξ` (`Xi.xi_conj`) composed with the functional equation (`xi_one_sub`). -/
@[blueprint "thm:thesis-reflection-isnontrivialzero-reflect"]
theorem isNontrivialZero_reflect {s : ℂ} (hs : RH.Thesis.IsNontrivialZero s) :
    RH.Thesis.IsNontrivialZero (reflect s) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Reflection_isNontrivialZero_reflect.solution

end

end RH.Thesis.Reflection

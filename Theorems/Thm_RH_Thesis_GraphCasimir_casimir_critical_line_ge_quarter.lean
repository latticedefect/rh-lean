-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/GraphCasimir.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/GraphCasimir.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.GraphCasimir.casimir_critical_line_ge_quarter
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/GraphCasimir.lean; laid out at the pin as module Plans.Nov01.GraphCasimir = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GraphCasimir_casimir_critical_line_ge_quarter
import Definitions.Def_RH_Thesis_GraphCasimir
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Thesis.GraphCasimir

noncomputable section
open Complex
open scoped Real

/-- **The floor.** On the critical line the Casimir is real and at least `¼`, with equality exactly
at the centre `τ = 0`. Frequency-independent — this is A4. -/
@[blueprint "thm:thesis-graphcasimir-casimir-critical-line-ge-quarter"]
theorem casimir_critical_line_ge_quarter (τ : ℝ) :
    (1 / 4 : ℝ) ≤ (casimir (1 / 2 + (τ : ℂ) * I)).re ∧
      (casimir (1 / 2 + (τ : ℂ) * I)).im = 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_GraphCasimir_casimir_critical_line_ge_quarter.solution

end

end RH.Thesis.GraphCasimir

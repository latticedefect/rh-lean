-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/MoebiusDoor.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/MoebiusDoor.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.MoebiusDoor.mertens_abs_le
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/MoebiusDoor.lean; laid out at the pin as module Plans.Nov01.MoebiusDoor = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_MoebiusDoor_mertens_abs_le
import Definitions.Def_RH_Thesis_MoebiusDoor
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis.MoebiusDoor

noncomputable section
open Complex Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius

/-- The trivial bound `|M(x)| ≤ x` (each `|μ(n)| ≤ 1`). -/
@[blueprint "thm:thesis-moebiusdoor-mertens-abs-le"]
theorem mertens_abs_le {x : ℝ} (hx : 1 ≤ x) : |(mertens x : ℝ)| ≤ x := by p2m_exact_reverting @P2MW.S_RH_Thesis_MoebiusDoor_mertens_abs_le.solution

end

end RH.Thesis.MoebiusDoor

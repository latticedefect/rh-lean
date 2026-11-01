-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/GraphCasimir.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/GraphCasimir.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.GraphCasimir.cosh_half_log
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/GraphCasimir.lean; laid out at the pin as module Plans.Nov01.GraphCasimir = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GraphCasimir_cosh_half_log
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Thesis.GraphCasimir

noncomputable section
open Complex
open scoped Real

/-- **`cosh(½ log q) = (q+1)/(2√q)`** for `q > 0` — the identity behind the photon's zero mode. -/
@[blueprint "thm:thesis-graphcasimir-cosh-half-log"]
theorem cosh_half_log {q : ℝ} (hq : 0 < q) :
    Real.cosh (Real.log q / 2) = (q + 1) / (2 * Real.sqrt q) := by p2m_exact_reverting @P2MW.S_RH_Thesis_GraphCasimir_cosh_half_log.solution

end

end RH.Thesis.GraphCasimir

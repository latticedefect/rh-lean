-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/MoebiusDoor.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/MoebiusDoor.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.MoebiusDoor.riemannZeta_ne_zero_of_half_lt_re
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/MoebiusDoor.lean; laid out at the pin as module Plans.Nov01.MoebiusDoor = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_MoebiusDoor_riemannZeta_ne_zero_of_half_lt_re
import Definitions.Def_RH_Thesis_MoebiusDoor
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis.MoebiusDoor

noncomputable section
open Complex Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius

/-- **No zeros of `ζ` in `½ < Re s < 1` under `MertensSqrt`.** -/
@[blueprint "thm:thesis-moebiusdoor-riemannzeta-ne-zero-of-half-lt-re"]
theorem riemannZeta_ne_zero_of_half_lt_re (h : MertensSqrt) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s.re < 1) :
    riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_MoebiusDoor_riemannZeta_ne_zero_of_half_lt_re.solution

end

end RH.Thesis.MoebiusDoor

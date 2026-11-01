-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/MoebiusDoor.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/MoebiusDoor.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.MoebiusDoor.moebiusIntegral_eq_LSeries
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/MoebiusDoor.lean; laid out at the pin as module Plans.Nov01.MoebiusDoor = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_MoebiusDoor_moebiusIntegral_eq_LSeries
import Definitions.Def_RH_Thesis_MoebiusDoor
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis.MoebiusDoor

noncomputable section
open Complex Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius

/-- For `Re s > 1` the integral representation agrees with the L-series of `μ`
(`x → ∞` in `abel_moebius`; the boundary term is `O(x^{1 - Re s}) → 0` by `mertens_abs_le`). -/
@[blueprint "thm:thesis-moebiusdoor-moebiusintegral-eq-lseries"]
theorem moebiusIntegral_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    moebiusIntegral s = LSeries (fun n => (μ n : ℂ)) s := by p2m_exact_reverting @P2MW.S_RH_Thesis_MoebiusDoor_moebiusIntegral_eq_LSeries.solution

end

end RH.Thesis.MoebiusDoor

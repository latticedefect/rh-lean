-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/MoebiusDoor.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/MoebiusDoor.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.MoebiusDoor.zeta_mul_moebiusIntegral_eq_one
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/MoebiusDoor.lean; laid out at the pin as module Plans.Nov01.MoebiusDoor = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_MoebiusDoor_zeta_mul_moebiusIntegral_eq_one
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

/-- `ζ(s) · F(s) = 1` on `{Re s > ½} \ {1}`: true on `Re s > 1` by
`LSeries_zeta_mul_Lseries_moebius`, extended by the identity theorem. To avoid proving
preconnectedness of the punctured half-plane `{Re s > ½} \ {1}` (a genuine topological fact but
awkward to formalize directly), the extension goes through two convex open half-plane pieces
`Vp := {Re s>½, Im s>0}` and `Vm := {Re s>½, Im s<0}` (each excludes `1` automatically since
`Im 1 = 0`, and each is preconnected being convex), and a continuity argument along
`s + i/n → s` for the remaining real-axis case `Im s = 0`. -/
@[blueprint "thm:thesis-moebiusdoor-zeta-mul-moebiusintegral-eq-one"]
theorem zeta_mul_moebiusIntegral_eq_one (h : MertensSqrt) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s * moebiusIntegral s = 1 := by p2m_exact_reverting @P2MW.S_RH_Thesis_MoebiusDoor_zeta_mul_moebiusIntegral_eq_one.solution

end

end RH.Thesis.MoebiusDoor

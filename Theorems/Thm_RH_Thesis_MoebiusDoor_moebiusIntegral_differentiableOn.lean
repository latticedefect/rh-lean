-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/MoebiusDoor.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/MoebiusDoor.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.MoebiusDoor.moebiusIntegral_differentiableOn
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/MoebiusDoor.lean; laid out at the pin as module Plans.Nov01.MoebiusDoor = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_MoebiusDoor_moebiusIntegral_differentiableOn
import Definitions.Def_RH_Thesis_MoebiusDoor
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.MoebiusDoor

noncomputable section
open Complex Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius

/-- Under `MertensSqrt`, `F` is holomorphic on `Re s > ½`: write `F(s) = s · mellin mf (-s)` and
apply `mellin_differentiableAt_of_isBigO_rpow` (`mf = O(t^{1/2+ε})` at `∞` from `MertensSqrt ε`
with `ε` chosen so `1/2 + ε < Re s₀`; `mf = O(t^{-b})` near `0` trivially, since `mf` vanishes
there), then compose with `s ↦ -s` and multiply by `id` (product rule). -/
@[blueprint "thm:thesis-moebiusdoor-moebiusintegral-differentiableon"]
theorem moebiusIntegral_differentiableOn (h : MertensSqrt) :
    DifferentiableOn ℂ moebiusIntegral {s : ℂ | 1 / 2 < s.re} := by p2m_exact_reverting @P2MW.S_RH_Thesis_MoebiusDoor_moebiusIntegral_differentiableOn.solution

end

end RH.Thesis.MoebiusDoor

-- GENERATED statement from intake/raw/plans_2026-11-03/screw/Screw.lean@7865a33b (whole file; commit 7865a33b, Suzuki: RH iff Psi >= 0) :: RH.Plans.Screw.arch_series
-- (intake copy intake/raw/plans_2026-11-03/screw/Screw.lean; laid out at the pin as module Plans.Nov03.Screw = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Screw_arch_series
import Definitions.Def_RH_Triangle_Screw
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Screw

section
open Real RH.Thesis ArithmeticFunction

/-- For t ≥ 0, (1/4)(C − exp(−t/2) · lerch(exp(−2t))) = (1/4) Σ_k (1 − exp(−2(k + 1/4)t))/(k + 1/4)², where C = lerch 1. -/
@[blueprint "thm:rh-screw-arch-series"]
theorem arch_series {t : ℝ} (ht : 0 ≤ t) :
    1 / 4 * (Cconst - exp (-t / 2) * lerch (exp (-2 * t))) =
      1 / 4 * ∑' k : ℕ, (1 - exp (-2 * ((k : ℝ) + 1 / 4) * t)) / ((k : ℝ) + 1 / 4) ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Screw_arch_series.solution

end

end RH.Screw

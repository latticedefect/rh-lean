-- GENERATED statement from intake/raw/plans_2026-11-03/screw/Screw.lean@7865a33b (whole file; commit 7865a33b, Suzuki: RH iff Psi >= 0) :: RH.Plans.Screw.lerch_summable
-- (intake copy intake/raw/plans_2026-11-03/screw/Screw.lean; laid out at the pin as module Plans.Nov03.Screw = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Screw_lerch_summable
import Mathlib.Algebra.Group.Defs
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
open Real ArithmeticFunction

/-- For 0 ≤ z ≤ 1, the series Σ_k z^k/(k + 1/4)² is summable. -/
@[blueprint "thm:rh-screw-lerch-summable"]
lemma lerch_summable {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Summable (fun k : ℕ => z ^ k / ((k : ℝ) + 1 / 4) ^ 2) := by p2m_exact_reverting @P2MW.S_RH_Screw_lerch_summable.solution

end

end RH.Screw

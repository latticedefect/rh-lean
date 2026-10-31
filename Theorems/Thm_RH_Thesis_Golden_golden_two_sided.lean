-- GENERATED statement from intake/raw/plans_2026-10-31/golden/GoldenDilation.lean@f93f170 (namespace RH.Thesis.Golden) :: RH.Thesis.Golden.golden_two_sided
-- (intake copy intake/raw/plans_2026-10-31/golden/GoldenDilation.lean; laid out at the pin as module Plans.Oct31.GoldenDilation = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Golden_golden_two_sided
import Definitions.Def_RH_Thesis_Golden
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.Golden

open Complex MeasureTheory RH.Thesis

/-- **The golden pair.** -/
@[blueprint "thm:thesis-golden-golden-two-sided"]
theorem golden_two_sided (g : ℝ → ℝ)
    (hI : IntegrableOn (fun u => cosTransform g u ^ 2 * archKernel u) (Set.Ioi 0))
    (hIs : IntegrableOn (fun u => cosTransform g u ^ 2 * archKernel (u / Real.goldenRatio)) (Set.Ioi 0))
    (hIc : IntegrableOn (fun u => cosTransform g u ^ 2 * archKernel (u / Real.goldenRatio⁻¹)) (Set.Ioi 0)) :
    archEnergy (fun w => g (w / Real.goldenRatio)) ≤ Real.goldenRatio * archEnergy g ∧
      Real.goldenRatio⁻¹ * archEnergy g ≤ archEnergy (fun w => g (w / Real.goldenRatio⁻¹)) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Golden_golden_two_sided.solution

end RH.Thesis.Golden

-- GENERATED statement from intake/raw/plans_2026-10-31/golden/GoldenDilation.lean@f93f170 (namespace RH.Thesis.Golden) :: RH.Thesis.Golden.archEnergy_dilate
-- (intake copy intake/raw/plans_2026-10-31/golden/GoldenDilation.lean; laid out at the pin as module Plans.Oct31.GoldenDilation = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Golden_archEnergy_dilate
import Definitions.Def_RH_Thesis_Golden
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs

namespace RH.Thesis.Golden

open Complex MeasureTheory RH.Thesis

/-- **The archimedean energy of a stretched window.** -/
@[blueprint "thm:thesis-golden-archenergy-dilate"]
theorem archEnergy_dilate (g : ℝ → ℝ) {lam : ℝ} (hl : 0 < lam) :
    archEnergy (fun w => g (w / lam)) = lam * ∫ u in Set.Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel (u / lam) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Golden_archEnergy_dilate.solution

end RH.Thesis.Golden

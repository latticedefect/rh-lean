-- GENERATED statement from intake/raw/plans_2026-10-31/golden/GoldenDilation.lean@f93f170 (namespace RH.Thesis.Golden) :: RH.Thesis.Golden.archKernel_mono
-- (intake copy intake/raw/plans_2026-10-31/golden/GoldenDilation.lean; laid out at the pin as module Plans.Oct31.GoldenDilation = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Golden_archKernel_mono
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.Golden

open Complex MeasureTheory RH.Thesis

/-- **The archimedean kernel is increasing on `τ ≥ 0`.** -/
@[blueprint "thm:thesis-golden-archkernel-mono"]
theorem archKernel_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : archKernel a ≤ archKernel b := by p2m_exact_reverting @P2MW.S_RH_Thesis_Golden_archKernel_mono.solution

end RH.Thesis.Golden

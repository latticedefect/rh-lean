-- GENERATED statement from intake/raw/plans_2026-10-31/golden/GoldenDilation.lean@f93f170 (namespace RH.Thesis.Golden) :: RH.Thesis.Golden.cosTransform_dilate
-- (intake copy intake/raw/plans_2026-10-31/golden/GoldenDilation.lean; laid out at the pin as module Plans.Oct31.GoldenDilation = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Golden_cosTransform_dilate
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.Golden

open Complex MeasureTheory RH.Thesis

/-- **Stretching a window rescales its cosine transform**: `ĝ_λ(τ) = λ ĝ(λτ)` for `g_λ(w) = g(w/λ)`. -/
@[blueprint "thm:thesis-golden-costransform-dilate"]
theorem cosTransform_dilate (g : ℝ → ℝ) {lam : ℝ} (hl : 0 < lam) (τ : ℝ) :
    cosTransform (fun w => g (w / lam)) τ = lam * cosTransform g (lam * τ) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Golden_cosTransform_dilate.solution

end RH.Thesis.Golden

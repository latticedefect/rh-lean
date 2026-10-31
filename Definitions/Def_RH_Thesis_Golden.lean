-- GENERATED definitions from intake/raw/plans_2026-10-31/golden/GoldenDilation.lean@f93f170 (namespace RH.Thesis.Golden) :: RH.Thesis.Golden.archEnergy
-- (intake copy intake/raw/plans_2026-10-31/golden/GoldenDilation.lean; laid out at the pin as module Plans.Oct31.GoldenDilation = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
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

/-- The archimedean energy `E(g) = ∫₀^∞ ĝ² k`. -/
noncomputable def archEnergy (g : ℝ → ℝ) : ℝ := ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ

end RH.Thesis.Golden

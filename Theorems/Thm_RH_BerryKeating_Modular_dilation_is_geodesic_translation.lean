-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKModular.lean@4f5dc882 (whole file except the chunks of the pasted duplicates (config spans); commit 4f5dc882, the dilation as geodesic flow and the Fricke involution as S) :: RH.Plans.BerryKeating.Modular.dilation_is_geodesic_translation
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKModular.lean; laid out at the pin as module Plans.Nov02.BKModular = config preamble + lines 1-267, 270-270, 273-273, 280-280, 283-283, 286-286, 298-298, 311-500, 503-503, 518-524, 527-527, 530-607, 618-808 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Modular_dilation_is_geodesic_translation
import Definitions.Def_RH_BerryKeating_Modular
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace RH.BerryKeating.Modular

section
open Real MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

/-- **Target 1, combined**: the dilation `iy ↦ i eˣ y` is the action of `diag(e^{x/2}, e^{-x/2})`,
an isometry of `ℍ`, and moves every point of the axis by hyperbolic distance exactly `|x|`. -/
@[blueprint "thm:rh-berrykeating-modular-dilation-is-geodesic-translation"]
theorem dilation_is_geodesic_translation (x : ℝ) (y : ℝ) (hy : 0 < y) :
    diagMat x • iy y hy = iy (exp x * y) (by positivity) ∧ dist (iy y hy) (diagMat x • iy y hy) = |x| := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Modular_dilation_is_geodesic_translation.solution

end

end RH.BerryKeating.Modular

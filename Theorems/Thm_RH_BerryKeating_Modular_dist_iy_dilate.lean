-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKModular.lean@4f5dc882 (whole file except the chunks of the pasted duplicates (config spans); commit 4f5dc882, the dilation as geodesic flow and the Fricke involution as S) :: RH.Plans.BerryKeating.Modular.dist_iy_dilate
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKModular.lean; laid out at the pin as module Plans.Nov02.BKModular = config preamble + lines 1-267, 270-270, 273-273, 280-280, 283-283, 286-286, 298-298, 311-500, 503-503, 518-524, 527-527, 530-607, 618-808 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Modular_dist_iy_dilate
import Definitions.Def_RH_BerryKeating_Modular
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace RH.BerryKeating.Modular

section
open Real MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

/-- On the imaginary axis the dilation `y ↦ eˣ y` is a translation: `dist(i y, i eˣ y) = |x|`. -/
@[blueprint "thm:rh-berrykeating-modular-dist-iy-dilate"]
theorem dist_iy_dilate (y : ℝ) (hy : 0 < y) (x : ℝ) :
    dist (iy y hy) (iy (exp x * y) (by positivity)) = |x| := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Modular_dist_iy_dilate.solution

end

end RH.BerryKeating.Modular

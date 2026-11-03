-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKModular.lean@4f5dc882 (whole file except the chunks of the pasted duplicates (config spans); commit 4f5dc882, the dilation as geodesic flow and the Fricke involution as S) :: RH.Plans.BerryKeating.Modular.fricke_dictionary
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKModular.lean; laid out at the pin as module Plans.Nov02.BKModular = config preamble + lines 1-267, 270-270, 273-273, 280-280, 283-283, 286-286, 298-298, 311-500, 503-503, 518-524, 527-527, 530-607, 618-808 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Modular_fricke_dictionary
import Definitions.Def_RH_BerryKeating_Boundary
import Definitions.Def_RH_BerryKeating_Modular
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace RH.BerryKeating.Modular

section
open RH.BerryKeating.Boundary
open Real MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

/-- **Dictionary: BK throat ↔ Hartnoll–Yang modular geodesic.** Under `u = y` (`v = log u` the chart
coordinate, the point `i eᵛ` of the imaginary axis):
1. the throat flow `U_x` is the action of `D_x = diag(e^{x/2}, e^{−x/2})`: the chart value of `U_x f`
   at `v` is the chart value of `f` at the log-height of `D_x · (i eᵛ)`;
2. the Fricke reflection `R` is `S`: the chart value of `R f` at `v` is the chart value of `f` at the
   log-height of `S · (i eᵛ)` (which is `−v`);
3. both are intertwined as in `BKBoundary`: `R U_x = U_{−x} R` on the throat ↔ `S D_x = D_{−x} S` on `ℍ`;
4. `D_x` moves the axis by hyperbolic distance `|x|`, and `S` fixes `i`, the chart origin `u = 1`. -/
@[blueprint "thm:rh-berrykeating-modular-fricke-dictionary"]
theorem fricke_dictionary (f : ℝ → ℝ) (x v : ℝ) :
    logChart (RH.Thesis.Throat.dilate x f) v = logChart f (axisCoord (diagMat x • axisPt v)) ∧
    logChart (fricke f) v = logChart f (axisCoord (ModularGroup.S • axisPt v)) ∧
    (∀ u, fricke (RH.Thesis.Throat.dilate x f) u = RH.Thesis.Throat.dilate (-x) (fricke f) u) ∧
    ModularGroup.S • (diagMat x • axisPt v) = diagMat (-x) • (ModularGroup.S • axisPt v) ∧
    dist (axisPt v) (diagMat x • axisPt v) = |x| ∧
    ModularGroup.S • axisPt 0 = axisPt 0 := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Modular_fricke_dictionary.solution

end

end RH.BerryKeating.Modular

-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKModular.lean@4f5dc882 (whole file except the chunks of the pasted duplicates (config spans); commit 4f5dc882, the dilation as geodesic flow and the Fricke involution as S) :: RH.Plans.BerryKeating.Modular.Sr_conj_diagMat
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKModular.lean; laid out at the pin as module Plans.Nov02.BKModular = config preamble + lines 1-267, 270-270, 273-273, 280-280, 283-283, 286-286, 298-298, 311-500, 503-503, 518-524, 527-527, 530-607, 618-808 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Modular_Sr_conj_diagMat
import Definitions.Def_RH_BerryKeating_Modular
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.BerryKeating.Modular

section
open Real MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

/-- **`S D_x S⁻¹ = D_{−x}` (matrix form in `SL₂(ℝ)`)** — the exact analogue of `R U_x = U_{−x} R`
in `BKBoundary.lean`. -/
@[blueprint "thm:rh-berrykeating-modular-sr-conj-diagmat"]
theorem Sr_conj_diagMat (x : ℝ) : Sr * diagMat x * Sr⁻¹ = diagMat (-x) := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Modular_Sr_conj_diagMat.solution

end

end RH.BerryKeating.Modular

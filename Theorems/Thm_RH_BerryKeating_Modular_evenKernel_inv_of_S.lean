-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKModular.lean@4f5dc882 (whole file except the chunks of the pasted duplicates (config spans); commit 4f5dc882, the dilation as geodesic flow and the Fricke involution as S) :: RH.Plans.BerryKeating.Modular.evenKernel_inv_of_S
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKModular.lean; laid out at the pin as module Plans.Nov02.BKModular = config preamble + lines 1-267, 270-270, 273-273, 280-280, 283-283, 286-286, 298-298, 311-500, 503-503, 518-524, 527-527, 530-607, 618-808 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Modular_evenKernel_inv_of_S
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.Topology.Instances.AddCircle.Real

namespace RH.BerryKeating.Modular

section
open Real MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

/-- **The theta functional equation, derived from `jacobiTheta_S_smul`:** for `t > 0`,
`ϑ(1/t) = √t · ϑ(t)` with `ϑ = evenKernel 0` (Mathlib's even theta kernel). -/
@[blueprint "thm:rh-berrykeating-modular-evenkernel-inv-of-s"]
theorem evenKernel_inv_of_S {t : ℝ} (ht : 0 < t) :
    HurwitzZeta.evenKernel 0 t⁻¹ = t ^ (1 / 2 : ℝ) * HurwitzZeta.evenKernel 0 t := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Modular_evenKernel_inv_of_S.solution

end

end RH.BerryKeating.Modular

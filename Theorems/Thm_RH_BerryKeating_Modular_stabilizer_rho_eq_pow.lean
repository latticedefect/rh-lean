-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKModular.lean@4f5dc882 (whole file except the chunks of the pasted duplicates (config spans); commit 4f5dc882, the dilation as geodesic flow and the Fricke involution as S) :: RH.Plans.BerryKeating.Modular.stabilizer_rho_eq_pow
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKModular.lean; laid out at the pin as module Plans.Nov02.BKModular = config preamble + lines 1-267, 270-270, 273-273, 280-280, 283-283, 286-286, 298-298, 311-500, 503-503, 518-524, 527-527, 530-607, 618-808 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Modular_stabilizer_rho_eq_pow
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.BerryKeating.Modular

section
open Real MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

/-- **The corner `τ = ρ = e^{2πi/3}`: its stabiliser in `SL₂(ℤ)` is the cyclic group `⟨S T⟩` of order 6**
(`(S T)³ = −1`; the image in `PSL₂(ℤ)` has order 3). -/
@[blueprint "thm:rh-berrykeating-modular-stabilizer-rho-eq-pow"]
theorem stabilizer_rho_eq_pow (g : SL(2, ℤ)) :
    g • UpperHalfPlane.ρ = UpperHalfPlane.ρ ↔ ∃ k < 6, g = (ModularGroup.S * ModularGroup.T) ^ k := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Modular_stabilizer_rho_eq_pow.solution

end

end RH.BerryKeating.Modular

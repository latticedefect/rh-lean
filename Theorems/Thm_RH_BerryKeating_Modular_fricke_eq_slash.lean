-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKModular.lean@4f5dc882 (whole file except the chunks of the pasted duplicates (config spans); commit 4f5dc882, the dilation as geodesic flow and the Fricke involution as S) :: RH.Plans.BerryKeating.Modular.fricke_eq_slash
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKModular.lean; laid out at the pin as module Plans.Nov02.BKModular = config preamble + lines 1-267, 270-270, 273-273, 280-280, 283-283, 286-286, 298-298, 311-500, 503-503, 518-524, 527-527, 530-607, 618-808 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Modular_fricke_eq_slash
import Definitions.Def_RH_BerryKeating_Boundary
import Definitions.Def_RH_BerryKeating_Modular
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.BerryKeating.Modular

section
open RH.BerryKeating.Boundary
open Real MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

/-- **The weight factor `u⁻¹` of `R` is the (modulus of the) automorphy factor of `S`.**
For `u > 0`, `(R f)(u) = |j(S, i u)|⁻¹ · f(Im(S · i u))` with `j(S, z) = c z + d = z`: the weight-one
modulus slash of `f(Im ·)` by `S` at the point `i u` of the geodesic. -/
@[blueprint "thm:rh-berrykeating-modular-fricke-eq-slash"]
theorem fricke_eq_slash (f : ℝ → ℝ) (u : ℝ) (hu : 0 < u) :
    fricke f u = ‖UpperHalfPlane.denom (ModularGroup.S : GL (Fin 2) ℝ) (iy u hu : ℂ)‖⁻¹ *
      f (ModularGroup.S • iy u hu).im := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Modular_fricke_eq_slash.solution

end

end RH.BerryKeating.Modular

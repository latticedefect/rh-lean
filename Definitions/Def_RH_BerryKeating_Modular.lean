-- GENERATED definitions from intake/raw/plans_2026-11-02/berrykeating/BKModular.lean@4f5dc882 (whole file except the chunks of the pasted duplicates (config spans); commit 4f5dc882, the dilation as geodesic flow and the Fricke involution as S) :: RH.Plans.BerryKeating.Modular.iy, RH.Plans.BerryKeating.Modular.axisPt, RH.Plans.BerryKeating.Modular.diagMat, RH.Plans.BerryKeating.Modular.Sr, RH.Plans.BerryKeating.Modular.reflect, RH.Plans.BerryKeating.Modular.axisCoord
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKModular.lean; laid out at the pin as module Plans.Nov02.BKModular = config preamble + lines 1-267, 270-270, 273-273, 280-280, 283-283, 286-286, 298-298, 311-500, 503-503, 518-524, 527-527, 530-607, 618-808 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RH.BerryKeating.Modular

section
open Real MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

/-- The point `i·y` of the imaginary axis (`y > 0`). -/
noncomputable def iy (y : ℝ) (hy : 0 < y) : ℍ := UpperHalfPlane.mk ⟨0, y⟩ hy

end

end RH.BerryKeating.Modular

namespace RH.BerryKeating.Modular

section
open Real MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

/-- The point `i·eᵛ` of the imaginary axis, in the log chart `v = log y`. -/
noncomputable def axisPt (v : ℝ) : ℍ := iy (exp v) (exp_pos v)

end

end RH.BerryKeating.Modular

namespace RH.BerryKeating.Modular

section
open Real MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

/-- The one-parameter hyperbolic subgroup `D_x = diag(e^{x/2}, e^{-x/2}) ∈ SL₂(ℝ)`. -/
noncomputable def diagMat (x : ℝ) : SL(2, ℝ) :=
  ⟨!![exp (x / 2), 0; 0, exp (-(x / 2))], by
    simp [Matrix.det_fin_two, ← exp_add]⟩

end

end RH.BerryKeating.Modular

namespace RH.BerryKeating.Modular

section
open Real MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

/-- `S = [[0,-1],[1,0]]` as an element of `SL₂(ℝ)`. -/
def Sr : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

end

end RH.BerryKeating.Modular

namespace RH.BerryKeating.Modular

section
open Real MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

/-- The reflection `σ(τ) = −τ̄` of `ℍ` (the reflection in the imaginary axis; Hartnoll–Yang's
half-domain symmetry). -/
noncomputable def reflect (z : ℍ) : ℍ :=
  UpperHalfPlane.mk (-(starRingEnd ℂ) (z : ℂ)) (by simpa using z.im_pos)

end

end RH.BerryKeating.Modular

namespace RH.BerryKeating.Modular

section
open Real MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

/-- The log-coordinate of a point of `ℍ` along the geodesic direction: `log Im z`. -/
noncomputable def axisCoord (z : ℍ) : ℝ := Real.log z.im

end

end RH.BerryKeating.Modular

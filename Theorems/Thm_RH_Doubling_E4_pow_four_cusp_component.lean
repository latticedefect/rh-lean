-- GENERATED statement from intake/raw/plans_2026-10-31/doubling/Doubling.lean@1fa2b209 (whole file; commit 1fa2b209, E8 theta and level-one modular forms (the three statements sealed in CascadeBridge stay as helpers)) :: Doubling.E4_pow_four_cusp_component
-- (intake copy intake/raw/plans_2026-10-31/doubling/Doubling.lean; laid out at the pin as module Plans.Oct31.Doubling = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Doubling_E4_pow_four_cusp_component
import Definitions.Def_RH_DoorsMisc_Doubling
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

namespace RH.Doubling

section
open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries

/-- There is a nonzero `c : ℂ` such that `E₄ z ^ 4 = E16 z + c * (Δ z * E₄ z)` for all `z` in the upper half-plane. -/
@[blueprint "thm:rh-doubling-e4-pow-four-cusp-component"]
theorem E4_pow_four_cusp_component :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℍ,
      E₄ z ^ 4 = E16 z + c * (ModularForm.discriminant z * E₄ z) := by p2m_exact_reverting @P2MW.S_RH_Doubling_E4_pow_four_cusp_component.solution

end

end RH.Doubling

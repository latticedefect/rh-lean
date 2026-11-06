-- GENERATED definitions from intake/raw/plans_2026-11-06/golden_fold/GoldenFoldVacuous.lean@aec2e5fc (whole file; commit aec2e5fc, the sealed golden-fold door is Weil positivity; the linear-fold door) :: RH.GoldenFold.LinearGoldenFold
-- (intake copy intake/raw/plans_2026-11-06/golden_fold/GoldenFoldVacuous.lean; laid out at the pin as module Plans.Nov06.GoldenFoldVacuous = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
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

namespace RH.GoldenFold

section
open RH.Thesis

/-- **The linear golden fold** (Tom: "Yes, linear fold"). A linear map `A x` from functions to a physical space `Hp`
and a linear internal map `K x : Hp → Hm` contracted by `φ⁻¹`, with the Weil form on windows equal to physical minus
internal. -/
structure LinearGoldenFold (Hp Hm : Type*) [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
    [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm] where
  A : ℝ → (ℝ → ℝ) →ₗ[ℝ] Hp
  K : ℝ → Hp →ₗ[ℝ] Hm
  K_contr : ∀ x : ℝ, 1 < x → ∀ v : Hp, ‖K x v‖ ≤ Real.goldenRatio⁻¹ * ‖v‖
  split : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → weilForm x g = ‖A x g‖ ^ 2 - ‖K x (A x g)‖ ^ 2

end

end RH.GoldenFold

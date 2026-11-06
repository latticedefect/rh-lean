-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.os_split
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_os_split
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a linear map theta preserving the inner product, <theta x, x> equals ||(x + theta x)/2||^2 - ||(x - theta x)/2||^2. -/
@[blueprint "thm:rh-doorcascade-os-split"]
theorem os_split (θ : E →ₗ[ℝ] E) (hiso : ∀ x y, ⟪θ x, θ y⟫ = ⟪x, y⟫) (x : E) :
    ⟪θ x, x⟫ = ‖(1 / 2 : ℝ) • (x + θ x)‖ ^ 2 - ‖(1 / 2 : ℝ) • (x - θ x)‖ ^ 2 := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_os_split.solution

end

end RH.DoorCascade

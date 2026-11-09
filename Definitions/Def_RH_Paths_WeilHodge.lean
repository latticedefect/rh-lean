-- GENERATED definitions from intake/raw/plans_2026-11-01/paths/WeilHodge.lean@aff427f0 (whole file; commit aff427f0, RH as the Hodge-index form of photon-free positivity) :: RH.Paths.WeilHodge.WeilHodgeIndex
-- (intake copy intake/raw/plans_2026-11-01/paths/WeilHodge.lean; laid out at the pin as module Plans.Nov01.WeilHodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit51 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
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

namespace RH.Paths.WeilHodge

section
open RH.Thesis

/-- **Hodge index for the Weil form, photon as the ample class:** at every support `x > 1`, the form `B = −W_x` has no positive
square on the photon-orthogonal (pole-free) windows. -/
def WeilHodgeIndex : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → ¬ (0 < -(weilForm x g))

end

end RH.Paths.WeilHodge

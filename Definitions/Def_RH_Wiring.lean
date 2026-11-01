-- GENERATED definitions from intake/raw/plans_2026-10-31/cfsg/Dickson.lean@505ddc6 (namespaces CFSG.* -> RH.CFSG.*, and RH.Wiring) :: RH.Wiring.specialProjImage
-- (intake copy intake/raw/plans_2026-10-31/cfsg/Dickson.lean; laid out at the pin as module Plans.Oct31.Dickson = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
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

namespace RH.Wiring

section
open Matrix

/-- The special projective image of `ρ`: the image of `ρ`, intersected with `SL₂`, pushed to `PSL₂`. -/
def specialProjImage {G : Type*} [Group G] {p : ℕ} (ρ : G →* GL (Fin 2) (ZMod p)) :
    Subgroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) :=
  (ρ.range.comap (Matrix.SpecialLinearGroup.toGL)).map (QuotientGroup.mk' _)

end

end RH.Wiring

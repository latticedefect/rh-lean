-- GENERATED definitions from intake/raw/plans_2026-10-31/cfsg/PSL2Line.lean@4cc612c (namespace RH.CFSG.PSL2Line) :: RH.CFSG.PSL2Line.permHom
-- (intake copy intake/raw/plans_2026-10-31/cfsg/PSL2Line.lean; laid out at the pin as module Plans.Oct31.PSL2Line = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Logic.Equiv.Defs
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

namespace RH.CFSG.PSL2Line

section
open Matrix
variable {F : Type*} [Field F] {q : ℕ}
variable {N : ℕ}

noncomputable def permHom (E : Fin N ≃ Projectivization F (Fin 2 → F)) :
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) F →* Equiv.Perm (Fin N) where
  toFun g := E.trans ((MulAction.toPerm g).trans E.symm)
  map_one' := by
    ext i
    simp
  map_mul' g h := by
    ext i
    simp [mul_smul]

end

end RH.CFSG.PSL2Line

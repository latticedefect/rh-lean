-- GENERATED statement from intake/raw/plans_2026-10-31/cfsg/PSL2Line.lean@4cc612c (namespace RH.CFSG.PSL2Line) :: RH.CFSG.PSL2Line.psl2_equiv_closure
-- (intake copy intake/raw/plans_2026-10-31/cfsg/PSL2Line.lean; laid out at the pin as module Plans.Oct31.PSL2Line = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_CFSG_PSL2Line_psl2_equiv_closure
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.SetTheory.Cardinal.Finite

namespace RH.CFSG.PSL2Line

section
open Matrix
variable {F : Type*} [Field F] {q : ℕ}
variable {N : ℕ}

@[blueprint "thm:rh-cfsg-psl2line-psl2-equiv-closure"]
theorem psl2_equiv_closure [Finite F] (E : Fin N ≃ Projectivization F (Fin 2 → F))
    (a b : Matrix.SpecialLinearGroup (Fin 2) F) (pa pb : Equiv.Perm (Fin N))
    (ha : ∀ i, E (pa i) = a • E i) (hb : ∀ i, E (pb i) = b • E i)
    (P : Subgroup (Equiv.Perm (Fin N))) (hP : P = Subgroup.closure {pa, pb})
    (hcard : Nat.card P = Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) :
    Nonempty (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F ≃* P) := by p2m_exact_reverting @P2MW.S_RH_CFSG_PSL2Line_psl2_equiv_closure.solution

end

end RH.CFSG.PSL2Line

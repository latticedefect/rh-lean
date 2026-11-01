-- GENERATED statement from intake/raw/plans_2026-10-31/cfsg/Dickson.lean@505ddc6 (namespaces CFSG.* -> RH.CFSG.*, and RH.Wiring) :: RH.Wiring.specialProjImage_cases
-- (intake copy intake/raw/plans_2026-10-31/cfsg/Dickson.lean; laid out at the pin as module Plans.Oct31.Dickson = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Wiring_specialProjImage_cases
import Definitions.Def_RH_Wiring
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Logic.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Notation

namespace RH.Wiring

section
open Matrix

/-- **Dickson for Galois images (odd `ℓ`).** The special projective image of a 2-dimensional mod-`ℓ` representation is
solvable, all of `PSL₂(𝔽_ℓ)`, or `A₅` (the icosahedral rung, possible only when `ℓ = 5` or `5 ∣ ℓ² − 1`). -/
@[blueprint "thm:rh-wiring-specialprojimage-cases"]
theorem specialProjImage_cases {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ρ : G →* GL (Fin 2) (ZMod p)) :
    Group.IsSolvable (specialProjImage ρ) ∨ specialProjImage ρ = ⊤ ∨
      (Nonempty (specialProjImage ρ ≃* alternatingGroup (Fin 5)) ∧ (p = 5 ∨ 5 ∣ p ^ 2 - 1)) := by p2m_exact_reverting @P2MW.S_RH_Wiring_specialProjImage_cases.solution

end

end RH.Wiring

-- GENERATED statement from intake/raw/plans_2026-10-31/cfsg/GaloisDickson.lean@95ba21d (namespace RH.Wiring and the Anthropic FLT closure; lines 46-82, 16391-20003, 20034-20172: its copy of Dickson.lean left out) :: RH.Wiring.galoisImage_cases_Q
-- (intake copy intake/raw/plans_2026-10-31/cfsg/GaloisDickson.lean; laid out at the pin as module Plans.Oct31.GaloisDickson = config preamble + lines 46-82, 16391-20003, 20034-20172 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Wiring_galoisImage_cases_Q
import Definitions.Def_RH_Wiring
import Definitions.Def_RH_Wiring_TorsionBasis
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Ring.Rat
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Logic.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Notation

namespace RH.Wiring

section
universe r s v
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine

/-- **Dickson for `Gal(ℚ̄/ℚ)` acting on `E[ℓ]`, `ℓ` odd.** -/
@[blueprint "thm:rh-wiring-galoisimage-cases-q"]
theorem galoisImage_cases_Q (E : WeierstrassCurve ℚ) [E.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    Group.IsSolvable (specialProjImage (galoisRepQ E ℓ)) ∨ specialProjImage (galoisRepQ E ℓ) = ⊤ ∨
      (Nonempty (specialProjImage (galoisRepQ E ℓ) ≃* alternatingGroup (Fin 5)) ∧ (ℓ = 5 ∨ 5 ∣ ℓ ^ 2 - 1)) := by p2m_exact_reverting @P2MW.S_RH_Wiring_galoisImage_cases_Q.solution

end

end RH.Wiring

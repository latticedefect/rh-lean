-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Intertwiner.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Intertwiner) :: RH.GluedGenus.exists_intertwiner
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Intertwiner.lean; laid out at the pin as module Plans.Dec12.Intertwiner = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_exists_intertwiner
import Definitions.Def_U64_UnitaryTransfer
import Definitions.Def_U67_Intertwiner
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers

namespace RH.GluedGenus

section
variable {n ℓ D : ℕ} [Fact ℓ.Prime]

/-- **The intertwiner (Brauer–Nesbitt).** A representation `ρ` of `Gal(ℚ̄/ℚ(√-D))` with non-degenerate trace form, whose
traces are invariant under conjugation by `g₀`, is conjugate to its `g₀`-conjugate: `ρ(g₀ h g₀⁻¹) = A ρ(h) A⁻¹`. -/
@[blueprint "thm:rh-gluedgenus-exists-intertwiner"]
theorem exists_intertwiner (hD : 0 < D) (g0 : Field.absoluteGaloisGroup ℚ)
    (ρ : galE D →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)) (hss : IsTraceNondeg ρ)
    (ht : ∀ h, (ρ (conjE hD g0 h) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).trace =
      (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).trace) :
    ∃ A : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ), ∀ h, ρ (conjE hD g0 h) = A * ρ h * A⁻¹ := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_exists_intertwiner.solution

end

end RH.GluedGenus

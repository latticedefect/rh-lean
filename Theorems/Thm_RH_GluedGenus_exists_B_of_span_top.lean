-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Intertwiner.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Intertwiner) :: RH.GluedGenus.exists_B_of_span_top
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Intertwiner.lean; laid out at the pin as module Plans.Dec12.Intertwiner = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_exists_B_of_span_top
import Definitions.Def_U64_IndexTwo
import Definitions.Def_U64_UnitaryTransfer
import Definitions.Def_U65_Intertwiner
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Order.Notation

namespace RH.GluedGenus

section
variable {n ℓ D : ℕ} [Fact ℓ.Prime]

/-- **Schur's normalization.** For `ρ` irreducible (its image spans all matrices) and an intertwiner `A` of `ρ` with its
`g₀`-conjugate, `ρ(g₀²)⁻¹ A²` is a scalar `λ`, and `B = μ⁻¹ A` with `μ² = λ` satisfies both conditions of the extension. -/
@[blueprint "thm:rh-gluedgenus-exists-b-of-span-top"]
theorem exists_B_of_span_top (hD : 0 < D) {g0 : Field.absoluteGaloisGroup ℚ}
    (ρ : galE D →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hirr : Submodule.span (PadicAlgCl ℓ) (Set.range fun h => (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (A : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)) (hA : ∀ h, ρ (conjE hD g0 h) = A * ρ h * A⁻¹) :
    ∃ B : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ),
      (∀ h, h ∈ galE D → extendOne ρ (g0 * h * g0⁻¹) = B * extendOne ρ h * B⁻¹) ∧
      B * B = extendOne ρ (g0 * g0) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_exists_B_of_span_top.solution

end

end RH.GluedGenus

-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: GluedGenus) :: RH.GluedGenus.algebraMap_restrictToZbar
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean; laid out at the pin as module Plans.Dec12.GluedGenus = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_algebraMap_restrictToZbar
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.FunLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

namespace RH.GluedGenus

section

/-- The restriction to the algebraic integers is the Galois action: `σ` and `restrictToZbar σ` agree
on every algebraic integer. -/
@[blueprint "thm:rh-gluedgenus-algebramap-restricttozbar"]
theorem algebraMap_restrictToZbar (σ : Field.absoluteGaloisGroup ℚ) (x : Zbar) :
    algebraMap Zbar (AlgebraicClosure ℚ) (restrictToZbar σ x) =
      (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) (algebraMap Zbar _ x) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_algebraMap_restrictToZbar.solution

end

end RH.GluedGenus

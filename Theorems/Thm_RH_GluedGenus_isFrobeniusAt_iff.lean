-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: GluedGenus) :: RH.GluedGenus.isFrobeniusAt_iff
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean; laid out at the pin as module Plans.Dec12.GluedGenus = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_isFrobeniusAt_iff
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

namespace RH.GluedGenus

section

/-- At a prime `p`, `IsFrobeniusAt σ p` says: some prime `Q` of the algebraic integers over `p` has
`σ x - x ^ p ∈ Q` for every algebraic integer `x`. This is the Frobenius condition that the holonomy's
traces are read at. -/
@[blueprint "thm:rh-gluedgenus-isfrobeniusat-iff"]
theorem isFrobeniusAt_iff {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) :
    IsFrobeniusAt σ p ↔ ∃ Q : Ideal Zbar, Q.IsPrime ∧ Q.under ℤ = Ideal.span {(p : ℤ)} ∧
      ∀ x : Zbar, restrictToZbar σ x - x ^ p ∈ Q := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_isFrobeniusAt_iff.solution

end

end RH.GluedGenus

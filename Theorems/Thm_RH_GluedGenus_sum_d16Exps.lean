-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Congruence691.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Congruence691) :: RH.GluedGenus.sum_d16Exps
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Congruence691.lean; laid out at the pin as module Plans.Dec12.Congruence691 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_sum_d16Exps
import Definitions.Def_U64_Congruence691
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers

namespace RH.GluedGenus

section

@[blueprint "thm:rh-gluedgenus-sum-d16exps"]
theorem sum_d16Exps (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) :
    ∑ i, (p : PadicAlgCl ℓ) ^ d16Exps i = algebraMap ℚ (PadicAlgCl ℓ) (d16Neighbours p : ℚ) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_sum_d16Exps.solution

end

end RH.GluedGenus

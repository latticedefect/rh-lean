-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: E8Holonomy) :: RH.GluedGenus.frob_rootOfUnity
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean; laid out at the pin as module Plans.Dec12.E8Holonomy = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_frob_rootOfUnity
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace RH.GluedGenus

section

/-- A Frobenius element at `p` raises roots of unity of order prime to `p` to the `p`-th power. -/
@[blueprint "thm:rh-gluedgenus-frob-rootofunity"]
theorem frob_rootOfUnity {σ : Field.absoluteGaloisGroup ℚ} {p m : ℕ} (hp : p.Prime) (hσ : IsFrobeniusAt σ p)
    (hm : ¬ p ∣ m) {t : AlgebraicClosure ℚ} (ht : t ^ m = 1) :
    (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) t = t ^ p := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_frob_rootOfUnity.solution

end

end RH.GluedGenus

-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: E8Holonomy) :: RH.GluedGenus.cycChar_frob
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean; laid out at the pin as module Plans.Dec12.E8Holonomy = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_cycChar_frob
import Definitions.Def_U64_E8Holonomy
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

namespace RH.GluedGenus

section

/-- At a Frobenius element at `p ≠ ℓ` the `ℓ`-adic cyclotomic character is `p`. -/
@[blueprint "thm:rh-gluedgenus-cycchar-frob"]
theorem cycChar_frob (ℓ : ℕ) [hℓ : Fact ℓ.Prime] {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime)
    (hpl : p ≠ ℓ) (hσ : IsFrobeniusAt σ p) : ((cycChar ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = p := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_cycChar_frob.solution

end

end RH.GluedGenus

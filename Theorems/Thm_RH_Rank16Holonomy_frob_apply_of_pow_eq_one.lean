-- GENERATED statement from intake/raw/plans_2026-12-13/rank16_holonomy/Cyclotomic16.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Cyclotomic16) :: RH.Rank16Holonomy.frob_apply_of_pow_eq_one
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Cyclotomic16.lean; laid out at the pin as module Plans.Dec13.Cyclotomic16 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Rank16Holonomy_frob_apply_of_pow_eq_one
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace RH.Rank16Holonomy

section
open RH.GluedGenus

/-- A Frobenius element at `p ≠ ℓ` sends every `ℓⁿ`-th root of unity `ζ` of `ℚ̄` to `ζ^p`: the Frobenius value of the
cyclotomic character. -/
@[blueprint "thm:rh-rank16holonomy-frob-apply-of-pow-eq-one"]
theorem frob_apply_of_pow_eq_one {σ : Field.absoluteGaloisGroup ℚ} {p ℓ : ℕ} (hp : p.Prime)
    (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ) (hσ : IsFrobeniusAt σ p) {n : ℕ} {ζ : AlgebraicClosure ℚ}
    (hζ : ζ ^ (ℓ ^ n) = 1) :
    (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) ζ = ζ ^ p := by p2m_exact_reverting @P2MW.S_RH_Rank16Holonomy_frob_apply_of_pow_eq_one.solution

end

end RH.Rank16Holonomy

-- GENERATED statement from intake/raw/plans_2026-12-13/rank16_holonomy/Cyclotomic16.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Cyclotomic16) :: RH.Rank16Holonomy.eq_of_pow_eq_one_of_sub_mem
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Cyclotomic16.lean; laid out at the pin as module Plans.Dec13.Cyclotomic16 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Rank16Holonomy_eq_of_pow_eq_one_of_sub_mem
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.RingTheory.Ideal.Defs

namespace RH.Rank16Holonomy

section

/-- In a domain, two `m`-th roots of unity congruent modulo an ideal `Q` with `m ∉ Q` are equal. This is why a Frobenius at
`p ≠ ℓ` acts on the `ℓⁿ`-th roots of unity by `ζ ↦ ζ^p` exactly, not only modulo a prime over `p`. -/
@[blueprint "thm:rh-rank16holonomy-eq-of-pow-eq-one-of-sub-mem"]
theorem eq_of_pow_eq_one_of_sub_mem {R : Type*} [CommRing R] [IsDomain R] (Q : Ideal R) {m : ℕ}
    (hm : (m : R) ∉ Q) {x y : R} (hx : x ^ m = 1) (hy : y ^ m = 1) (hxy : x - y ∈ Q) : x = y := by p2m_exact_reverting @P2MW.S_RH_Rank16Holonomy_eq_of_pow_eq_one_of_sub_mem.solution

end

end RH.Rank16Holonomy

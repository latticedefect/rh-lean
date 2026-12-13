-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Ladder.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Ladder) :: RH.GluedGenus.matter16_centre
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Ladder.lean; laid out at the pin as module Plans.Dec12.Ladder = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_matter16_centre
import Definitions.Def_U64_Ladder
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic

namespace RH.GluedGenus

section
open Finset

/-- **The rank-16 matter at the centre `7`.** For `p = s²`, `s ≠ 0`, and any `t`: `p⁷ · (t p^{−11/2} tr[4] + tr[7] +
tr[1])` is `t(1 + p + p² + p³) + p⁴ + ⋯ + p¹⁰ + p⁷`. On the proof path it clears the `√p`'s of the parameter
`Δ₁₁[4] ⊕ [7] ⊕ [1]` (with Deligne's normalisation `τ(p) p^{−11/2}` of `Δ`) into the integer eigenvalue. -/
@[blueprint "thm:rh-gluedgenus-matter16-centre"]
theorem matter16_centre (t : ℝ) {s : ℝ} (hs : s ≠ 0) :
    (s ^ 2) ^ 7 * (t * s ^ (-11 : ℤ) * ladder 4 s + ladder 7 s + ladder 1 s) =
      t * (1 + s ^ 2 + (s ^ 2) ^ 2 + (s ^ 2) ^ 3) + ∑ j ∈ range 7, (s ^ 2) ^ (j + 4) + (s ^ 2) ^ 7 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_matter16_centre.solution

end

end RH.GluedGenus

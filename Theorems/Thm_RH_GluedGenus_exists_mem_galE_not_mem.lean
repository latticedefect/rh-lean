-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.exists_mem_galE_not_mem
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_exists_mem_galE_not_mem
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup

namespace RH.GluedGenus

section

/-- **The element exists.** For `D, D', D'' > 0` with `D D'` and `D D''` not squares, some `x` lies in
`Gal(ℚ̄/ℚ(√-D'))` and `Gal(ℚ̄/ℚ(√-D''))` but not in `Gal(ℚ̄/ℚ(√-D))`: `√-D ∉ ℚ(√-D', √-D'')`. The products
`√-D √-D'`, `√-D √-D''` are not rational (their squares `D D'`, `D D''` are not rational squares), nor is
`√-D √-D' √-D''` (its square `-D D' D''` is negative), so some `σ` moves each (`exists_smul_ne_of_sq`); then
`exists_not_three`. On the proof path it is the element `sign_eq_four_fields` asks for. -/
@[blueprint "thm:rh-gluedgenus-exists-mem-gale-not-mem"]
theorem exists_mem_galE_not_mem {D D' D'' : ℕ} (hD : 0 < D) (hD' : 0 < D') (hD'' : 0 < D'')
    (h1 : ¬ IsSquare (D * D')) (h2 : ¬ IsSquare (D * D'')) :
    ∃ x, x ∈ galE D' ∧ x ∈ galE D'' ∧ x ∉ galE D := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_exists_mem_galE_not_mem.solution

end

end RH.GluedGenus

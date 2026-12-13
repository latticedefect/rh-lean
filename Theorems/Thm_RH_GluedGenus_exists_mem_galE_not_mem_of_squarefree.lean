-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.exists_mem_galE_not_mem_of_squarefree
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_exists_mem_galE_not_mem_of_squarefree
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup

namespace RH.GluedGenus

section

/-- **The element exists, for distinct squarefree `D, D', D''`.** On the proof path it is the form
`QuadraticDescent`'s fields (squarefree `D`) give. -/
@[blueprint "thm:rh-gluedgenus-exists-mem-gale-not-mem-of-squarefree"]
theorem exists_mem_galE_not_mem_of_squarefree {D D' D'' : ℕ} (hD : Squarefree D) (hD' : Squarefree D')
    (hD'' : Squarefree D'') (h1 : D ≠ D') (h2 : D ≠ D'') :
    ∃ x, x ∈ galE D' ∧ x ∈ galE D'' ∧ x ∉ galE D := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_exists_mem_galE_not_mem_of_squarefree.solution

end

end RH.GluedGenus

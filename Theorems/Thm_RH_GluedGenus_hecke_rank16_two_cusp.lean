-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: GluedGenus) :: RH.GluedGenus.hecke_rank16_two_cusp
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean; laid out at the pin as module Plans.Dec12.GluedGenus = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_hecke_rank16_two_cusp
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul

namespace RH.GluedGenus

section

/-- The other gluing eigenvector at 2 in rank 16: `(405, -286)`, orthogonal to the constants for the
mass inner product (`405 / 286 = |Aut (E8 ⊕ E8)| / |Aut D16⁺|`), with eigenvalue 1800. -/
@[blueprint "thm:rh-gluedgenus-hecke-rank16-two-cusp"]
theorem hecke_rank16_two_cusp (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) :
    (heckeAt (rank16 nbrOdd) 2).mulVec ![405, -286] = (1800 : ℚ) • ![405, -286] := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_hecke_rank16_two_cusp.solution

end

end RH.GluedGenus

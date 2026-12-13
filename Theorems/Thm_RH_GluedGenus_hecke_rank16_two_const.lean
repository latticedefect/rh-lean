-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: GluedGenus) :: RH.GluedGenus.hecke_rank16_two_const
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean; laid out at the pin as module Plans.Dec12.GluedGenus = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_hecke_rank16_two_const
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul

namespace RH.GluedGenus

section

/-- Each class of rank 16 has `(2⁸ - 1)(2⁷ + 1) = 32895` neighbours at 2: the constant function is a
gluing eigenvector at 2 with eigenvalue 32895. -/
@[blueprint "thm:rh-gluedgenus-hecke-rank16-two-const"]
theorem hecke_rank16_two_const (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) :
    (heckeAt (rank16 nbrOdd) 2).mulVec ![1, 1] = (32895 : ℚ) • ![1, 1] := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_hecke_rank16_two_const.solution

end

end RH.GluedGenus

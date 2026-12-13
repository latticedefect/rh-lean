-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Congruence691.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Congruence691) :: RH.GluedGenus.cuspEigen_rank16
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Congruence691.lean; laid out at the pin as module Plans.Dec12.Congruence691 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_cuspEigen_rank16
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul

namespace RH.GluedGenus

section

/-- **The 691 congruence.** If at `p` every class of rank 16 has `N` neighbours and the gluing is reciprocal, then
`(405, -286)` is a gluing eigenvector at `p` with eigenvalue `N - 691 t(p)`, `t(p) = nbr p 0 1 / 405`, and `405 ∣ nbr p 0 1`.
The cusp eigenvalue is congruent to the Eisenstein one modulo 691. -/
@[blueprint "thm:rh-gluedgenus-cuspeigen-rank16"]
theorem cuspEigen_rank16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) {p N : ℕ}
    (hw : ∀ i, ∑ j, (rank16 nbrOdd).nbr p i j = N) (hb : BalancedAt (rank16 nbrOdd) p) :
    405 ∣ (rank16 nbrOdd).nbr p 0 1 ∧
    (heckeAt (rank16 nbrOdd) p).mulVec ![405, -286] =
      ((N : ℚ) - 691 * ((rank16 nbrOdd).nbr p 0 1 / 405 : ℕ)) • ![405, -286] := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_cuspEigen_rank16.solution

end

end RH.GluedGenus

-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Ladder.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Ladder) :: RH.GluedGenus.hecke_rank16_two_matter
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Ladder.lean; laid out at the pin as module Plans.Dec12.Ladder = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_hecke_rank16_two_matter
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_Ladder
import Definitions.Def_RH_Triangle_LadderRing
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul

namespace RH.GluedGenus

section
open Finset

/-- **The rank-16 matter at 2.** The vector `(405, −286)` is an eigenvector of the rank-16 gluing at 2 with eigenvalue
`matterEigen16 (τ(2)) 2`. On the proof path it matches the measured cusp eigenvalue with `Δ₁₁[4] ⊕ [7] ⊕ [1]` centred
at `7`. -/
@[blueprint "thm:rh-gluedgenus-hecke-rank16-two-matter"]
theorem hecke_rank16_two_matter (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) :
    (heckeAt (rank16 nbrOdd) 2).mulVec ![405, -286] =
      matterEigen16 (RH.LadderRing.tauc 2) 2 • ![405, -286] := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_hecke_rank16_two_matter.solution

end

end RH.GluedGenus

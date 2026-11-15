-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/PhotonRow.lean@b706eb3c (whole file; commit b706eb3c, plans 2026-11-08/connes quadratic: PhotonRow) :: RH.PhotonRow.four_not_mem_badRungs
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/PhotonRow.lean; laid out at the pin as module Plans.Nov08.ConnesQuadPhotonRow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhotonRow_four_not_mem_badRungs
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs

namespace RH.PhotonRow

section
open Complex

/-- **The photon rung is not a bad rung:** `4 ∉ badRungs`.
Proof path: the rung `D = 4` (the photon, `s = 1`) is excluded; `rh_iff_no_badRung` needs every `D ∈ (2, 4)`. -/
@[blueprint "thm:rh-photonrow-four-not-mem-badrungs"]
theorem four_not_mem_badRungs : (4 : ℝ) ∉ RH.FoldOrbits.badRungs := by p2m_exact_reverting @P2MW.S_RH_PhotonRow_four_not_mem_badRungs.solution

end

end RH.PhotonRow

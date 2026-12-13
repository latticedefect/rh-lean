-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Rank16Count.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: Rank16Count) :: RH.GluedGenus.clSpectrum_of_count
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Rank16Count.lean; laid out at the pin as module Plans.Dec12.Rank16Count = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_clSpectrum_of_count
import Definitions.Def_U64_Congruence691
import Definitions.Def_U64_Rank16Count
import Definitions.Def_U64_Rank16Defs

namespace RH.GluedGenus

section
open RH.Rank16Holonomy

/-- **The spectrum from the count.** Ward and reciprocity at every prime, and the `D16⁺`-neighbour count of `E8 ⊕ E8`
at every odd prime, give `CLSpectrum`: the gluing acts by `N16 p` on the constants and by `mu16 p` on `(405, −286)`. On
the proof path it replaces the cited spectrum by the genus's own neighbour data. -/
@[blueprint "thm:rh-gluedgenus-clspectrum-of-count"]
theorem clSpectrum_of_count (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd) (hC : CountCL nbrOdd) :
    CLSpectrum nbrOdd := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_clSpectrum_of_count.solution

end

end RH.GluedGenus

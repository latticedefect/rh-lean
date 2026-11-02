-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean@8931fbe1 (whole file except the chunks of the pasted duplicates (config spans); commit 8931fbe1, the natural Hodge realisation and the level-167 finite model) :: RH.Plans.NaturalHodge.oddLinear_iff
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean; laid out at the pin as module Plans.Nov02.NaturalHodge = config preamble + lines 1-257, 261-907 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodge_oddLinear_iff
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_WeilParity_Sectors
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.NaturalHodge

section
open RH.Thesis MeasureTheory
open RH.WeilParity

/-- **The bridge, exactly.** A linear odd-sector realisation exists iff the odd sector is Weil-positive AND the odd Weil
form is polarisable. `OddSectorPositive` is RH-strength (it follows from Weil positivity,
`WeilParity.sectors_of_weilPositive`) and is NOT sealed unconditionally; the sealed
`PencilGaps.oddSectorPositive_iff_exists_eichlerGram` shows the diagonal Eichler-Gram form of it is vacuous, and
`LocalWeil.oddSectorPositive_windows_of_frickeParityGram` is conditional on the untested `FrickeParityGram` recipe (and is
about the window form of `L(eta)`, not of zeta). So the odd half is supplied by RH-strength input, not by a sealed theorem. -/
@[blueprint "thm:rh-naturalhodge-oddlinear-iff"]
theorem oddLinear_iff : Nonempty OddLinearRealisation ↔ OddSectorPositive ∧ OddPolarisation := by p2m_exact_reverting @P2MW.S_RH_NaturalHodge_oddLinear_iff.solution

end

end RH.NaturalHodge

-- GENERATED statement from intake/raw/plans_2026-11-01/packing_mine/GeomTail.lean@fb0b6719 (whole file; commit fb0b6719, geometric ratio tail bounds (Apache-2.0 header kept)) :: RH.Thesis.PackingMine.powGeomRatio_mono_left
-- (intake copy intake/raw/plans_2026-11-01/packing_mine/GeomTail.lean; laid out at the pin as module Plans.Nov01.GeomTail = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_PackingMine_powGeomRatio_mono_left
import Definitions.Def_RH_Lattice_GeomTail
import Mathlib.Data.Real.Basic

namespace RH.Thesis.PackingMine

noncomputable section
open scoped BigOperators Real

/-- powGeomRatio is monotone in q. -/
@[blueprint "thm:thesis-packingmine-powgeomratio-mono-left"]
lemma powGeomRatio_mono_left {q q' : ℝ} (hq : q ≤ q') (k N : ℕ) :
    powGeomRatio q k N ≤ powGeomRatio q' k N := by p2m_exact_reverting @P2MW.S_RH_Thesis_PackingMine_powGeomRatio_mono_left.solution

end

end RH.Thesis.PackingMine

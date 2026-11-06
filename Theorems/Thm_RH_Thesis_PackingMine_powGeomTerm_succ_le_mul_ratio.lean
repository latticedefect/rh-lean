-- GENERATED statement from intake/raw/plans_2026-11-01/packing_mine/GeomTail.lean@fb0b6719 (whole file; commit fb0b6719, geometric ratio tail bounds (Apache-2.0 header kept)) :: RH.Thesis.PackingMine.powGeomTerm_succ_le_mul_ratio
-- (intake copy intake/raw/plans_2026-11-01/packing_mine/GeomTail.lean; laid out at the pin as module Plans.Nov01.GeomTail = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_PackingMine_powGeomTerm_succ_le_mul_ratio
import Definitions.Def_RH_Lattice_GeomTail
import Mathlib.Data.Real.Basic

namespace RH.Thesis.PackingMine

noncomputable section
open scoped BigOperators Real

/-- For `q ≥ 0` and `N ≤ n`, `powGeomTerm q k (n + 1) ≤ powGeomRatio q k N * powGeomTerm q k n`. -/
@[blueprint "thm:thesis-packingmine-powgeomterm-succ-le-mul-ratio"]
lemma powGeomTerm_succ_le_mul_ratio (q : ℝ) (k N n : ℕ) (hq : 0 ≤ q) (hn : N ≤ n) :
    powGeomTerm q k (n + 1) ≤ powGeomRatio q k N * powGeomTerm q k n := by p2m_exact_reverting @P2MW.S_RH_Thesis_PackingMine_powGeomTerm_succ_le_mul_ratio.solution

end

end RH.Thesis.PackingMine

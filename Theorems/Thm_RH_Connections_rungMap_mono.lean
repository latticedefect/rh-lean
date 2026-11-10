-- GENERATED statement from intake/raw/plans_2026-11-08/loogle_connections/Connections.lean@8b655c1f (lines 1-153; commit 8b655c1f, the open inputs of the rung, fold, curve-tower, de Bruijn-Newman, Li and level doors are RH itself) :: RH.Connections.rungMap_mono
-- (intake copy intake/raw/plans_2026-11-08/loogle_connections/Connections.lean; laid out at the pin as module Plans.Nov08.Connections = config preamble + lines 1-153 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit55 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_rungMap_mono
import Definitions.Def_RH_Rung_RungMap
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Connections

section
open Filter Topology

/-- If `RungMap D` holds and `D ≤ D'`, then `RungMap D'` holds. Proof path: rungMap_all_iff_rh — the rung maps go up the ladder. -/
@[blueprint "thm:rh-connections-rungmap-mono"]
theorem rungMap_mono {D D' : ℝ} (h : RH.RungRoute.RungMap D) (hDD' : D ≤ D') : RH.RungRoute.RungMap D' := by p2m_exact_reverting @P2MW.S_RH_Connections_rungMap_mono.solution

end

end RH.Connections

-- GENERATED statement from intake/raw/plans_2026-11-08/loogle_connections/Connections.lean@8b655c1f (lines 1-153; commit 8b655c1f, the open inputs of the rung, fold, curve-tower, de Bruijn-Newman, Li and level doors are RH itself) :: RH.Connections.rungMap_all_iff_rh
-- (intake copy intake/raw/plans_2026-11-08/loogle_connections/Connections.lean; laid out at the pin as module Plans.Nov08.Connections = config preamble + lines 1-153 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit55 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_rungMap_all_iff_rh
import Definitions.Def_RH_Rung_RungMap
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Connections

section
open Filter Topology

/-- `RungMap D` holds at every rung `D` with `2 < D ≤ 4` if and only if Mathlib's `RiemannHypothesis` holds. Proof path: riemannHypothesis_of_rungMaps (a map at every rung in `(2, 4]` implies RH) — that door's hypothesis is RH itself; the converse goes through rungMap_of_zeroFree. -/
@[blueprint "thm:rh-connections-rungmap-all-iff-rh"]
theorem rungMap_all_iff_rh :
    (∀ D : ℝ, 2 < D → D ≤ 4 → RH.RungRoute.RungMap D) ↔ RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Connections_rungMap_all_iff_rh.solution

end

end RH.Connections

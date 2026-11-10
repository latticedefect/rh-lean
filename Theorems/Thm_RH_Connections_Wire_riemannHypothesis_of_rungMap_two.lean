-- GENERATED statement from intake/raw/plans_2026-11-10/route_doors/RouteDoors.lean@9e6d9f73 (whole file; commit 9e6d9f73, the doors of the null-window, rung, photon and band results) :: RH.Connections.Wire.riemannHypothesis_of_rungMap_two
-- (intake copy intake/raw/plans_2026-11-10/route_doors/RouteDoors.lean; laid out at the pin as module Plans.Nov10.RouteDoors = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit60 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_Wire_riemannHypothesis_of_rungMap_two
import Definitions.Def_RH_Rung_RungMap
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Connections.Wire

section

/-- Mathlib's `RiemannHypothesis` from the rung map at the bottom rung `D = 2`. Proof path: rungMap_all_iff_rh (the rung map at every rung `2 < D ≤ 4` is RH) — the maps go up the ladder (rungMap_mono), so the bottom rung gives them all. -/
@[blueprint "thm:rh-connections-wire-riemannhypothesis-of-rungmap-two"]
theorem riemannHypothesis_of_rungMap_two (h : RH.RungRoute.RungMap 2) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Connections_Wire_riemannHypothesis_of_rungMap_two.solution

end

end RH.Connections.Wire

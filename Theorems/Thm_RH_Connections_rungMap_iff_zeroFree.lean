-- GENERATED statement from intake/raw/plans_2026-11-08/loogle_connections/Connections.lean@8b655c1f (lines 1-153; commit 8b655c1f, the open inputs of the rung, fold, curve-tower, de Bruijn-Newman, Li and level doors are RH itself) :: RH.Connections.rungMap_iff_zeroFree
-- (intake copy intake/raw/plans_2026-11-08/loogle_connections/Connections.lean; laid out at the pin as module Plans.Nov08.Connections = config preamble + lines 1-153 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit55 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_rungMap_iff_zeroFree
import Definitions.Def_RH_Rung_RungMap
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Connections

section
open Filter Topology

/-- For every real `D`, `RungMap D` holds if and only if every zero `u` of `ξ` (`XiZeros`) has real part at most `D/4`. Proof path: rungMap_all_iff_rh (the rung map at every rung `2 < D ≤ 4` is RH) — one rung is a zero-free half-plane. -/
@[blueprint "thm:rh-connections-rungmap-iff-zerofree"]
theorem rungMap_iff_zeroFree (D : ℝ) :
    RH.RungRoute.RungMap D ↔ ∀ u : RH.Thesis.Xi.XiZeros, u.1.re ≤ D / 4 := by p2m_exact_reverting @P2MW.S_RH_Connections_rungMap_iff_zeroFree.solution

end

end RH.Connections

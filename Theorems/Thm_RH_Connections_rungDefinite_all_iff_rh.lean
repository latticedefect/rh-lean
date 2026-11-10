-- GENERATED statement from intake/raw/plans_2026-11-08/loogle_connections/Connections.lean@8b655c1f (lines 1-153; commit 8b655c1f, the open inputs of the rung, fold, curve-tower, de Bruijn-Newman, Li and level doors are RH itself) :: RH.Connections.rungDefinite_all_iff_rh
-- (intake copy intake/raw/plans_2026-11-08/loogle_connections/Connections.lean; laid out at the pin as module Plans.Nov08.Connections = config preamble + lines 1-153 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit55 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_rungDefinite_all_iff_rh
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Connections

section
open Filter Topology

/-- `RungDefinite D` holds at every `D` with `2 < D ≤ 4` if and only if Mathlib's `RiemannHypothesis` holds. Proof path: rh_of_rungDefinite (definiteness of every rung in `(2, 4]` implies RH) — that door's hypothesis is RH itself; the converse is rungDefinite_of_rh. -/
@[blueprint "thm:rh-connections-rungdefinite-all-iff-rh"]
theorem rungDefinite_all_iff_rh :
    (∀ D : ℝ, 2 < D → D ≤ 4 → RH.FoldOrbits.RungDefinite D) ↔ RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Connections_rungDefinite_all_iff_rh.solution

end

end RH.Connections

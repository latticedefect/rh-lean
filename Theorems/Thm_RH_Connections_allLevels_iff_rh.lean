-- GENERATED statement from intake/raw/plans_2026-11-08/loogle_connections/Connections.lean@8b655c1f (lines 1-153; commit 8b655c1f, the open inputs of the rung, fold, curve-tower, de Bruijn-Newman, Li and level doors are RH itself) :: RH.Connections.allLevels_iff_rh
-- (intake copy intake/raw/plans_2026-11-08/loogle_connections/Connections.lean; laid out at the pin as module Plans.Nov08.Connections = config preamble + lines 1-153 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit55 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_allLevels_iff_rh
import Definitions.Def_RH_Thesis_Transfer
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Connections

section
open Filter Topology

/-- Photon-free positivity holds at every integer level `n ≥ 2` (`PFLevel n`) if and only if Mathlib's `RiemannHypothesis` holds. Proof path: rh_of_allLevels (photon-free positivity at every integer level `n ≥ 2` implies RH) — that door's hypothesis is RH itself; the converse goes through windowPositivity_of_rh. -/
@[blueprint "thm:rh-connections-alllevels-iff-rh"]
theorem allLevels_iff_rh : (∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel n) ↔ RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Connections_allLevels_iff_rh.solution

end

end RH.Connections

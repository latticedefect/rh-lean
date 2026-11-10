-- GENERATED statement from intake/raw/plans_2026-11-08/loogle_connections/Connections.lean@8b655c1f (lines 1-153; commit 8b655c1f, the open inputs of the rung, fold, curve-tower, de Bruijn-Newman, Li and level doors are RH itself) :: RH.Connections.thesisRH_iff_rh
-- (intake copy intake/raw/plans_2026-11-08/loogle_connections/Connections.lean; laid out at the pin as module Plans.Nov08.Connections = config preamble + lines 1-153 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit55 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_thesisRH_iff_rh
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Connections

section
open Filter Topology

/-- The thesis statement of RH is equivalent to Mathlib's `RiemannHypothesis`: `RH.Thesis.RiemannHypothesis ↔ RiemannHypothesis`. Proof path: the hub equivalences leaf_iff_thesisRH and leaf_iff_mathlibRH, composed; it carries the doors that conclude the thesis RH over to Mathlib's statement. -/
@[blueprint "thm:rh-connections-thesisrh-iff-rh"]
theorem thesisRH_iff_rh : RH.Thesis.RiemannHypothesis ↔ RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Connections_thesisRH_iff_rh.solution

end

end RH.Connections

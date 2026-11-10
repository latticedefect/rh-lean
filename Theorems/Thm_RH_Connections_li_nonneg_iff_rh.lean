-- GENERATED statement from intake/raw/plans_2026-11-08/loogle_connections/Connections.lean@8b655c1f (lines 1-153; commit 8b655c1f, the open inputs of the rung, fold, curve-tower, de Bruijn-Newman, Li and level doors are RH itself) :: RH.Connections.li_nonneg_iff_rh
-- (intake copy intake/raw/plans_2026-11-08/loogle_connections/Connections.lean; laid out at the pin as module Plans.Nov08.Connections = config preamble + lines 1-153 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit55 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_li_nonneg_iff_rh
import Definitions.Def_RH_Jensen_DoorDeBruijn
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Connections

section
open Filter Topology

/-- Every `liCoeff n` is nonnegative if and only if Mathlib's `RiemannHypothesis` holds. Proof path: thesisRH_of_li_poly_lower (a polynomial lower bound on the Li coefficients implies the thesis RH) — the bound `0 ≤ liCoeff n` is RH itself; the converse is liCoeff_nonneg_of_thesisRH. -/
@[blueprint "thm:rh-connections-li-nonneg-iff-rh"]
theorem li_nonneg_iff_rh : (∀ n : ℕ, 0 ≤ RH.DoorDeBruijn.LiXi.liCoeff n) ↔ RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Connections_li_nonneg_iff_rh.solution

end

end RH.Connections

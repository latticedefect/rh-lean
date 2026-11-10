-- GENERATED statement from intake/raw/plans_2026-11-10/route_doors/RouteDoors.lean@9e6d9f73 (whole file; commit 9e6d9f73, the doors of the null-window, rung, photon and band results) :: RH.Connections.Wire.riemannHypothesis_of_regularizedL_ne_zero_renormalized
-- (intake copy intake/raw/plans_2026-11-10/route_doors/RouteDoors.lean; laid out at the pin as module Plans.Nov10.RouteDoors = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit60 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_Wire_riemannHypothesis_of_regularizedL_ne_zero_renormalized
import Definitions.Def_RH_PhotonSector_Leta0
import Definitions.Def_RH_PhotonSector_PhotonTower
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Connections.Wire

section

/-- Mathlib's `RiemannHypothesis` if `regularizedL s ≠ 0` for every `s` with `Re s > 1/2`, through the renormalized tower. Proof path: riemannHypothesis_of_renormalized (a renormalized tower with eventually zero-free levels implies RH) — the constant renormalized tower (renormalizedTower_of_zeroFree). -/
@[blueprint "thm:rh-connections-wire-riemannhypothesis-of-regularizedl-ne-zero-renormalized"]
theorem riemannHypothesis_of_regularizedL_ne_zero_renormalized
    (h : ∀ s ∈ RH.PhotonSector.U, RH.PhotonSector.regularizedL s ≠ 0) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Connections_Wire_riemannHypothesis_of_regularizedL_ne_zero_renormalized.solution

end

end RH.Connections.Wire

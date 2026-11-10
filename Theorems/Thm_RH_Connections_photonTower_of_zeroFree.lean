-- GENERATED statement from intake/raw/plans_2026-11-08/loogle_connections/Connections.lean@8b655c1f (lines 1-153; commit 8b655c1f, the open inputs of the rung, fold, curve-tower, de Bruijn-Newman, Li and level doors are RH itself) :: RH.Connections.photonTower_of_zeroFree
-- (intake copy intake/raw/plans_2026-11-08/loogle_connections/Connections.lean; laid out at the pin as module Plans.Nov08.Connections = config preamble + lines 1-153 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit55 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_photonTower_of_zeroFree
import Definitions.Def_RH_PhotonSector_Leta0
import Definitions.Def_RH_PhotonSector_PhotonTower
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Connections

section
open Filter Topology
open RH.PhotonSector

/-- If `regularizedL s ≠ 0` for every `s` with `Re s > 1/2` (`U`), there is a photon tower that is eventually zero-free on every compact part of `U`. Proof path: riemannHypothesis_of_photonTower (an eventually zero-free photon tower implies RH) — the constant tower from zero-freeness of `regularizedL`. -/
@[blueprint "thm:rh-connections-photontower-of-zerofree"]
theorem photonTower_of_zeroFree (h : ∀ s ∈ U, regularizedL s ≠ 0) : ∃ T : PhotonTower, T.LocallyZeroFree := by p2m_exact_reverting @P2MW.S_RH_Connections_photonTower_of_zeroFree.solution

end

end RH.Connections

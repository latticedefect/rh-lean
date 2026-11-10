-- GENERATED statement from intake/raw/plans_2026-11-08/loogle_connections/Connections.lean@8b655c1f (lines 1-153; commit 8b655c1f, the open inputs of the rung, fold, curve-tower, de Bruijn-Newman, Li and level doors are RH itself) :: RH.Connections.photonTower_iff_zeroFree
-- (intake copy intake/raw/plans_2026-11-08/loogle_connections/Connections.lean; laid out at the pin as module Plans.Nov08.Connections = config preamble + lines 1-153 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit55 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_photonTower_iff_zeroFree
import Definitions.Def_RH_PhotonSector_Leta0
import Definitions.Def_RH_PhotonSector_PhotonTower
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Connections

section
open Filter Topology
open RH.PhotonSector

/-- If `regularizedL 2 ≠ 0`: there is a photon tower eventually zero-free on every compact part of `U` if and only if `regularizedL s ≠ 0` for every `s ∈ U`. Proof path: riemannHypothesis_of_photonTower — that door's input is zero-freeness of `regularizedL` on `Re s > 1/2`, RH together with GRH for `χ₋₃`. -/
@[blueprint "thm:rh-connections-photontower-iff-zerofree"]
theorem photonTower_iff_zeroFree (h2 : regularizedL 2 ≠ 0) :
    (∃ T : PhotonTower, T.LocallyZeroFree) ↔ ∀ s ∈ U, regularizedL s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Connections_photonTower_iff_zeroFree.solution

end

end RH.Connections

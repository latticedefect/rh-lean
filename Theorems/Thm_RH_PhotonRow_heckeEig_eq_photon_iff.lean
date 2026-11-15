-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/PhotonRow.lean@b706eb3c (whole file; commit b706eb3c, plans 2026-11-08/connes quadratic: PhotonRow) :: RH.PhotonRow.heckeEig_eq_photon_iff
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/PhotonRow.lean; laid out at the pin as module Plans.Nov08.ConnesQuadPhotonRow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhotonRow_heckeEig_eq_photon_iff
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.PhotonRow

section
open Complex

/-- **The photon value is `p^ρ ∈ {p, 1}`.** For `p > 0`, `p^ρ + p^{1−ρ} = p + 1` exactly when `p^ρ = p` or `p^ρ = 1`.
Proof path: the Hecke value of a zero is compared with the photon's `p + 1`, the bottom band of the Toeplitz picture. -/
@[blueprint "thm:rh-photonrow-heckeeig-eq-photon-iff"]
theorem heckeEig_eq_photon_iff {p : ℝ} (hp : 0 < p) (ρ : ℂ) :
    (p : ℂ) ^ ρ + (p : ℂ) ^ (1 - ρ) = p + 1 ↔ (p : ℂ) ^ ρ = p ∨ (p : ℂ) ^ ρ = 1 := by p2m_exact_reverting @P2MW.S_RH_PhotonRow_heckeEig_eq_photon_iff.solution

end

end RH.PhotonRow

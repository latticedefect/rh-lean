-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/PhotonRow.lean@b706eb3c (whole file; commit b706eb3c, plans 2026-11-08/connes quadratic: PhotonRow) :: RH.PhotonRow.re_of_heckeEig_eq_photon
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/PhotonRow.lean; laid out at the pin as module Plans.Nov08.ConnesQuadPhotonRow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhotonRow_re_of_heckeEig_eq_photon
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.PhotonRow

section
open Complex

/-- **Only the edges of the strip take the photon value.** For `p > 1`, `p^ρ + p^{1−ρ} = p + 1` forces `Re ρ = 1` or
`Re ρ = 0`.
Proof path: places the photon band of the Toeplitz picture on the lines `Re s = 0, 1`. -/
@[blueprint "thm:rh-photonrow-re-of-heckeeig-eq-photon"]
theorem re_of_heckeEig_eq_photon {p : ℝ} (hp : 1 < p) {ρ : ℂ}
    (h : (p : ℂ) ^ ρ + (p : ℂ) ^ (1 - ρ) = p + 1) : ρ.re = 1 ∨ ρ.re = 0 := by p2m_exact_reverting @P2MW.S_RH_PhotonRow_re_of_heckeEig_eq_photon.solution

end

end RH.PhotonRow

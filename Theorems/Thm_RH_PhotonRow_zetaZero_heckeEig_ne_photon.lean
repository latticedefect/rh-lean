-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/PhotonRow.lean@b706eb3c (whole file; commit b706eb3c, plans 2026-11-08/connes quadratic: PhotonRow) :: RH.PhotonRow.zetaZero_heckeEig_ne_photon
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/PhotonRow.lean; laid out at the pin as module Plans.Nov08.ConnesQuadPhotonRow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhotonRow_zetaZero_heckeEig_ne_photon
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.PhotonRow

section
open Complex

/-- **No zero of ζ in the right half-plane takes the photon value.** For `p > 1` and `ρ` a zero of ζ with `Re ρ > 0`,
`p^ρ + p^{1−ρ} ≠ p + 1`.
Proof path: the photon band is empty for ζ by the nonvanishing of ζ on `Re s = 1`; the middle band is what RH needs. -/
@[blueprint "thm:rh-photonrow-zetazero-heckeeig-ne-photon"]
theorem zetaZero_heckeEig_ne_photon {p : ℝ} (hp : 1 < p) {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (hre : 0 < ρ.re) : (p : ℂ) ^ ρ + (p : ℂ) ^ (1 - ρ) ≠ p + 1 := by p2m_exact_reverting @P2MW.S_RH_PhotonRow_zetaZero_heckeEig_ne_photon.solution

end

end RH.PhotonRow

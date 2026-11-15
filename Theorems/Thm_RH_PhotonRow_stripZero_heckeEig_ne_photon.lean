-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/PhotonRow.lean@b706eb3c (whole file; commit b706eb3c, plans 2026-11-08/connes quadratic: PhotonRow) :: RH.PhotonRow.stripZero_heckeEig_ne_photon
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/PhotonRow.lean; laid out at the pin as module Plans.Nov08.ConnesQuadPhotonRow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhotonRow_stripZero_heckeEig_ne_photon
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.PhotonRow

section
open Complex

/-- **No strip zero takes the photon value.** For `p > 1` and `ρ` a zero of ζ with `0 < Re ρ < 1`,
`p^ρ + p^{1−ρ} ≠ p + 1`.
Proof path: empties the photon band of the Toeplitz picture for the strip zeros that `badRungs` counts. -/
@[blueprint "thm:rh-photonrow-stripzero-heckeeig-ne-photon"]
theorem stripZero_heckeEig_ne_photon {p : ℝ} (hp : 1 < p) {ρ : ℂ} (hρ : RH.FoldOrbits.StripZero ρ) :
    (p : ℂ) ^ ρ + (p : ℂ) ^ (1 - ρ) ≠ p + 1 := by p2m_exact_reverting @P2MW.S_RH_PhotonRow_stripZero_heckeEig_ne_photon.solution

end

end RH.PhotonRow

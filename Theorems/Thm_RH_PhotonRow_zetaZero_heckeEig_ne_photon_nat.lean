-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/PhotonRow.lean@b706eb3c (whole file; commit b706eb3c, plans 2026-11-08/connes quadratic: PhotonRow) :: RH.PhotonRow.zetaZero_heckeEig_ne_photon_nat
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/PhotonRow.lean; laid out at the pin as module Plans.Nov08.ConnesQuadPhotonRow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhotonRow_zetaZero_heckeEig_ne_photon_nat
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.PhotonRow

section
open Complex

/-- **The same at an integer `p ≥ 2`**, with `p` cast from `ℕ` as in the window Hecke operator `heckeW p`.
Proof path: the photon band at every prime, in the form the window Hecke symbol uses. -/
@[blueprint "thm:rh-photonrow-zetazero-heckeeig-ne-photon-nat"]
theorem zetaZero_heckeEig_ne_photon_nat {p : ℕ} (hp : 2 ≤ p) {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (hre : 0 < ρ.re) : (p : ℂ) ^ ρ + (p : ℂ) ^ (1 - ρ) ≠ (p : ℂ) + 1 := by p2m_exact_reverting @P2MW.S_RH_PhotonRow_zetaZero_heckeEig_ne_photon_nat.solution

end

end RH.PhotonRow

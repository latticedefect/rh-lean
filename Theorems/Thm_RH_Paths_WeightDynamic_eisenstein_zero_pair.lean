-- GENERATED statement from intake/raw/plans_2026-11-01/paths/WeightDynamic.lean@1ff5e1db (whole file; commit 1ff5e1db, L(n^j,s), L(sigma_j,s) and the shifted zero copies) :: RH.Paths.WeightDynamic.eisenstein_zero_pair
-- (intake copy intake/raw/plans_2026-11-01/paths/WeightDynamic.lean; laid out at the pin as module Plans.Nov01.WeightDynamic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_WeightDynamic_eisenstein_zero_pair
import Mathlib.Data.Complex.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Paths.WeightDynamic

section
open Complex

/-- If ζ(ρ) = 0, then ζ(ρ)ζ(ρ-j) = 0 and ζ(ρ+j)ζ(ρ+j-j) = 0. -/
@[blueprint "thm:rh-paths-weightdynamic-eisenstein-zero-pair"]
theorem eisenstein_zero_pair (j : ℕ) {ρ : ℂ} (hρ : riemannZeta ρ = 0) :
    riemannZeta ρ * riemannZeta (ρ - j) = 0 ∧ riemannZeta (ρ + j) * riemannZeta (ρ + j - j) = 0 := by p2m_exact_reverting @P2MW.S_RH_Paths_WeightDynamic_eisenstein_zero_pair.solution

end

end RH.Paths.WeightDynamic

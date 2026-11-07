-- GENERATED statement from intake/raw/plans_2026-11-01/paths/WeightDynamic.lean@1ff5e1db (whole file; commit 1ff5e1db, L(n^j,s), L(sigma_j,s) and the shifted zero copies) :: RH.Paths.WeightDynamic.eisenstein_offset
-- (intake copy intake/raw/plans_2026-11-01/paths/WeightDynamic.lean; laid out at the pin as module Plans.Nov01.WeightDynamic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_WeightDynamic_eisenstein_offset
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Paths.WeightDynamic

section
open Complex

/-- If Re ρ = 1/2, then ρ and ρ + j lie at real distance -j/2 and +j/2 from (j+1)/2. -/
@[blueprint "thm:rh-paths-weightdynamic-eisenstein-offset"]
theorem eisenstein_offset (j : ℕ) {ρ : ℂ} (h : ρ.re = 1 / 2) :
    ρ.re - ((j : ℝ) + 1) / 2 = -((j : ℝ) / 2) ∧ (ρ + j).re - ((j : ℝ) + 1) / 2 = (j : ℝ) / 2 := by p2m_exact_reverting @P2MW.S_RH_Paths_WeightDynamic_eisenstein_offset.solution

end

end RH.Paths.WeightDynamic

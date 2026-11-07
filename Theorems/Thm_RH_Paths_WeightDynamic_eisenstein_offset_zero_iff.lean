-- GENERATED statement from intake/raw/plans_2026-11-01/paths/WeightDynamic.lean@1ff5e1db (whole file; commit 1ff5e1db, L(n^j,s), L(sigma_j,s) and the shifted zero copies) :: RH.Paths.WeightDynamic.eisenstein_offset_zero_iff
-- (intake copy intake/raw/plans_2026-11-01/paths/WeightDynamic.lean; laid out at the pin as module Plans.Nov01.WeightDynamic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_WeightDynamic_eisenstein_offset_zero_iff
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Paths.WeightDynamic

section
open Complex

/-- j/2 = 0 if and only if j = 0. -/
@[blueprint "thm:rh-paths-weightdynamic-eisenstein-offset-zero-iff"]
theorem eisenstein_offset_zero_iff (j : ℕ) : (j : ℝ) / 2 = 0 ↔ j = 0 := by p2m_exact_reverting @P2MW.S_RH_Paths_WeightDynamic_eisenstein_offset_zero_iff.solution

end

end RH.Paths.WeightDynamic

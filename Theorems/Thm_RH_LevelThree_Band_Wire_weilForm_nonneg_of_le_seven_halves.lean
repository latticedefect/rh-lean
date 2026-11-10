-- GENERATED statement from intake/raw/plans_2026-11-10/band_level/BandLevel.lean@ae353323 (whole file; commit ae353323, the band theorem at x = 7/2 in the DAG's definitions) :: RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves
-- (intake copy intake/raw/plans_2026-11-10/band_level/BandLevel.lean; laid out at the pin as module Plans.Nov10.BandLevel = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit59 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevelThree_Band_Wire_weilForm_nonneg_of_le_seven_halves
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.LevelThree.Band.Wire

section

/-- For every level `1 < y ≤ 7/2`, `0 ≤ weilForm y g` for every window `g` of level `y`, with no pole-moment condition. Proof path: rh_of_allLevels and riemannHypothesis_of_widen_core (positivity at every level implies RH) — the levels up to `7/2` hold outright, the whole form included, which is the case `n = 2` of the widening step and more. -/
@[blueprint "thm:rh-levelthree-band-wire-weilform-nonneg-of-le-seven-halves"]
theorem weilForm_nonneg_of_le_seven_halves {y : ℝ} (hy : 1 < y) (hy' : y ≤ 7 / 2) (g : ℝ → ℝ)
    (hg : RH.Thesis.IsWindow y g) : 0 ≤ RH.Thesis.weilForm y g := by p2m_exact_reverting @P2MW.S_RH_LevelThree_Band_Wire_weilForm_nonneg_of_le_seven_halves.solution

end

end RH.LevelThree.Band.Wire

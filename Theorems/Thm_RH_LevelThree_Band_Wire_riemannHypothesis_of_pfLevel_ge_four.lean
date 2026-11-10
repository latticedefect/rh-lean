-- GENERATED statement from intake/raw/plans_2026-11-10/route_doors/RouteDoors.lean@9e6d9f73 (whole file; commit 9e6d9f73, the doors of the null-window, rung, photon and band results) :: RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four
-- (intake copy intake/raw/plans_2026-11-10/route_doors/RouteDoors.lean; laid out at the pin as module Plans.Nov10.RouteDoors = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit60 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevelThree_Band_Wire_riemannHypothesis_of_pfLevel_ge_four
import Definitions.Def_RH_Thesis_Transfer
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.LevelThree.Band.Wire

section

/-- Mathlib's `RiemannHypothesis` from photon-free positivity `PFLevel n` at every integer level `n ≥ 4`. Proof path: rh_of_allLevels (photon-free positivity at every integer level `n ≥ 2` implies RH) — the levels `2` and `3` lie in the band `(1, 7/2]` (pfLevel_of_le_seven_halves), so only `n ≥ 4` is left. -/
@[blueprint "thm:rh-levelthree-band-wire-riemannhypothesis-of-pflevel-ge-four"]
theorem riemannHypothesis_of_pfLevel_ge_four (h : ∀ n : ℕ, 4 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_LevelThree_Band_Wire_riemannHypothesis_of_pfLevel_ge_four.solution

end

end RH.LevelThree.Band.Wire

-- GENERATED statement from intake/raw/plans_2026-11-09/level_three_wire/LevelThreeWire.lean@33742946 (whole file; commit 33742946, the widening step split at n = 2: level 3 on the path to the root) :: RH.Stitch.TransferStep.widen_core_two
-- (intake copy intake/raw/plans_2026-11-09/level_three_wire/LevelThreeWire.lean; laid out at the pin as module Plans.Nov09.LevelThreeWire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit52 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Stitch_TransferStep_widen_core_two
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic

namespace RH.Stitch.TransferStep

section
open RH.Thesis

/-- The widening step at `n = 2`: `0 ≤ weilForm 2 g` for every window `g` of level `2 + 1` with zero pole moment, the two levels written as the natural number `2` cast to the reals. Proof path: riemannHypothesis_of_widen_core (the widening step at every `n ≥ 2` implies RH) — the case `n = 2` of that door's hypothesis, from photon-free positivity at level 3 through widen_core_iff. -/
@[blueprint "thm:rh-stitch-transferstep-widen-core-two"]
theorem widen_core_two :
    ∀ g : ℝ → ℝ, IsWindow (((2 : ℕ) : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm ((2 : ℕ) : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_Stitch_TransferStep_widen_core_two.solution

end

end RH.Stitch.TransferStep

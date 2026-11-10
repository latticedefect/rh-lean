-- GENERATED statement from intake/raw/plans_2026-11-09/level_three_wire/LevelThreeWire.lean@33742946 (whole file; commit 33742946, the widening step split at n = 2: level 3 on the path to the root) :: RH.Stitch.TransferStep.widen_core_of_ge_three
-- (intake copy intake/raw/plans_2026-11-09/level_three_wire/LevelThreeWire.lean; laid out at the pin as module Plans.Nov09.LevelThreeWire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit52 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Stitch_TransferStep_widen_core_of_ge_three
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic

namespace RH.Stitch.TransferStep

section
open RH.Thesis

/-- If the widening step holds at every natural number `n ≥ 3`, it holds at every `n ≥ 2`: for `n ≥ 2` with `PFLevel n`, `0 ≤ weilForm n g` for every window `g` of level `n + 1` with zero pole moment. Proof path: riemannHypothesis_of_widen_core (the widening step at every `n ≥ 2` implies RH) — reduces that door's hypothesis to `n ≥ 3`; the case `n = 2` is widen_core_two. -/
@[blueprint "thm:rh-stitch-transferstep-widen-core-of-ge-three"]
theorem widen_core_of_ge_three
    (hge3 : ∀ n : ℕ, 3 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g)
    (n : ℕ) (hn : 2 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_Stitch_TransferStep_widen_core_of_ge_three.solution

end

end RH.Stitch.TransferStep

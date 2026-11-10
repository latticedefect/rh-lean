-- VENDORED from intake/raw/plans_2026-11-09/level_three_wire/LevelThreeWire.lean@33742946 (whole file; commit 33742946, the widening step split at n = 2: level 3 on the path to the root): the module laid out at Gate A as Plans.Nov09.LevelThreeWire, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit52. Do not edit; regenerate.
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_iff
import Theorems.Thm_RH_LevelThree_KernelBlock_pfLevel_three_kernel

/-!
# The widening step split at `n = 2`

The widening step asks, for every natural number `n ≥ 2` with photon-free positivity at level `n`, that `weilForm n` be
nonnegative on the windows of level `n + 1` with zero pole moment. At `n = 2` that is photon-free positivity at level 3
(`widen_core_iff`), which `pfLevel_three_kernel` states. So the step at every `n ≥ 2` follows from the step at every `n ≥ 3`.
-/

namespace RH.Stitch.TransferStep

open RH.Thesis

/-- The widening step at `n = 2`: `0 ≤ weilForm 2 g` for every window `g` of level `2 + 1` with zero pole moment, the two
levels written as the natural number `2` cast to the reals. Proof path: riemannHypothesis_of_widen_core (the widening step at
every `n ≥ 2` implies RH) — the case `n = 2` of that door's hypothesis, from photon-free positivity at level 3 through
widen_core_iff. -/
theorem widen_core_two_vendored :
    ∀ g : ℝ → ℝ, IsWindow (((2 : ℕ) : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm ((2 : ℕ) : ℝ) g :=
  (widen_core_iff (n := 2) le_rfl).mpr
    ((show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num) ▸ RH.LevelThree.KernelBlock.pfLevel_three_kernel)




/-- If the widening step holds at every natural number `n ≥ 3`, it holds at every `n ≥ 2`: for `n ≥ 2` with `PFLevel n`,
`0 ≤ weilForm n g` for every window `g` of level `n + 1` with zero pole moment. Proof path: riemannHypothesis_of_widen_core
(the widening step at every `n ≥ 2` implies RH) — reduces that door's hypothesis to `n ≥ 3`; the case `n = 2` is
widen_core_two. -/
theorem widen_core_of_ge_three_vendored
    (hge3 : ∀ n : ℕ, 3 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g)
    (n : ℕ) (hn : 2 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g :=
  (Nat.eq_or_lt_of_le hn).elim (fun h2 => h2 ▸ widen_core_two_vendored) (fun h3 => hge3 n h3 h)

end RH.Stitch.TransferStep

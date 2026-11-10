-- VENDORED from intake/raw/plans_2026-11-09/shell_door/ShellDoor.lean@a475a979 (whole file; commit a475a979, the shell door: RH from the step below 10^10 and the cross-term inequality from 10^10): the module laid out at Gate A as Plans.Nov09.ShellDoor, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit57. Do not edit; regenerate.
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_of_ge_three
import Theorems.Thm_RH_Connections_WidenShell_widen_core_of_crossBound

/-!
# The shell door

`riemannHypothesis_of_widen_core` gives RH from the widening step at every `n ≥ 2`; `widen_core_of_ge_three` reduces that
to `n ≥ 3`; from `n = 10 ^ 10` on, `widen_core_of_crossBound` gives the step from the cross-term inequality. Applied to
each other they are a door: RH from the step at `3 ≤ n < 10 ^ 10` and the cross-term inequality at `n ≥ 10 ^ 10`.
-/

namespace RH.Connections.WidenShell

open RH.Thesis

/-- RH from the shell route: if the widening step holds at every natural number `n` with `3 ≤ n < 10 ^ 10` (given
`PFLevel n`, `0 ≤ weilForm n g` for every window `g` of level `n + 1` with zero pole moment), and `CrossBound n` holds at
every `n ≥ 10 ^ 10` with `PFLevel n`, then Mathlib's `RiemannHypothesis` holds. Proof path: the shell route, a door of its
own — riemannHypothesis_of_widen_core (the widening step at every `n ≥ 2` implies RH) applied to widen_core_of_ge_three
and, from `10 ^ 10` on, to widen_core_of_crossBound; its two hypotheses are what the route leaves. -/
theorem riemannHypothesis_of_crossBound_vendored
    (hlow : ∀ n : ℕ, 3 ≤ n → n < 10 ^ 10 → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g)
    (hC : ∀ n : ℕ, 10 ^ 10 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) → CrossBound n) :
    _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core fun n hn h =>
    RH.Stitch.TransferStep.widen_core_of_ge_three
      (fun m hm hPF g hg hM => (Nat.lt_or_ge m (10 ^ 10)).elim
        (fun hlt => hlow m hm hlt hPF g hg hM)
        (fun hge => widen_core_of_crossBound m hge hPF (hC m hge hPF) g hg hM)) n hn h

end RH.Connections.WidenShell

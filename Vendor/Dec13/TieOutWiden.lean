-- VENDORED from intake/raw/plans_2026-12-13/rh_tie_out/TieOutWiden.lean@20043e34d (whole file; commit 20043e34d, the widening step at every n >= 3 from RiemannHypothesis): the module laid out at Gate A as Plans.Dec13.TieOutWiden, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit66. Do not edit; regenerate.
import Theorems.Thm_RH_ConnectLeeYang_widen_core_iff_riemannHypothesis

/-!
# TieOutWiden — the live path's open statement from RH

`RH.Stitch.TransferStep.widen_core_ge_three`, the widening step from level `n` to `n + 1` for `n ≥ 3`, as a consequence of
`RiemannHypothesis`, through the record's equivalence `RH.ConnectLeeYang.widen_core_iff_riemannHypothesis` (whose left
side is the step at every `n ≥ 2`).
-/

/-- `RiemannHypothesis` gives the widening step at every `n ≥ 3`: from photon-free positivity at level `n`, every window of
level `n + 1` with zero pole moment has `0 ≤ weilForm n g`, with the hypotheses and conclusion of
`RH.Stitch.TransferStep.widen_core_ge_three`. On the proof path it closes the one open statement the root reaches from the
root's statement, through `RH.ConnectLeeYang.widen_core_iff_riemannHypothesis`. -/
theorem RH.TieOut.Open.Stitch.TransferStep.widen_core_ge_three_vendored (h : RiemannHypothesis) (n : ℕ) (hn : 3 ≤ n)
    (hpf : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
      0 ≤ RH.Thesis.weilForm (n : ℝ) g :=
  RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.mpr h n (by omega) hpf

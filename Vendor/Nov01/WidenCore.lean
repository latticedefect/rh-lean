-- VENDORED from intake/raw/plans_2026-11-01/stitch/WidenCore.lean@17f6482 (whole file; namespaces RH.Stitch.TransferStep and RH.Stitch): the module laid out at Gate A as Plans.Nov01.WidenCore, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit22. Do not edit; regenerate.
import Vendor.Nov01.Stitch

/-!
# RH from the integer widening step (2026-11-01, unit 22)
Tom: "stitch to close Riemann with so-rry and let a sonnet find it".

`Stitch.lean`'s `riemann_hypothesis_stitched` with its single remaining hole, `RH.Stitch.TransferStep.widen_core`, turned into
a hypothesis. `Plans.Nov01.Stitch` is `Stitch.lean` laid out without its hole and the declarations that use it (unit 22's
config `spans`): this file needs only `photonFree_le_two_vendored` (the proved base case `1 < x ≤ 2`), `weilForm_succ_eq_vendored`, and the
sealed `pfLevel_mono`, `zeta_ne_zero_of_base_and_transfer`, `riemann_hypothesis_of_zeta_ne_zero`, all imported through it.

* `step_succ_of_widen_core_vendored`, `transfer_step_of_widen_core_vendored`: `Stitch.lean`'s `step_succ` and `transfer_step_of_core`, the same
  proofs with the core as a hypothesis.
* `riemannHypothesis_of_widen_core_vendored`: RH from the core. The core at `n` is equivalent to `PFLevel (n + 1)` given level `n + 1`
  windows (`widen_core_iff_vendored`), so the hypothesis is RH-strength.
-/

namespace RH.Stitch.TransferStep

open RH.Thesis

/-- `step_succ` with the core as a hypothesis: one integer step. -/
theorem step_succ_of_widen_core_vendored
    (hcore : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g)
    (n : ℕ) (hn : 2 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) := by
  intro g hg hM
  rw [weilForm_succ_eq_vendored hn hg]
  exact hcore n hn h g hg hM

/-- `transfer_step_of_core` with the core as a hypothesis: the real-variable transfer step. -/
theorem transfer_step_of_widen_core_vendored
    (hcore : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) :
    ∀ x : ℝ, 2 ≤ x → RH.Thesis.Transfer.PFLevel x →
      ∀ y : ℝ, x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y := by
  intro x hx hPF y hxy hyx
  set m : ℕ := ⌊x⌋₊ with hm
  have hm2 : 2 ≤ m := by
    have := Nat.le_floor (show ((2 : ℕ) : ℝ) ≤ x by simpa using hx)
    exact this
  have hmx : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxm : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hm_cast : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have h0 : RH.Thesis.Transfer.PFLevel (m : ℝ) :=
    RH.Thesis.Transfer.pfLevel_mono (by linarith) hmx hPF
  have h1 : RH.Thesis.Transfer.PFLevel ((m : ℝ) + 1) := step_succ_of_widen_core_vendored hcore m hm2 h0
  have h2 : RH.Thesis.Transfer.PFLevel (((m + 1 : ℕ) : ℝ) + 1) :=
    step_succ_of_widen_core_vendored hcore (m + 1) (by omega) (by simpa using h1)
  have h2' : RH.Thesis.Transfer.PFLevel ((m : ℝ) + 2) := by
    have : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    rwa [this] at h2
  exact RH.Thesis.Transfer.pfLevel_mono (by linarith) (by linarith) h2'

end RH.Stitch.TransferStep

namespace RH.Stitch

open RH.Thesis

/-- **RH from the integer widening step.** The stitched proof with its one hole as a hypothesis: if, for every integer
`n ≥ 2`, photon-free positivity at level `n` gives `0 ≤ weilForm n g` on every pole-free window `g` of level `n + 1`, then
Mathlib's `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_widen_core_vendored
    (hcore : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) :
    _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero
    (RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer
      (fun x hx hx2 g hg hM => RH.Stitch.B2.photonFree_le_two_vendored x hx hx2 g hg hM)
      (RH.Stitch.TransferStep.transfer_step_of_widen_core_vendored hcore))

end RH.Stitch

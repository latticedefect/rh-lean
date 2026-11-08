import PairExcess
import FixedHeightDefect

/-!
V247 optional corollary: the pair-excess bound read on the unchanged
`DesertTargetAudit.fixedZeroKernel` (delta := δ, gamma - t := u, log X := L).
A statement about the explicit kernel only; it is not an explicit formula.
-/

namespace DesertTargetAudit.V247

/-- The existing fixed-zero kernel is `pairKernel` at `u = gamma - t`, `L = log X`. -/
theorem fixedZeroKernel_eq_pairKernel (delta gamma X t : ℝ) :
    DesertTargetAudit.fixedZeroKernel delta gamma X t =
      pairKernel delta (gamma - t) (Real.log X) := by
  unfold DesertTargetAudit.fixedZeroKernel pairKernel
  push_cast
  rfl

/-- Lemma L1 on `fixedZeroKernel`: for `X > 1`, `gamma ≠ t` and `|delta| log X ≤ 1`. -/
theorem fixedZeroKernel_pairExcess_re_le (delta gamma X t : ℝ) (hX : 1 < X)
    (hδ : |delta| * Real.log X ≤ 1) (hγ : gamma ≠ t) :
    |(DesertTargetAudit.fixedZeroKernel delta gamma X t
        + DesertTargetAudit.fixedZeroKernel (-delta) gamma X t
        - 2 * DesertTargetAudit.fixedZeroKernel 0 gamma X t).re|
      ≤ 36 * delta ^ 2 * Real.log X * min (Real.log X ^ 2) (1 / (gamma - t) ^ 2) := by
  simp only [fixedZeroKernel_eq_pairKernel]
  exact pairExcess_re_le delta (gamma - t) (Real.log X) (Real.log_pos hX) hδ
    (sub_ne_zero.mpr hγ)

end DesertTargetAudit.V247

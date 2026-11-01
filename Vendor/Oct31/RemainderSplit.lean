-- VENDORED from intake/raw/plans_2026-10-31/ricci/RemainderSplit.lean@591b577 (namespace RH.Thesis.Ricci): the module laid out at Gate A as Plans.Oct31.RemainderSplit, minus the
-- declarations frozen in [], namespaces {'CFSG': 'RH.CFSG'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit17. Do not edit; regenerate.
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-!
# The golden pair's share of the thesis's 137 remainder (2026-10-31)
The thesis (ch. 6 §6.1.3) writes `α⁻¹ = 137 + δ + Tr[B(βI - B)⁻¹]`, `B = B₂(167)`. Its charpoly is
`(x - 3)(x² + x - 1)·P₁₂(x)`; the involution `B(167)` is `-1` exactly on the golden pair (roots `-φ`, `-ψ`) and `+1` on the
other 13 (receipt `compute/receipts/2026-10-31_remainder_split/`). The golden (W = −1) share of the remainder is
`(2 - β)/(β² + β - 1)`, negative for `β > 2`. LSP-checked at the pin, pure trio. Intake (not built).
-/

open Real

namespace RH.Thesis.Ricci

theorem pair_resolvent_share {a b β : ℝ} (hs : a + b = 1) (hp : a * b = -1) (h : β ^ 2 + β - 1 ≠ 0) :
    (-a) / (β - -a) + (-b) / (β - -b) = (2 - β) / (β ^ 2 + β - 1) := by
  have hfac : β ^ 2 + β - 1 = (β + a) * (β + b) := by linear_combination (-β) * hs - hp
  have h1 : β + a ≠ 0 := by intro h0; apply h; rw [hfac, h0, zero_mul]
  have h2 : β + b ≠ 0 := by intro h0; apply h; rw [hfac, h0, mul_zero]
  rw [sub_neg_eq_add, sub_neg_eq_add, hfac, div_add_div _ _ h1 h2,
    div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h1 h2)]
  linear_combination ((β + a) * (β + b)) * ((-β) * hs - 2 * hp)

theorem pair_roots {a b : ℝ} (hs : a + b = 1) (hp : a * b = -1) :
    (-a) ^ 2 + (-a) - 1 = 0 ∧ (-b) ^ 2 + (-b) - 1 = 0 :=
  ⟨by linear_combination a * hs - hp, by linear_combination b * hs - hp⟩

/-- **The golden (W = −1) share of `Tr[B(βI - B)⁻¹]`.** -/
theorem golden_resolvent_share_vendored (β : ℝ) (h : β ^ 2 + β - 1 ≠ 0) :
    (-goldenRatio) / (β - -goldenRatio) + (-goldenConj) / (β - -goldenConj) = (2 - β) / (β ^ 2 + β - 1) :=
  pair_resolvent_share goldenRatio_add_goldenConj goldenRatio_mul_goldenConj h

theorem golden_pair_roots_vendored : (-goldenRatio) ^ 2 + (-goldenRatio) - 1 = 0 ∧
    (-goldenConj) ^ 2 + (-goldenConj) - 1 = 0 :=
  pair_roots goldenRatio_add_goldenConj goldenRatio_mul_goldenConj

/-- For `β > 2` (in particular `β = α⁻¹`) the golden share is negative. -/
theorem golden_resolvent_share_neg_vendored {β : ℝ} (hβ : 2 < β) : (2 - β) / (β ^ 2 + β - 1) < 0 :=
  div_neg_of_neg_of_pos (by linarith) (by nlinarith)

end RH.Thesis.Ricci

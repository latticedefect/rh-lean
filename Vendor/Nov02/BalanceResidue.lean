-- VENDORED from intake/raw/plans_2026-11-02/digamma_fix/BalanceResidue.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e): the module laid out at Gate A as Plans.Nov02.BalanceResidue, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit27. Do not edit; regenerate.
import Mathlib

/-!
# The gamma-margin `2 + γ − log 4π > 0` from the 31st harmonic number (2026-11-02)

Tom: "so do you deploy a sonnet to fix all of them" (item D of the digamma bypasses, `digamma_harmonics/MAP.md` §1D item 19 and §4 rank 5:
`balance_residue_pos_vendored`, "the 2λ₁ > 0 'barely-true' margin", not sealed in the DAG).

Port (copy-and-fix) of `balance_residue_pos_vendored` and `balance_constant_vendored` from the thesis's
`lean_rh_final/RiemannHypothesis/BalanceLimit.lean` (intake copy `intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/BalanceLimit.lean`).
Mathlib only (no DAG import needed; the statement has no DAG definition in it). Intake file, not built; checked with the lean-lsp tools only.

The point: RH is "barely true" because `2 + γ ≈ log 4π` (they agree to `0.046`), and the margin is a harmonic-number fact. Mathlib's own
`one_half_lt_eulerMascheroniConstant` (`γ > 1/2`) is too weak (`log 4π − 2 ≈ 0.531`); here `γ > H₃₁ − log 32 = H₃₁ − 5 log 2 > 0.5615`
from `Real.eulerMascheroniSeq_lt_eulerMascheroniConstant`, `harmonic 31` evaluated exactly by `norm_num`.

## What is proved (axioms: `propext`, `Classical.choice`, `Quot.sound` only)

* `euler_gt_harmonic_31_vendored : H₃₁ − 5 log 2 < γ` and `euler_gt_vendored : 0.5615 < γ`.
* `log_pi_lt_vendored : log π < 1.1448` (Taylor of `exp` to order 4 and `π < 3.1416`; the thesis used the cruder `log x ≤ x/e` giving `1.1558`).
* `balance_constant_vendored : (2L) − (2L − 2g − 2) + (−g − log π) + (−2 log 2) = 2 + g − log 4π` (the four-line balance sheet, pure algebra).
* `balance_residue_pos_vendored : 0 < 2 + γ − log (4π)`.
* `balance_residue_gt_vendored : 0.03 < 2 + γ − log (4π)` (true value `0.0461914…`; the sharper `log π` bound buys the extra `0.01` over the thesis's
  `0.019` margin).
-/

namespace RH.Plans.DigammaFix.BalanceResidue

/-- `H₃₁ − 5 log 2 < γ`: the increasing sequence `H_n − log(n+1)` at `n = 31`, `32 = 2⁵`. -/
theorem euler_gt_harmonic_31_vendored :
    ((harmonic 31 : ℚ) : ℝ) - 5 * Real.log 2 < Real.eulerMascheroniConstant := by
  have hseq := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 31
  have hseq_eq : Real.eulerMascheroniSeq 31 = ((harmonic 31 : ℚ) : ℝ) - Real.log 32 := by
    unfold Real.eulerMascheroniSeq
    norm_num
  have hlog32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hseq_eq, hlog32] at hseq
  exact hseq

/-- `γ > 0.5615` (true value `0.5772…`), from `H₃₁ = 290774257297357/72201776446800`. -/
theorem euler_gt_vendored : (0.5615 : ℝ) < Real.eulerMascheroniConstant := by
  have h := euler_gt_harmonic_31_vendored
  have hharm : ((harmonic 31 : ℚ) : ℝ) = 290774257297357 / 72201776446800 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hlog2U : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  rw [hharm] at h
  norm_num at hlog2U ⊢
  linarith

/-- `log π < 1.1448` (true value `1.14473…`). -/
theorem log_pi_lt_vendored : Real.log Real.pi < 1.1448 := by
  rw [Real.log_lt_iff_lt_exp Real.pi_pos]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.sum_le_exp_of_nonneg (x := (0.1448 : ℝ)) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [Nat.factorial] at h2
  have h3 : Real.exp 1.1448 = Real.exp 1 * Real.exp 0.1448 := by
    rw [← Real.exp_add]; norm_num
  rw [h3]
  have h4 := Real.pi_lt_d4
  nlinarith [Real.exp_pos 0.1448, Real.exp_pos 1]

/-- The four renormalised balance-sheet lines sum to `2 + g − log 4π` (pole `2L`, comb `2L − 2g − 2`, thermal `−g − log π`, tower
`−2 log 2`), for every `L` and `g`; with `g = γ` this is the ledger's line-by-line identity. -/
theorem balance_constant_vendored (L g : ℝ) :
    (2 * L) - (2 * L - 2 * g - 2) + (-g - Real.log Real.pi) + (-2 * Real.log 2)
      = 2 + g - Real.log (4 * Real.pi) := by
  have hlog4pi : Real.log (4 * Real.pi) = Real.log 4 + Real.log Real.pi :=
    Real.log_mul (by norm_num) Real.pi_ne_zero
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hlog4pi, hlog4]
  ring

/-- `log(4π) = 2 log 2 + log π`. -/
theorem log_four_pi : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
  rw [Real.log_mul (by norm_num) Real.pi_ne_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

/-- **The quantitative margin:** `0.03 < 2 + γ − log 4π` (true value `0.0461914…`, the thesis's `2λ₁`). -/
theorem balance_residue_gt_vendored : (0.03 : ℝ) < 2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by
  have hg := euler_gt_vendored
  have hp := log_pi_lt_vendored
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  rw [log_four_pi]
  norm_num at hg hp h2 ⊢
  linarith

/-- **The residue is positive with the actual Euler–Mascheroni constant:** `2λ₁ = 2 + γ − log(4π) > 0`. The margin
is a harmonic-number inequality (`γ > H₃₁ − log 32`). -/
theorem balance_residue_pos_vendored : 0 < 2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) :=
  lt_trans (by norm_num) balance_residue_gt_vendored

end RH.Plans.DigammaFix.BalanceResidue

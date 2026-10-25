import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Ring.Unbundled.Basic

/-!
# The backward chain — per-place knife edge (comb side)

Ledger (`proof.md`): "THE BACKWARD CHAIN — goal-rooted, one scalar per window" and
"JANUARY HAD THE STATEMENT — §7.8.6". The σ-twisted Weil form's prime weights are
`Λ(n)·(n^(−σ) + n^(σ−1))` (script 94, registered check A2). This module states the
per-place law: **the weight is minimal exactly on the critical line σ = 1/2** —
AM–GM with `r² = a·b = n⁻¹` (`two_mul_le_add_of_sq_eq_mul`), equality iff σ = ½.
This is the comb term of Theorem 2 (the F-law); the archimedean and pole terms are
measured by script 94 and carried by the sibling modules.

Every statement here is meaning-fixed by the ledger; proofs may be filled by
grinders but statements are not to be altered (Authority Rule).
-/

namespace ClassicalRH.Confluence.BackwardChain

open Real

/-- **January §7.8.6, per-place knife edge (comb side).** For n ≥ 1 the σ-twisted
    prime weight `n^(−σ) + n^(σ−1)` dominates its critical-line value `2·n^(−1/2)`:
    AM–GM with `(n^(−1/2))² = n^(−σ) · n^(σ−1)`. The subtracted comb is therefore
    minimal on the line — the form is maximal there, per place, before the
    archimedean terms move. -/
theorem comb_weight_ge (n : ℝ) (hn : 1 ≤ n) (σ : ℝ) :
    2 * n ^ (-(1 : ℝ) / 2) ≤ n ^ (-σ) + n ^ (σ - 1) := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have hn0' : 0 ≤ n := hn0.le
  have ha : 0 ≤ n ^ (-σ) := Real.rpow_nonneg hn0' _
  have hb : 0 ≤ n ^ (σ - 1) := Real.rpow_nonneg hn0' _
  have hexp : -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -σ + (σ - 1) := by ring
  have ht : (n ^ (-(1 : ℝ) / 2)) ^ 2 = n ^ (-σ) * n ^ (σ - 1) := by
    rw [pow_two, ← Real.rpow_add hn0, ← Real.rpow_add hn0, hexp]
  exact two_mul_le_add_of_sq_eq_mul ha hb ht

/-- **The knife edge is exactly the line.** For n > 1, equality in `comb_weight_ge`
    holds iff σ = 1/2: the two legs `n^(−σ)`, `n^(σ−1)` coincide only when
    −σ = σ − 1. Zero margin at every place simultaneously — the (1−2σ) product law
    of January §7.8.6, localized. -/
theorem comb_weight_eq_iff (n : ℝ) (hn : 1 < n) (σ : ℝ) :
    n ^ (-σ) + n ^ (σ - 1) = 2 * n ^ (-(1 : ℝ) / 2) ↔ σ = 1 / 2 := by
  constructor
  · intro h
    have hn0 : 0 < n := lt_trans one_pos hn
    have hn0' : 0 ≤ n := hn0.le
    have hexp : -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -σ + (σ - 1) := by ring
    have ht : (n ^ (-(1 : ℝ) / 2)) ^ 2 = n ^ (-σ) * n ^ (σ - 1) := by
      rw [pow_two, ← Real.rpow_add hn0, ← Real.rpow_add hn0, hexp]
    have expand : (n ^ (-σ) - n ^ (σ - 1)) ^ 2
        = (n ^ (-σ) + n ^ (σ - 1)) ^ 2 - 4 * (n ^ (-σ) * n ^ (σ - 1)) := by ring
    have hz : (n ^ (-σ) - n ^ (σ - 1)) ^ 2 = 0 := by
      rw [expand, h, ← ht]; ring
    have hab : n ^ (-σ) = n ^ (σ - 1) := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    have hle1 : -σ ≤ σ - 1 := (Real.rpow_le_rpow_left_iff hn).mp hab.le
    have hle2 : σ - 1 ≤ -σ := (Real.rpow_le_rpow_left_iff hn).mp hab.ge
    linarith
  · intro h
    have e1 : -σ = -(1 : ℝ) / 2 := by rw [h]; ring
    have e2 : σ - 1 = -(1 : ℝ) / 2 := by rw [h]; ring
    rw [e1, e2]
    ring

end ClassicalRH.Confluence.BackwardChain

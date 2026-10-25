import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Ring.Unbundled.Basic

/-!
# The per-place knife edge — the comb weight is minimal exactly at σ = ½

The σ-twisted Weil form's prime weights are `Λ(n)·(n^(−σ) + n^(σ−1))`. This
module states the per-place law: **the weight dominates its critical-line
value at every place, with equality iff σ = ½** — AM–GM with
`(n^(−1/2))² = n^(−σ)·n^(σ−1)`. Since the comb SUBTRACTS, minimal weights at
½ mean the form is maximal there, place by place, before the archimedean
terms move: the critical line derived as the unique simultaneous equality
point of every prime's weight.

## Physical reading (the disguise map)

Zero margin at every place simultaneously — the `(1−2σ)` product law: the
lattice resolves the primes exactly and no finer, and ½ is where resolution
balances (the Resolution Principle). The second-derivative strengthening is
`SigmaCurvature.comb_weight_second_deriv` (the `(log n)²` law); the
mass-term mechanism whose gap closes at the same point is `MassTerm`
(½ = K₂/K₃). Three faces, one seam.

Provenance: `lean_rh_v428/ClassicalRH/Confluence/BackwardChain.lean`, ported
2026-07-03, statements byte-identical (namespace/module name only — the 428
codename dropped per the house terminology rule). Audit: pure Mathlib
(`Real.rpow`, `two_mul_le_add_of_sq_eq_mul`); no packing-corpus content for
the prime side exists (shown, Poisson deep-dive).
-/

namespace RiemannHypothesis.PerPlace

open Real

/-- **The per-place knife edge (comb side).** For n ≥ 1 the σ-twisted
    prime weight `n^(−σ) + n^(σ−1)` dominates its critical-line value
    `2·n^(−1/2)`: AM–GM with `(n^(−1/2))² = n^(−σ) · n^(σ−1)`. The
    subtracted comb is therefore minimal on the line — the form is maximal
    there, per place, before the archimedean terms move. -/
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

/-- **The knife edge is exactly the line.** For n > 1, equality in
    `comb_weight_ge` holds iff σ = 1/2: the two legs `n^(−σ)`, `n^(σ−1)`
    coincide only when −σ = σ − 1. Zero margin at every place
    simultaneously. -/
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

end RiemannHypothesis.PerPlace

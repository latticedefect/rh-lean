-- MOVED from intake/raw/plans_2026-11-21/fifths_circle/FifthsCircle.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov21.CrossThread.CrossThread

/-!
# FifthsCircle: the circle of fifths is the 2–3 thread, and the golden twist returns at the Fibonacci rungs

Tom, 2026-11-21: "so apply the phi twist to the whole world you live in phi twisted world but we grew up in it", "that's why we
like music we evolved in it", "the cricle of 5ths".

A fifth is the letter 3 against the octave, the letter 2: `k` fifths are `k log 3 / log 2` octaves (up to whole octaves). On
the circle of octaves this is the twist `θ = π · log 3 / log 2` (`RH.CrossThread`: a twist lines up when `sin(kθ) = 0`).

* `log_three_div_log_two_irrational`: `log 3 / log 2` is irrational (`RH.PrimeDimensions.log_primes_independent` at `{2, 3}`):
  the circle of fifths is the record's 2–3 thread that never closes (`line_never_closes`, `two_threads_iff`).
* `fifths_never_land`: no stack of `k ≥ 1` fifths is a whole number of octaves (`RH.CrossThread.never_aligned`).
* `fifths_return`: for every `n` some stack of `k ≤ n` fifths comes within `π/(n+1)` of the octaves
  (`RH.CrossThread.twist_returns`).
* `pythagorean_comma`: twelve fifths overshoot seven octaves, `2^19 < 3^12`, by less than `65/64`; in logarithms
  `0 < 12 log 3 − 19 log 2 < 1/64` (`comma_log_bounds`).
* `golden_returns`: the golden twist comes back at the Fibonacci rungs, `F_{n+1} − φ F_n = ψⁿ` (Mathlib), and `|ψ| = φ⁻¹`, so each return
  is closer by exactly a factor `φ` (`golden_return_gap`).
-/

namespace RH.FifthsCircle

open Real

/-- **The circle of fifths never closes**: `log 3 / log 2` is irrational. -/
theorem log_three_div_log_two_irrational : Irrational (Real.log 3 / Real.log 2) := by
  rintro ⟨q, hq⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have hrel : (q.num : ℝ) * Real.log 2 = q.den * Real.log 3 := by
    have h := hq
    rw [Rat.cast_def, div_eq_div_iff hden hl2.ne'] at h
    linarith
  set c : ℕ → ℤ := fun p => if p = 3 then (q.den : ℤ) else if p = 2 then -q.num else 0 with hc
  have hsum : ∑ p ∈ ({2, 3} : Finset ℕ), (c p : ℝ) * Real.log p = 0 := by
    rw [Finset.sum_pair (by norm_num)]
    simp only [hc]
    norm_num
    linarith
  have h3 := RH.PrimeDimensions.log_primes_independent {2, 3}
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num) c hsum 3 (by simp)
  simp only [hc, if_pos rfl] at h3
  exact q.den_nz (by exact_mod_cast h3)

/-- The fifths' twist on the circle of octaves. -/
noncomputable def fifthTwist : ℝ := π * (Real.log 3 / Real.log 2)

/-- **No stack of fifths lands on an octave.** -/
theorem fifths_never_land {k : ℕ} (hk : 1 ≤ k) : Real.sin (k * fifthTwist) ≠ 0 := by
  refine RH.CrossThread.never_aligned ?_ hk
  rw [fifthTwist, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  exact log_three_div_log_two_irrational

/-- **The fifths come back.** For every `n ≥ 1` some stack of `k ≤ n` fifths is within `π/(n+1)` of the octaves. -/
theorem fifths_return {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Real.sin (k * fifthTwist) ^ 2 ≤ (π / (n + 1)) ^ 2 :=
  RH.CrossThread.twist_returns fifthTwist hn

/-- **The Pythagorean comma.** Twelve fifths overshoot seven octaves: `2^19 < 3^12 < (65/64) 2^19`. -/
theorem pythagorean_comma : (2 : ℕ) ^ 19 < 3 ^ 12 ∧ 64 * 3 ^ 12 < 65 * (2 : ℕ) ^ 19 := by norm_num

/-- The comma in logarithms: `0 < 12 log 3 − 19 log 2 < 1/64`. -/
theorem comma_log_bounds : 0 < 12 * Real.log 3 - 19 * Real.log 2 ∧ 12 * Real.log 3 - 19 * Real.log 2 < 1 / 64 := by
  have e : 12 * Real.log 3 - 19 * Real.log 2 = Real.log ((3 : ℝ) ^ 12 / 2 ^ 19) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  rw [e]
  constructor
  · exact Real.log_pos (by norm_num)
  · calc Real.log ((3 : ℝ) ^ 12 / 2 ^ 19) < Real.log (65 / 64) :=
          Real.log_lt_log (by positivity) (by norm_num)
      _ ≤ 65 / 64 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = 1 / 64 := by norm_num

/-- **The golden twist returns at the Fibonacci rungs**: `F_{n+1} − φ F_n = ψⁿ` (Mathlib's
`fib_succ_sub_goldenRatio_mul_fib`). -/
theorem golden_returns (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) - goldenRatio * Nat.fib n = goldenConj ^ n :=
  fib_succ_sub_goldenRatio_mul_fib n

/-- **Each return is closer by a factor `φ`**: `|F_{n+1} − φ F_n| = φ^{−n}`. -/
theorem golden_return_gap (n : ℕ) :
    |(Nat.fib (n + 1) : ℝ) - goldenRatio * Nat.fib n| = goldenRatio⁻¹ ^ n := by
  rw [golden_returns, abs_pow, abs_of_neg goldenConj_neg, inv_goldenRatio]

end RH.FifthsCircle

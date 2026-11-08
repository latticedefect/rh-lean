import Mathlib

/-! The original Mangoldt inverse-three-halves majorant for the V175 arithmetic correction. -/

namespace DesertOctavian.V175

noncomputable section

/-- The real majorant retains every natural index and every prime power. -/
def mangoldtMajorant (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(3 : ℝ) / 2)

theorem mangoldtMajorant_nonneg (n : ℕ) : 0 ≤ mangoldtMajorant n := by
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Exact real norm bridge, including the zero index of the L-series. -/
theorem norm_vonMangoldt_term_eq_mangoldtMajorant (n : ℕ) :
    ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
      ((3 / 2 : ℝ) : ℂ) n‖ = mangoldtMajorant n := by
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp [mangoldtMajorant]
  · simp [hn, mangoldtMajorant, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

theorem summable_mangoldtMajorant : Summable mangoldtMajorant := by
  have h : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
      ((3 / 2 : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  exact h.norm.congr norm_vonMangoldt_term_eq_mangoldtMajorant

theorem sum_mangoldtMajorant_le (S : Finset ℕ) :
    ∑ n ∈ S, mangoldtMajorant n ≤ ∑' n, mangoldtMajorant n := by
  exact Summable.sum_le_tsum S (fun n _ => mangoldtMajorant_nonneg n)
    summable_mangoldtMajorant

end

end DesertOctavian.V175

import ClockAlgebra
import Mathlib.NumberTheory.Real.Irrational

namespace DesertOctavian.V149

/-- No rational square equals any of the three squarefree radicands. -/
theorem nonsquare_two : ¬ IsSquare (2 : ℚ) := by
  simpa only [Nat.cast_ofNat] using
    (not_congr (Rat.isSquare_natCast_iff (n := 2))).2 (by norm_num)

theorem nonsquare_three : ¬ IsSquare (3 : ℚ) := by
  simpa only [Nat.cast_ofNat] using
    (not_congr (Rat.isSquare_natCast_iff (n := 3))).2 (by norm_num)

theorem nonsquare_six : ¬ IsSquare (6 : ℚ) := by
  simpa only [Nat.cast_ofNat] using
    (not_congr (Rat.isSquare_natCast_iff (n := 6))).2 (by norm_num)

theorem rational_square_ratio_zero (n a b : ℚ) (hn : ¬ IsSquare n)
    (h : a ^ 2 = n * b ^ 2) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hne
    apply hn
    refine ⟨a / b, ?_⟩
    field_simp
    nlinarith
  subst b
  simpa using h

/-- A rational linear relation with one irrational coefficient is trivial. -/
theorem rational_irrational_relation (r : ℝ) (hr : Irrational r) (a b : ℚ)
    (h : (a : ℝ) + (b : ℝ) * r = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hne
    apply hr.ne_rat (-a / b)
    push_cast
    apply (eq_div_iff (by exact_mod_cast hne)).2
    linarith
  subst b
  norm_num at h ⊢
  exact_mod_cast h

/-- The four actual real-embedding radicals have no rational relation. -/
theorem radical_relation_zero (a b c d : ℚ)
    (h : (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3 +
      (d : ℝ) * (Real.sqrt 2 * Real.sqrt 3) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have heq : (a : ℝ) + (b : ℝ) * Real.sqrt 2 =
      -((c : ℝ) + (d : ℝ) * Real.sqrt 2) * Real.sqrt 3 := by
    linear_combination h
  have hs := congrArg (fun x : ℝ => x ^ 2) heq
  ring_nf at hs
  rw [h2, h3] at hs
  have hrel : ((a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2 - 6 * d ^ 2 : ℚ) : ℝ) +
      ((2 * a * b - 6 * c * d : ℚ) : ℝ) * Real.sqrt 2 = 0 := by
    push_cast
    nlinarith [hs]
  obtain ⟨hA, hB⟩ := rational_irrational_relation _ irrational_sqrt_two _ _ hrel
  have hprod : (a ^ 2 - 3 * c ^ 2) * (a ^ 2 - 6 * d ^ 2) = 0 := by
    linear_combination a ^ 2 * hA - (a * b + 3 * c * d) * hB
  rcases mul_eq_zero.mp hprod with hleft | hright
  · obtain ⟨ha, hc⟩ := rational_square_ratio_zero 3 a c nonsquare_three (by linarith)
    subst a
    subst c
    obtain ⟨hb, hd⟩ := rational_square_ratio_zero 3 b d nonsquare_three (by nlinarith [hA])
    exact ⟨rfl, hb, rfl, hd⟩
  · obtain ⟨ha, hd⟩ := rational_square_ratio_zero 6 a d nonsquare_six (by linarith)
    subst a
    subst d
    obtain ⟨hb, hc⟩ := rational_square_ratio_zero 6 (2 * b) c nonsquare_six (by nlinarith [hA])
    exact ⟨rfl, by linarith, hc, rfl⟩

end DesertOctavian.V149

import OriginalRootPower

open Complex Finset

namespace DesertRoot

theorem rootOf_pow_re (d j : ℕ) :
    (Generations.rootOf d ^ j).re =
      Real.cos (2 * (j : ℝ) * (Real.pi / (d : ℝ))) := by
  rw [Generations.rootOf, ← Complex.exp_nat_mul]
  have he : (j : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) =
      ((2 * (j : ℝ) * (Real.pi / (d : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_re]
  simp

theorem real_window_telescope (f : ℕ → ℝ) {L U : ℕ} (hLU : L ≤ U) :
    (∑ j ∈ Finset.Icc L U, (f (j + 1) - f j)) = f (U + 1) - f L := by
  have hset : Finset.Icc L U = Finset.Ico L (U + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hset, Finset.sum_Ico_eq_sub _ (by omega),
    Finset.sum_range_sub, Finset.sum_range_sub]
  ring

/-- The finite trigonometric telescoping identity at the literal integer
endpoints. It does not replace the window by a continuous approximation. -/
theorem cosine_window_identity (θ : ℝ) {L U : ℕ} (hLU : L ≤ U) :
    2 * Real.sin θ * (∑ j ∈ Finset.Icc L U, Real.cos (2 * (j : ℝ) * θ)) =
      Real.sin ((2 * (U : ℝ) + 1) * θ) -
        Real.sin ((2 * (L : ℝ) - 1) * θ) := by
  calc
    _ = ∑ j ∈ Finset.Icc L U, 2 * Real.sin θ * Real.cos (2 * (j : ℝ) * θ) := by
      rw [Finset.mul_sum]
    _ = ∑ j ∈ Finset.Icc L U,
        (Real.sin ((2 * ((j + 1 : ℕ) : ℝ) - 1) * θ) -
          Real.sin ((2 * (j : ℝ) - 1) * θ)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.two_mul_sin_mul_cos]
      have hminus : θ - 2 * (j : ℝ) * θ = -((2 * (j : ℝ) - 1) * θ) := by ring
      have hplus : θ + 2 * (j : ℝ) * θ =
          (2 * ((j + 1 : ℕ) : ℝ) - 1) * θ := by push_cast; ring
      rw [hminus, hplus, Real.sin_neg]
      ring
    _ = Real.sin ((2 * ((U + 1 : ℕ) : ℝ) - 1) * θ) -
        Real.sin ((2 * (L : ℝ) - 1) * θ) :=
      real_window_telescope (fun j => Real.sin ((2 * (j : ℝ) - 1) * θ)) hLU
    _ = _ := by push_cast; congr 2; ring

/-- A nonempty symmetric central window excluding the roots at exponents
zero and d has strictly negative real part, at every root degree d>1. -/
theorem central_root_window_re_neg {d L U : ℕ} (hd : 1 < d)
    (hL : 1 ≤ L) (hLU : L ≤ U) (_hUd : U < d) (hsum : L + U = d) :
    (∑ j ∈ Finset.Icc L U, Generations.rootOf d ^ j).re < 0 := by
  let θ : ℝ := Real.pi / (d : ℝ)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLUr : (L : ℝ) ≤ U := by exact_mod_cast hLU
  have hsumr : (L : ℝ) + U = d := by exact_mod_cast hsum
  have hθ : 0 < θ := div_pos Real.pi_pos hd0
  have hdθ : (d : ℝ) * θ = Real.pi := by
    dsimp [θ]
    field_simp
  have hθπ : θ < Real.pi := by nlinarith
  have ha0 : 0 < (2 * (L : ℝ) - 1) * θ := mul_pos (by linarith) hθ
  have haπ : (2 * (L : ℝ) - 1) * θ < Real.pi := by
    have h := mul_lt_mul_of_pos_right
      (show 2 * (L : ℝ) - 1 < (d : ℝ) by linarith) hθ
    simpa only [hdθ] using h
  have hsinθ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hsina := Real.sin_pos_of_pos_of_lt_pi ha0 haπ
  have hangle : (2 * (U : ℝ) + 1) * θ =
      2 * Real.pi - (2 * (L : ℝ) - 1) * θ := by
    have h := congrArg (fun x : ℝ => x * θ) hsumr
    nlinarith
  have ht := cosine_window_identity θ hLU
  rw [hangle, Real.sin_two_pi_sub] at ht
  rw [Complex.re_sum]
  simp only [rootOf_pow_re]
  change (∑ j ∈ Finset.Icc L U, Real.cos (2 * (j : ℝ) * θ)) < 0
  nlinarith

theorem root_window_empty {d L U : ℕ} (h : U < L) :
    (∑ j ∈ Finset.Icc L U, Generations.rootOf d ^ j) = 0 := by
  rw [Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]

/-- Empty and nonempty symmetric windows are both covered. -/
theorem central_root_window_re_nonpos {d L U : ℕ} (hd : 1 < d)
    (hL : 1 ≤ L) (hUd : U < d) (hsum : L + U = d) :
    (∑ j ∈ Finset.Icc L U, Generations.rootOf d ^ j).re ≤ 0 := by
  by_cases hLU : L ≤ U
  · exact (central_root_window_re_neg hd hL hLU hUd hsum).le
  · rw [root_window_empty (by omega), Complex.zero_re]

end DesertRoot

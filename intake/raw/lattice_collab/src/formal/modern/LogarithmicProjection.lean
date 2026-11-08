import DyadicProjection

open Finset ArithmeticFunction

namespace DesertRoot

@[simp] theorem logWeight_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    logWeight f n = f n * Real.log n := rfl

/-- Weighting coefficients by log n is an exact derivation for Dirichlet
convolution. This statement has no analytic differentiation premise. -/
theorem logWeight_mul (f g : ArithmeticFunction ℝ) :
    logWeight (f * g) = logWeight f * g + f * logWeight g := by
  ext n
  simp only [logWeight_apply, ArithmeticFunction.add_apply, ArithmeticFunction.mul_apply]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ab hab
  have h := Nat.mem_divisorsAntidiagonal.mp hab
  have hn : ab.1 * ab.2 ≠ 0 := by rw [h.1]; exact h.2
  have ha : (ab.1 : ℝ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hn
  have hb : (ab.2 : ℝ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hn
  rw [← h.1, Nat.cast_mul, Real.log_mul ha hb]
  ring

theorem logWeight_zeta :
    logWeight (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
  ext n
  by_cases hn : n = 0
  · subst n
    simp
  · simp [logWeight_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply_ne hn]

/-- The arithmetic coefficient function of the rectangular-cut mechanism.
The factorization is exact Dirichlet convolution. -/
noncomputable def dyadicCoefficientAF (c : ℝ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * dyadicFactor c

/-- The proposed Mangoldt-plus-dyadic projection solves the exact
logarithmic convolution equation of the actual coefficient function. -/
theorem dyadicCoefficientAF_logarithmic_equation (c : ℝ) :
    dyadicCoefficientAF c * (ArithmeticFunction.vonMangoldt + dyadicErrorAF c) =
      logWeight (dyadicCoefficientAF c) := by
  unfold dyadicCoefficientAF
  rw [logWeight_mul, logWeight_zeta]
  calc
    _ = ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * ArithmeticFunction.vonMangoldt) *
          dyadicFactor c +
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          (dyadicFactor c * dyadicErrorAF c) := by ring
    _ = _ := by rw [ArithmeticFunction.zeta_mul_vonMangoldt, dyadicFactor_mul_error]

theorem real_zeta_apply {n : ℕ} (hn : n ≠ 0) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n = 1 := by
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hn]

/-- Literal values of the coefficient function, including every composite.
The restriction excludes zero, where all arithmetic functions vanish. -/
theorem dyadicCoefficientAF_apply (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    dyadicCoefficientAF c n = 1 + if 2 ∣ n then c else 0 := by
  have he : dyadicCoefficientAF c n =
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n +
        c * (twoPulse * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
    unfold dyadicCoefficientAF dyadicFactor
    rw [mul_add, mul_one,
      mul_comm (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (scaleAF c twoPulse),
      scaleAF_mul]
    rfl
  rw [he, twoPulse_mul_apply, real_zeta_apply hn]
  by_cases hdiv : 2 ∣ n
  · have hn2 : n / 2 ≠ 0 := Nat.ne_of_gt
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv) (by norm_num))
    rw [if_pos hdiv, if_pos hdiv, real_zeta_apply hn2, mul_one]
  · rw [if_neg hdiv, if_neg hdiv, mul_zero]

theorem dyadicCoefficientAF_one (c : ℝ) : dyadicCoefficientAF c 1 = 1 := by
  rw [dyadicCoefficientAF_apply c (by decide)]
  norm_num

end DesertRoot

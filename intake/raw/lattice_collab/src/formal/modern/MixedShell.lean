import Correlation
import SignedCoefficient

/-! The complete signed mixed shell and its independent off-profile transform.
The source retains every JointHistory and every ordered return pair. -/
noncomputable section
namespace DesertOctavian.V176
open scoped BigOperators
open Classical

/-- Original source averages and exactly one return-shell cardinality. -/
def normalization (n : ℕ) : ℝ :=
  V158.shellCard 2 * V158.shellCard 3 * V158.shellCard n * collisionNormalization n

/-- The original shell-frequency phase at the same real height as the correlation. -/
def carrier (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((-t * Real.log n : ℝ) : ℂ))

/-- Full signed source, including all ordered pairs and all off-profile terms. -/
def mixedShell (n : ℕ) (hn : 1 ≤ n) (t : ℝ) : ℂ :=
  carrier n t * ((normalization n : ℂ)⁻¹ *
    ∑ h : V158.JointHistory, ∑ i : ShellIndex n, ∑ j : ShellIndex n,
      (V158.historySign h : ℂ) * correlation n hn h i j t)

/-- Independently complementary source: retain precisely the histories and
ordered return pairs that fail the all-sphere profile equality. -/
def offProfile (n : ℕ) (hn : 1 ≤ n) (t : ℝ) : ℂ :=
  (normalization n : ℂ)⁻¹ *
    ∑ h : V158.JointHistory, ∑ i : ShellIndex n, ∑ j : ShellIndex n,
      if V158.fullProfileMatch n hn h i j then 0
      else (V158.historySign h : ℂ) * correlation n hn h i j t

/-- The existing complete signed coefficient, in the complex coefficient field.
This uses its full-history source formula, not reduced outer counts. -/
theorem signedHistoryCoefficient_complex_source (n : ℕ) (hn : 1 ≤ n) :
    (V158.signedHistoryCoefficient n hn : ℂ) =
      (normalization n : ℂ)⁻¹ *
        ∑ h : V158.JointHistory, ∑ i : ShellIndex n, ∑ j : ShellIndex n,
          (V158.historySign h : ℂ) *
            (if V158.fullProfileMatch n hn h i j then (1 : ℂ) else 0) := by
  rw [V158.signedHistoryCoefficient_source]
  simp only [normalization, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_sum, apply_ite, Complex.ofReal_one, Complex.ofReal_zero]

/-- Exact mixed-reader decomposition at every real height on every positive
return shell. No size or decay assertion is made for the independent complement. -/
theorem mixedShell_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    mixedShell n hn t = carrier n t *
      ((V158.signedHistoryCoefficient n hn : ℂ) + offProfile n hn t) := by
  unfold mixedShell offProfile
  rw [signedHistoryCoefficient_complex_source, ← mul_add]
  apply congrArg (fun z : ℂ => carrier n t * z)
  apply congrArg (fun z : ℂ => (normalization n : ℂ)⁻¹ * z)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hm : V158.fullProfileMatch n hn h i j
  · simp only [hm, if_true, correlation_eq_one n hn h i j t hm, mul_one, add_zero]
  · simp only [hm, if_false, mul_zero, zero_add]

end DesertOctavian.V176

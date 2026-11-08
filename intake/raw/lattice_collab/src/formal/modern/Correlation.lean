import HistoryMaps

/-! Direct phase correlations for complete signed histories and ordered returns.
The total sphere clock is used at every input, including zero field norm. -/
noncomputable section
namespace DesertOctavian.V176
open MeasureTheory

/-- The literal original/inserted-return phase product. -/
def correlationIntegrand (n : ℕ) (hn : 1 ≤ n) (h : V158.JointHistory)
    (i j : ShellIndex n) (t : ℝ) (y : ClockSphere) : ℂ :=
  (starRingEnd ℂ) (sphereClock t (V158.originalMap h y)) *
    sphereClock t (V158.returnMap n hn i j (V158.insertedMap h y))

theorem correlationIntegrand_measurable (n : ℕ) (hn : 1 ≤ n)
    (h : V158.JointHistory) (i j : ShellIndex n) (t : ℝ) :
    Measurable (correlationIntegrand n hn h i j t) := by
  exact (Complex.continuous_conj.measurable.comp
    ((sphereClock_measurable t).comp (V158.originalMap h).measurable)).mul
    ((sphereClock_measurable t).comp
      ((V158.returnMap n hn i j).measurable.comp (V158.insertedMap h).measurable))

@[simp] theorem correlationIntegrand_norm (n : ℕ) (hn : 1 ≤ n)
    (h : V158.JointHistory) (i j : ShellIndex n) (t : ℝ) (y : ClockSphere) :
    ‖correlationIntegrand n hn h i j t y‖ = 1 := by
  simp [correlationIntegrand]

theorem correlationIntegrand_integrable (n : ℕ) (hn : 1 ≤ n)
    (h : V158.JointHistory) (i j : ShellIndex n) (t : ℝ) :
    Integrable (correlationIntegrand n hn h i j t) sphereMeasure := by
  exact integrable_of_norm_le_one (correlationIntegrand_measurable n hn h i j t)
    (fun y => by rw [correlationIntegrand_norm])

/-- The direct correlation over the actual probability sphere measure. -/
def correlation (n : ℕ) (hn : 1 ≤ n) (h : V158.JointHistory)
    (i j : ShellIndex n) (t : ℝ) : ℂ :=
  ∫ y, (starRingEnd ℂ) (sphereClock t (V158.originalMap h y)) *
    sphereClock t (V158.returnMap n hn i j (V158.insertedMap h y)) ∂sphereMeasure

/-- Whole-profile equality makes the literal phase product one pointwise. -/
theorem correlationIntegrand_eq_one (n : ℕ) (hn : 1 ≤ n)
    (h : V158.JointHistory) (i j : ShellIndex n) (t : ℝ)
    (hm : V158.fullProfileMatch n hn h i j) (y : ClockSphere) :
    correlationIntegrand n hn h i j t y = 1 := by
  have hc : sphereClock t (V158.returnMap n hn i j (V158.insertedMap h y)) =
      sphereClock t (V158.originalMap h y) := by
    simp only [sphereClock, phaseClock, hm y]
  unfold correlationIntegrand
  rw [hc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    sphereClock_norm]
  norm_num

theorem correlation_eq_one (n : ℕ) (hn : 1 ≤ n) (h : V158.JointHistory)
    (i j : ShellIndex n) (t : ℝ) (hm : V158.fullProfileMatch n hn h i j) :
    correlation n hn h i j t = 1 := by
  change (∫ y, correlationIntegrand n hn h i j t y ∂sphereMeasure) = 1
  simp_rw [correlationIntegrand_eq_one n hn h i j t hm]
  simp

end DesertOctavian.V176

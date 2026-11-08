import Correlation

/-! Actual outer reduction of V176's direct phase correlation.
The original sphere measure, ordered return and total sphere clock are retained. -/
noncomputable section
namespace DesertOctavian.V177
open MeasureTheory

theorem shellMap_measurePreserving (n : ℕ) (hn : 1 ≤ n) (i : ShellIndex n) :
    MeasurePreserving (V158.shellMap n hn i) sphereMeasure sphereMeasure :=
  sphereRotation_measurePreserving (shellRotation n hn i)

theorem originalMap_measurePreserving (h : V158.JointHistory) :
    MeasurePreserving (V158.originalMap h) sphereMeasure sphereMeasure := by
  rcases h with ⟨s, x, z⟩
  cases s
  · exact (shellMap_measurePreserving 2 (by omega) x).comp
      (shellMap_measurePreserving 3 (by omega) z)
  · exact (shellMap_measurePreserving 3 (by omega) z).comp
      (shellMap_measurePreserving 2 (by omega) x)

/-- Literal outer phase product, with A_b applied before the ordered return. -/
def outerIntegrand (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n) (t : ℝ) (y : ClockSphere) : ℂ :=
  (starRingEnd ℂ) (sphereClock t y) *
    sphereClock t (V158.returnMap n hn i j (V158.outerMap m hm b y))

theorem outerIntegrand_measurable (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n) (t : ℝ) :
    Measurable (outerIntegrand n hn m hm b i j t) := by
  exact (Complex.continuous_conj.measurable.comp (sphereClock_measurable t)).mul
    ((sphereClock_measurable t).comp
      ((V158.returnMap n hn i j).measurable.comp (V158.outerMap m hm b).measurable))

@[simp] theorem outerIntegrand_norm (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n) (t : ℝ) (y : ClockSphere) :
    ‖outerIntegrand n hn m hm b i j t y‖ = 1 := by
  simp [outerIntegrand]

theorem outerIntegrand_integrable (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n) (t : ℝ) :
    Integrable (outerIntegrand n hn m hm b i j t) sphereMeasure := by
  exact integrable_of_norm_le_one (outerIntegrand_measurable n hn m hm b i j t)
    (fun y => by rw [outerIntegrand_norm])

/-- An independent actual-sphere integral, not a definition by reduction. -/
def outerCorrelation (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n) (t : ℝ) : ℂ :=
  ∫ y, (starRingEnd ℂ) (sphereClock t y) *
    sphereClock t (V158.returnMap n hn i j (V158.outerMap m hm b y)) ∂sphereMeasure

theorem correlation_pos (n : ℕ) (hn : 1 ≤ n)
    (x : ShellIndex 2) (z : ShellIndex 3) (i j : ShellIndex n) (t : ℝ) :
    V176.correlation n hn (true, x, z) i j t =
      outerCorrelation n hn 3 (by omega) z i j t := by
  have h := (originalMap_measurePreserving (true, x, z)).integral_comp
    (V158.originalMap (true, x, z)).measurableEmbedding
    (outerIntegrand n hn 3 (by omega) z i j t)
  simpa only [V176.correlation, outerCorrelation, outerIntegrand,
    V158.insertedMap_pos_factor] using h

theorem correlation_neg (n : ℕ) (hn : 1 ≤ n)
    (x : ShellIndex 2) (z : ShellIndex 3) (i j : ShellIndex n) (t : ℝ) :
    V176.correlation n hn (false, x, z) i j t =
      outerCorrelation n hn 2 (by omega) x i j t := by
  have h := (originalMap_measurePreserving (false, x, z)).integral_comp
    (V158.originalMap (false, x, z)).measurableEmbedding
    (outerIntegrand n hn 2 (by omega) x i j t)
  simpa only [V176.correlation, outerCorrelation, outerIntegrand,
    V158.insertedMap_neg_factor] using h

end DesertOctavian.V177

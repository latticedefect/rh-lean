import OuterCorrelation
import ShellProfile

/-! The actual return-after-outer phase, with the sign supplied by the
conjugated input clock. All logarithms are total Real.log, including at zero.
The physical restriction uses k/12 and the literal R_j ∘ R_i ∘ A_b order. -/
noncomputable section
namespace DesertOctavian.V179
open MeasureTheory

/-- The actual composite phase, defined directly from the two sphere profiles. -/
def compositePhase (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n) (y : ClockSphere) : ℝ :=
  (Real.log (sphereFieldNorm y) - Real.log
    (sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)))) / 8

/-- The physical profile before restriction to the sphere, in literal factor order. -/
def physicalCompositeProfile (b i j v : VecR) : ℝ :=
  fieldNormPoly (V151.collisionLinear b i j v)

/-- The physical total-log phase on all PB vectors; no ratio is taken. -/
def physicalCompositePhase (b i j v : VecR) : ℝ :=
  (Real.log (fieldNormPoly v) - Real.log (physicalCompositeProfile b i j v)) / 8

/-- The actual endpoint has exactly the independently defined physical profile. -/
theorem compositeProfile_eq_physical (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (y : ClockSphere) :
    sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) =
      physicalCompositeProfile (physicalVec b.1) (physicalVec i.1)
        (physicalVec j.1) (unweigh y) := by
  unfold sphereFieldNorm physicalCompositeProfile
  rw [V162.collisionMap_physical]

/-- Exact restriction of the physical phase, retaining the zero strata. -/
theorem compositePhase_eq_physical (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (y : ClockSphere) :
    compositePhase n hn m hm b i j y =
      physicalCompositePhase (physicalVec b.1) (physicalVec i.1)
        (physicalVec j.1) (unweigh y) := by
  rw [compositePhase, compositeProfile_eq_physical]
  rfl

theorem compositePhase_measurable (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) :
    Measurable (compositePhase n hn m hm b i j) := by
  exact ((Real.measurable_log.comp sphereFieldNorm_continuous.measurable).sub
    (Real.measurable_log.comp (sphereFieldNorm_continuous.measurable.comp
      ((V158.returnMap n hn i j).measurable.comp
        (V158.outerMap m hm b).measurable)))).div_const 8

/-- Universal identity for the actual endpoints, without a nonvanishing premise. -/
theorem outerIntegrand_eq_phase (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (t : ℝ) (y : ClockSphere) :
    V177.outerIntegrand n hn m hm b i j t y =
      Complex.exp (Complex.I * ((t * compositePhase n hn m hm b i j y : ℝ) : ℂ)) := by
  unfold V177.outerIntegrand sphereClock phaseClock
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, compositePhase,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
  push_cast
  ring

theorem phaseExp_integrable (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) (t : ℝ) :
    Integrable (fun y : ClockSphere =>
      Complex.exp (Complex.I * ((t * compositePhase n hn m hm b i j y : ℝ) : ℂ)))
      sphereMeasure := by
  exact (V177.outerIntegrand_integrable n hn m hm b i j t).congr
    (Filter.Eventually.of_forall (outerIntegrand_eq_phase n hn m hm b i j t))

/-- The independently defined outer correlation is the exact composite-phase integral. -/
theorem outerCorrelation_eq_phase_integral (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) (t : ℝ) :
    V177.outerCorrelation n hn m hm b i j t =
      ∫ y : ClockSphere, Complex.exp
        (Complex.I * ((t * compositePhase n hn m hm b i j y : ℝ) : ℂ)) ∂sphereMeasure := by
  change (∫ y : ClockSphere, V177.outerIntegrand n hn m hm b i j t y ∂sphereMeasure) = _
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (outerIntegrand_eq_phase n hn m hm b i j t)

end DesertOctavian.V179

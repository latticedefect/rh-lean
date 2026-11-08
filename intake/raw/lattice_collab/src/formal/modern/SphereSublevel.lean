import ChartSublevel
import SphereChartMeasure
import Mathlib.Topology.Algebra.MvPolynomial

/-! The uniform small-cross-gradient estimate on the actual probability sphere. -/
noncomputable section
open scoped BigOperators ENNReal NNReal
open MeasureTheory Set MvPolynomial
namespace DesertOctavian

def sphereGradientSublevel (n : ℕ) (k l : VecZ) (ε : ℝ) : Set ClockSphere :=
  {y | ‖orthonormalClockCrossGradientVector n k l y.val‖ ≤ ε}

theorem continuous_orthonormalClockCrossGradientVector (n : ℕ) (k l : VecZ) :
    Continuous (orthonormalClockCrossGradientVector n k l) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 8 => ℝ)).comp
  apply continuous_pi
  intro i
  exact (MvPolynomial.continuous_eval (orthonormalClockCrossGradient n k l i)).comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin 8 => ℝ))

theorem measurableSet_sphereGradientSublevel (n : ℕ) (k l : VecZ) (ε : ℝ) :
    MeasurableSet (sphereGradientSublevel n k l ε) :=
  measurableSet_le (((continuous_orthonormalClockCrossGradientVector n k l).comp
    continuous_subtype_val).norm.measurable) measurable_const

theorem chartSpherePreimage_gradientSublevel (n : ℕ) (k l : VecZ)
    (s : ℝ) (hs : s^2 = 1) (ε : ℝ) :
    chartSpherePreimage s hs (sphereGradientSublevel n k l ε) =
      chartGradientSublevel n k l s ε := by
  ext w
  simp only [chartSpherePreimage, chartCoordinateBox, chartGradientSublevel,
    sphereGradientSublevel, mem_inter_iff, mem_preimage, mem_setOf_eq, mem_Icc,
    Pi.le_def, stereoSpherePoint]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hnorm⟩
    exact ⟨fun i => ⟨hlo i, hhi i⟩, hnorm⟩
  · rintro ⟨hw, hnorm⟩
    exact ⟨⟨fun i => (hw i).1, fun i => (hw i).2⟩, hnorm⟩

theorem chartGradientSublevel_measure_ne_top (n : ℕ) (k l : VecZ) (s ε : ℝ) :
    volume (chartGradientSublevel n k l s ε) ≠ ⊤ := by
  apply ne_of_lt
  apply (measure_mono (show chartGradientSublevel n k l s ε ⊆
      Icc (fun _ : Fin 7 => (-1:ℝ)) (fun _ => 1) from ?_)).trans_lt
    isCompact_Icc.measure_lt_top
  intro w hw
  exact ⟨fun i => (hw.1 i).1, fun i => (hw.1 i).2⟩

/-- An absolute every-shell estimate on the existing normalized sphere measure.
It is a polynomial small-gradient estimate; no oscillatory decay is claimed. -/
theorem actual_sphere_small_gradient :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ k l : VecZ,
      k ∈ shell n → l ∈ shell n → ¬ clockCollision k l →
      ∀ ε : ℝ, 0 < ε →
        sphereMeasure.real (sphereGradientSublevel n k l ε) ≤
          C * ((n:ℝ)^8 * ε) ^ (1 / 3840 : ℝ) := by
  obtain ⟨M, hM⟩ := sphereMeasure_chart_comparison
  refine ⟨2 * ((M:ℝ) + 1) * chartSublevelConstant, ?_, ?_⟩
  · have := chartSublevelConstant_pos
    positivity
  · intro n hn k l hk hl hkl ε hε
    have hcomp := hM (sphereGradientSublevel n k l ε)
      (measurableSet_sphereGradientSublevel n k l ε)
    rw [chartSpherePreimage_gradientSublevel, chartSpherePreimage_gradientSublevel] at hcomp
    have hpfinite := chartGradientSublevel_measure_ne_top n k l 1 ε
    have hmfinite := chartGradientSublevel_measure_ne_top n k l (-1) ε
    have hfinite : (M : ℝ≥0∞) * (volume (chartGradientSublevel n k l 1 ε) +
        volume (chartGradientSublevel n k l (-1) ε)) ≠ ⊤ := by
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨hpfinite, hmfinite⟩)
    have hr := ENNReal.toReal_mono hfinite hcomp
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_add hpfinite hmfinite] at hr
    have hp := actual_chart_sublevel hn hk hl hkl 1 (by norm_num) ε hε
    have hm := actual_chart_sublevel hn hk hl hkl (-1) (by norm_num) ε hε
    have hnonneg : 0 ≤ ((n:ℝ)^8 * ε)^(1/3840:ℝ) := Real.rpow_nonneg (by positivity) _
    change sphereMeasure.real (sphereGradientSublevel n k l ε) ≤
      (M:ℝ) * (volume.real (chartGradientSublevel n k l 1 ε) +
        volume.real (chartGradientSublevel n k l (-1) ε)) at hr
    calc
      sphereMeasure.real (sphereGradientSublevel n k l ε) ≤
          (M:ℝ) * (volume.real (chartGradientSublevel n k l 1 ε) +
            volume.real (chartGradientSublevel n k l (-1) ε)) := hr
      _ ≤ (M:ℝ) * (chartSublevelConstant * ((n:ℝ)^8*ε)^(1/3840:ℝ) +
          chartSublevelConstant * ((n:ℝ)^8*ε)^(1/3840:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hp hm) M.coe_nonneg
      _ ≤ 2 * ((M:ℝ)+1) * chartSublevelConstant * ((n:ℝ)^8*ε)^(1/3840:ℝ) := by
        have hK := chartSublevelConstant_pos
        nlinarith

end DesertOctavian

#print axioms DesertOctavian.continuous_orthonormalClockCrossGradientVector
#print axioms DesertOctavian.measurableSet_sphereGradientSublevel
#print axioms DesertOctavian.chartSpherePreimage_gradientSublevel
#print axioms DesertOctavian.actual_sphere_small_gradient

import CompositeChart
import ChartSublevel
import SphereChartMeasure
import Mathlib.Topology.Algebra.MvPolynomial

/-! The actual V181 composite polynomial cross-gradient has a uniform sublevel
law on the original probability sphere. The chart sets below use that unchanged
vector directly. No tangent interpretation or evaluated nonzero premise occurs. -/
noncomputable section
open scoped BigOperators ENNReal NNReal
open MeasureTheory Set MvPolynomial
namespace DesertOctavian.V184

def compositeChartGradientSublevel (b i j : VecR) (s ε : ℝ) : Set (Fin 7 → ℝ) :=
  {w | (∀ r, w r ∈ Icc (-1) 1) ∧
    ‖V181.compositeCrossGradientVector b i j (stereoPoint s w)‖ ≤ ε}

theorem compositeCrossGradientStereoNumerator_abs_le (b i j : VecR)
    (r : Fin 8) (s ε : ℝ) (w : Fin 7 → ℝ)
    (hw : ∀ t, w t ∈ Icc (-1) 1)
    (hε : ‖V181.compositeCrossGradientVector b i j (stereoPoint s w)‖ ≤ ε) :
    |eval w (compositeCrossGradientStereoNumerator b i j r s)| ≤ 8^15 * ε := by
  have hcomp := PiLp.norm_apply_le
    (V181.compositeCrossGradientVector b i j (stereoPoint s w)) r
  rw [Real.norm_eq_abs] at hcomp
  rw [compositeCrossGradientStereoNumerator_eval, abs_mul,
    abs_of_nonneg (pow_nonneg (stereoDenominator_pos w).le _)]
  exact mul_le_mul (pow_le_pow_left₀ (stereoDenominator_pos w).le
    (stereoDenominator_le_eight w hw) 15) (hcomp.trans hε)
    (abs_nonneg _) (by positivity)

def compositeChartSublevelConstant : ℝ :=
  DesertPolynomialSublevel.dimensionConstant 30 7 *
    ((8^15:ℝ) / compositeChartCoefficientConstant) ^ (1 / 3840 : ℝ)

theorem compositeChartSublevelConstant_pos : 0 < compositeChartSublevelConstant := by
  apply mul_pos (DesertPolynomialSublevel.dimensionConstant_pos 30 7)
  apply Real.rpow_pos_of_pos
  exact div_pos (by positivity) compositeChartCoefficientConstant_pos

/-- Ordinary chart-box volume for every actual positive-shell ordered triple
off the independent whole-sphere relation, simultaneously for both signs. -/
theorem actual_composite_chart_sublevel
    (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n)
    (h : ¬ V158.outerProfileMatch n hn m hm b i j)
    (s : ℝ) (hs : s^2 = 1) (ε : ℝ) (hε : 0 < ε) :
    volume.real (compositeChartGradientSublevel
      (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) s ε) ≤
      compositeChartSublevelConstant *
        ((m:ℝ)^8 * (n:ℝ)^8 * ε) ^ (1 / 3840 : ℝ) := by
  obtain ⟨r, e, he⟩ := actual_composite_chart_coefficient_separation n hn m hm b i j h
  have hmpos : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hδ : 0 < compositeChartCoefficientConstant * (m:ℝ)⁻¹ ^ 8 * (n:ℝ)⁻¹ ^ 8 := by
    exact mul_pos (mul_pos compositeChartCoefficientConstant_pos
      (pow_pos (inv_pos.mpr hmpos) _)) (pow_pos (inv_pos.mpr hnpos) _)
  have hbound := DesertPolynomialSublevel.seven_variable_degree_thirty_sublevel
    (compositeCrossGradientStereoNumerator
      (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) r s)
    (compositeCrossGradientStereoNumerator_totalDegree _ _ _ r s)
    (8^15*ε) (compositeChartCoefficientConstant * (m:ℝ)⁻¹ ^ 8 * (n:ℝ)⁻¹ ^ 8)
    (by positivity) hδ ⟨e, he s hs⟩
  let S := {w : Fin 7 → ℝ | (∀ t, w t ∈ Icc (-1) 1) ∧
    |eval w (compositeCrossGradientStereoNumerator
      (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) r s)| ≤ 8^15*ε}
  have hsub : compositeChartGradientSublevel
      (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) s ε ⊆ S := by
    intro w hw
    exact ⟨hw.1, compositeCrossGradientStereoNumerator_abs_le _ _ _ r s ε w hw.1 hw.2⟩
  have hfinite : volume S ≠ ⊤ := by
    apply ne_of_lt
    apply (measure_mono (show S ⊆ Icc (fun _ : Fin 7 => (-1:ℝ)) (fun _ => 1) from ?_)).trans_lt
      isCompact_Icc.measure_lt_top
    intro w hw
    exact ⟨fun t => (hw.1 t).1, fun t => (hw.1 t).2⟩
  have heq : (8^15*ε) /
      (compositeChartCoefficientConstant * (m:ℝ)⁻¹ ^ 8 * (n:ℝ)⁻¹ ^ 8) =
      ((8^15:ℝ) / compositeChartCoefficientConstant) * ((m:ℝ)^8 * (n:ℝ)^8 * ε) := by
    field_simp [ne_of_gt compositeChartCoefficientConstant_pos,
      ne_of_gt hmpos, ne_of_gt hnpos]
  have hrewrite : DesertPolynomialSublevel.dimensionConstant 30 7 *
      ((8^15*ε) /
        (compositeChartCoefficientConstant * (m:ℝ)⁻¹ ^ 8 * (n:ℝ)⁻¹ ^ 8))^(1/3840:ℝ) =
      compositeChartSublevelConstant * ((m:ℝ)^8*(n:ℝ)^8*ε)^(1/3840:ℝ) := by
    rw [heq, Real.mul_rpow
      (le_of_lt (div_pos (by positivity) compositeChartCoefficientConstant_pos))
      (by positivity)]
    unfold compositeChartSublevelConstant
    ring
  exact (measureReal_mono hsub hfinite).trans (hbound.trans_eq hrewrite)

def compositeSphereGradientSublevel (b i j : VecR) (ε : ℝ) : Set ClockSphere :=
  {y | ‖V181.compositeCrossGradientVector b i j y.val‖ ≤ ε}

theorem continuous_compositeCrossGradientVector (b i j : VecR) :
    Continuous (V181.compositeCrossGradientVector b i j) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 8 => ℝ)).comp
  apply continuous_pi
  intro r
  exact (MvPolynomial.continuous_eval (V181.compositeCrossGradient b i j r)).comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin 8 => ℝ))

theorem measurableSet_compositeSphereGradientSublevel (b i j : VecR) (ε : ℝ) :
    MeasurableSet (compositeSphereGradientSublevel b i j ε) :=
  measurableSet_le (((continuous_compositeCrossGradientVector b i j).comp
    continuous_subtype_val).norm.measurable) measurable_const

theorem chartSpherePreimage_compositeGradientSublevel (b i j : VecR)
    (s : ℝ) (hs : s^2 = 1) (ε : ℝ) :
    chartSpherePreimage s hs (compositeSphereGradientSublevel b i j ε) =
      compositeChartGradientSublevel b i j s ε := by
  ext w
  simp only [chartSpherePreimage, chartCoordinateBox, compositeChartGradientSublevel,
    compositeSphereGradientSublevel, mem_inter_iff, mem_preimage, mem_setOf_eq, mem_Icc,
    Pi.le_def, stereoSpherePoint]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hnorm⟩
    exact ⟨fun r => ⟨hlo r, hhi r⟩, hnorm⟩
  · rintro ⟨hw, hnorm⟩
    exact ⟨⟨fun r => (hw r).1, fun r => (hw r).2⟩, hnorm⟩

theorem measurableSet_compositeChartGradientSublevel (b i j : VecR)
    (s : ℝ) (hs : s^2 = 1) (ε : ℝ) :
    MeasurableSet (compositeChartGradientSublevel b i j s ε) := by
  rw [← chartSpherePreimage_compositeGradientSublevel b i j s hs ε]
  exact measurableSet_chartSpherePreimage s hs
    (measurableSet_compositeSphereGradientSublevel b i j ε)

theorem compositeChartGradientSublevel_measure_ne_top (b i j : VecR) (s ε : ℝ) :
    volume (compositeChartGradientSublevel b i j s ε) ≠ ⊤ := by
  apply ne_of_lt
  apply (measure_mono (show compositeChartGradientSublevel b i j s ε ⊆
      Icc (fun _ : Fin 7 => (-1:ℝ)) (fun _ => 1) from ?_)).trans_lt
    isCompact_Icc.measure_lt_top
  intro w hw
  exact ⟨fun r => (hw.1 r).1, fun r => (hw.1 r).2⟩

/-- One absolute constant controls the unchanged actual composite polynomial
cross-gradient on the original sphere probability measure for all positive
shells and ordered nonmatching triples. No nonzero evaluation is assumed. -/
theorem actual_composite_sphere_small_gradient :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m),
      ∀ (b : ShellIndex m) (i j : ShellIndex n),
      ¬ V158.outerProfileMatch n hn m hm b i j →
      ∀ ε : ℝ, 0 < ε →
        sphereMeasure.real {y : ClockSphere |
          ‖V181.compositeCrossGradientVector
            (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y.val‖ ≤ ε} ≤
          K * ((m:ℝ)^8 * (n:ℝ)^8 * ε) ^ (1 / 3840 : ℝ) := by
  obtain ⟨M, hM⟩ := sphereMeasure_chart_comparison
  refine ⟨2 * ((M:ℝ) + 1) * compositeChartSublevelConstant, ?_, ?_⟩
  · have := compositeChartSublevelConstant_pos
    positivity
  · intro n hn m hm b i j h ε hε
    let bR := physicalVec b.1
    let iR := physicalVec i.1
    let jR := physicalVec j.1
    have hcomp := hM (compositeSphereGradientSublevel bR iR jR ε)
      (measurableSet_compositeSphereGradientSublevel bR iR jR ε)
    rw [chartSpherePreimage_compositeGradientSublevel,
      chartSpherePreimage_compositeGradientSublevel] at hcomp
    have hpfinite := compositeChartGradientSublevel_measure_ne_top bR iR jR 1 ε
    have hmfinite := compositeChartGradientSublevel_measure_ne_top bR iR jR (-1) ε
    have hfinite : (M : ℝ≥0∞) * (volume (compositeChartGradientSublevel bR iR jR 1 ε) +
        volume (compositeChartGradientSublevel bR iR jR (-1) ε)) ≠ ⊤ := by
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨hpfinite, hmfinite⟩)
    have hr := ENNReal.toReal_mono hfinite hcomp
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_add hpfinite hmfinite] at hr
    have hp := actual_composite_chart_sublevel n hn m hm b i j h 1 (by norm_num) ε hε
    have hm' := actual_composite_chart_sublevel n hn m hm b i j h (-1) (by norm_num) ε hε
    have hnonneg : 0 ≤ ((m:ℝ)^8 * (n:ℝ)^8 * ε)^(1/3840:ℝ) :=
      Real.rpow_nonneg (by positivity) _
    change sphereMeasure.real (compositeSphereGradientSublevel bR iR jR ε) ≤
      (M:ℝ) * (volume.real (compositeChartGradientSublevel bR iR jR 1 ε) +
        volume.real (compositeChartGradientSublevel bR iR jR (-1) ε)) at hr
    calc
      sphereMeasure.real (compositeSphereGradientSublevel bR iR jR ε) ≤
          (M:ℝ) * (volume.real (compositeChartGradientSublevel bR iR jR 1 ε) +
            volume.real (compositeChartGradientSublevel bR iR jR (-1) ε)) := hr
      _ ≤ (M:ℝ) * (compositeChartSublevelConstant * ((m:ℝ)^8*(n:ℝ)^8*ε)^(1/3840:ℝ) +
          compositeChartSublevelConstant * ((m:ℝ)^8*(n:ℝ)^8*ε)^(1/3840:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hp hm') M.coe_nonneg
      _ ≤ 2 * ((M:ℝ)+1) * compositeChartSublevelConstant *
          ((m:ℝ)^8*(n:ℝ)^8*ε)^(1/3840:ℝ) := by
        have hK := compositeChartSublevelConstant_pos
        nlinarith

end DesertOctavian.V184

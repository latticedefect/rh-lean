import ChartCoefficientControl
import PolynomialSublevelInduction

/-! Actual chart-box sublevel bounds, before comparison with sphere measure. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Set MvPolynomial
namespace DesertOctavian

def chartGradientSublevel (n : ℕ) (k l : VecZ) (s ε : ℝ) : Set (Fin 7 → ℝ) :=
  {w | (∀ i, w i ∈ Icc (-1) 1) ∧
    ‖orthonormalClockCrossGradientVector n k l (stereoPoint s w)‖ ≤ ε}

theorem stereoDenominator_le_eight (w : Fin 7 → ℝ)
    (hw : ∀ i, w i ∈ Icc (-1) 1) : stereoDenominator w ≤ 8 := by
  have hs : stereoRadiusSq w ≤ 7 := by
    calc
      stereoRadiusSq w ≤ ∑ _i : Fin 7, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        exact (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr (hw i))
      _ = 7 := by simp
  unfold stereoDenominator
  linarith

theorem clockCrossGradientStereoNumerator_abs_le {n : ℕ} {k l : VecZ}
    (i : Fin 8) (s ε : ℝ) (w : Fin 7 → ℝ)
    (hw : ∀ j, w j ∈ Icc (-1) 1)
    (hε : ‖orthonormalClockCrossGradientVector n k l (stereoPoint s w)‖ ≤ ε) :
    |eval w (clockCrossGradientStereoNumerator n k l i s)| ≤ 8^15 * ε := by
  have hcomp := PiLp.norm_apply_le (orthonormalClockCrossGradientVector n k l (stereoPoint s w)) i
  rw [Real.norm_eq_abs] at hcomp
  rw [clockCrossGradientStereoNumerator_eval, abs_mul,
    abs_of_nonneg (pow_nonneg (stereoDenominator_pos w).le _)]
  exact mul_le_mul (pow_le_pow_left₀ (stereoDenominator_pos w).le
    (stereoDenominator_le_eight w hw) 15) (hcomp.trans hε)
    (abs_nonneg _) (by positivity)

def chartSublevelConstant : ℝ :=
  DesertPolynomialSublevel.dimensionConstant 30 7 *
    ((8^15:ℝ) / chartCoefficientConstant) ^ (1 / 3840 : ℝ)

theorem chartSublevelConstant_pos : 0 < chartSublevelConstant := by
  apply mul_pos (DesertPolynomialSublevel.dimensionConstant_pos 30 7)
  apply Real.rpow_pos_of_pos
  exact div_pos (by positivity) chartCoefficientConstant_pos

/-- Ordinary seven-dimensional volume of the actual chart preimage is small,
uniformly in the complete shell and either signed chart. -/
theorem actual_chart_sublevel {n : ℕ} (hn : 1 ≤ n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n) (hkl : ¬ clockCollision k l)
    (s : ℝ) (hs : s^2 = 1) (ε : ℝ) (hε : 0 < ε) :
    volume.real (chartGradientSublevel n k l s ε) ≤
      chartSublevelConstant * ((n:ℝ)^8 * ε) ^ (1 / 3840 : ℝ) := by
  obtain ⟨i, e, he⟩ := actual_chart_coefficient_separation hn hk hl hkl
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hδ : 0 < chartCoefficientConstant * (n:ℝ)⁻¹ ^ 8 := by
    exact mul_pos chartCoefficientConstant_pos (pow_pos (inv_pos.mpr hnpos) _)
  have hbound := DesertPolynomialSublevel.seven_variable_degree_thirty_sublevel
    (clockCrossGradientStereoNumerator n k l i s)
    (clockCrossGradientStereoNumerator_totalDegree n k l i s)
    (8^15*ε) (chartCoefficientConstant * (n:ℝ)⁻¹ ^ 8)
    (by positivity) hδ ⟨e, he s hs⟩
  let S := {w : Fin 7 → ℝ | (∀ j, w j ∈ Icc (-1) 1) ∧
    |eval w (clockCrossGradientStereoNumerator n k l i s)| ≤ 8^15*ε}
  have hsub : chartGradientSublevel n k l s ε ⊆ S := by
    intro w hw
    exact ⟨hw.1, clockCrossGradientStereoNumerator_abs_le i s ε w hw.1 hw.2⟩
  have hfinite : volume S ≠ ⊤ := by
    apply ne_of_lt
    apply (measure_mono (show S ⊆ Icc (fun _ : Fin 7 => (-1:ℝ)) (fun _ => 1) from ?_)).trans_lt
      isCompact_Icc.measure_lt_top
    intro w hw
    exact ⟨fun j => (hw.1 j).1, fun j => (hw.1 j).2⟩
  have heq : (8^15*ε) / (chartCoefficientConstant * (n:ℝ)⁻¹ ^ 8) =
      ((8^15:ℝ) / chartCoefficientConstant) * ((n:ℝ)^8 * ε) := by
    field_simp [ne_of_gt chartCoefficientConstant_pos, ne_of_gt hnpos]
  have hrewrite : DesertPolynomialSublevel.dimensionConstant 30 7 *
      ((8^15*ε) / (chartCoefficientConstant * (n:ℝ)⁻¹ ^ 8))^(1/3840:ℝ) =
      chartSublevelConstant * ((n:ℝ)^8*ε)^(1/3840:ℝ) := by
    rw [heq, Real.mul_rpow (le_of_lt (div_pos (by positivity) chartCoefficientConstant_pos))
      (by positivity)]
    unfold chartSublevelConstant
    ring
  exact (measureReal_mono hsub hfinite).trans (hbound.trans_eq hrewrite)

end DesertOctavian

#print axioms DesertOctavian.clockCrossGradientStereoNumerator_abs_le
#print axioms DesertOctavian.chartSublevelConstant_pos
#print axioms DesertOctavian.actual_chart_sublevel

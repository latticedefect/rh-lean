import CompositeSeparation
import ChartCoefficientControl

/-! Exact signed stereographic numerators for V181's composite cross-gradient.
The arithmetic gap comes from the actual V183 shell triple and transfers through
the fixed homogeneous-degree-fifteen reconstruction on both signed charts. -/
noncomputable section
namespace DesertOctavian.V184
open MvPolynomial

def compositeCrossGradientStereoNumerator (b i j : VecR) (r : Fin 8) (s : ℝ) :
    ChartPoly :=
  stereoNumerator (V181.compositeCrossGradient b i j r) s

theorem compositeCrossGradientStereoNumerator_eval (b i j : VecR) (r : Fin 8)
    (s : ℝ) (w : Fin 7 → ℝ) :
    eval w (compositeCrossGradientStereoNumerator b i j r s) =
      stereoDenominator w ^ 15 *
        V181.compositeCrossGradientVector b i j (stereoPoint s w) r :=
  stereoNumerator_eval (V181.compositeCrossGradient_homogeneous b i j r) s w

theorem compositeCrossGradientStereoNumerator_totalDegree (b i j : VecR)
    (r : Fin 8) (s : ℝ) :
    (compositeCrossGradientStereoNumerator b i j r s).totalDegree ≤ 30 :=
  stereoNumerator_degree_fifteen _ (V181.compositeCrossGradient_homogeneous b i j r) s

def compositeChartCoefficientConstant : ℝ :=
  (6^16 * 12^32 : ℝ)⁻¹ / (stereoReconstructionMass + 1)

theorem compositeChartCoefficientConstant_pos : 0 < compositeChartCoefficientConstant := by
  have hM := stereoReconstructionMass_nonneg
  unfold compositeChartCoefficientConstant
  positivity

/-- One actual composite component and coefficient work for both signed charts.
The shell factors follow exactly from V183's denominator, with no evaluated
profile nonvanishing or tangency assumption. -/
theorem actual_composite_chart_coefficient_separation
    (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n)
    (h : ¬ V158.outerProfileMatch n hn m hm b i j) :
    ∃ r : Fin 8, ∃ e : Fin 7 →₀ ℕ, ∀ s : ℝ, s^2 = 1 →
      compositeChartCoefficientConstant * (m : ℝ)⁻¹ ^ 8 * (n : ℝ)⁻¹ ^ 8 ≤
        |coeff e (compositeCrossGradientStereoNumerator
          (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) r s)| := by
  obtain ⟨r, d, hd⟩ := V183.actual_orthonormal_coefficient_separation n hn m hm b i j h
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hgap : (6^16 * (12^4 * (m : ℝ) * (n : ℝ))^8)⁻¹ =
      (6^16 * 12^32 : ℝ)⁻¹ * (m : ℝ)⁻¹ ^ 8 * (n : ℝ)⁻¹ ^ 8 := by
    simp only [mul_inv_rev, inv_pow, mul_pow]
    ring
  rw [hgap] at hd
  have hδ : 0 < (6^16 * 12^32 : ℝ)⁻¹ * (m : ℝ)⁻¹ ^ 8 * (n : ℝ)⁻¹ ^ 8 := by
    positivity
  obtain ⟨e, he⟩ := stereoNumerator_coefficient_separation
    (V181.compositeCrossGradient (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) r)
    (V181.compositeCrossGradient_homogeneous _ _ _ r) _ hδ ⟨d, hd⟩
  have hbase : compositeChartCoefficientConstant * (m : ℝ)⁻¹ ^ 8 * (n : ℝ)⁻¹ ^ 8 ≤
      |coeff e (stereoNumerator
        (V181.compositeCrossGradient (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) r) 1)| := by
    convert he using 1
    unfold compositeChartCoefficientConstant
    ring
  refine ⟨r, e, fun s hs => ?_⟩
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · exact hbase
  · simpa only [compositeCrossGradientStereoNumerator,
      stereoNumerator_neg_fifteen (V181.compositeCrossGradient_homogeneous _ _ _ r),
      coeff_neg, abs_neg] using hbase

end DesertOctavian.V184

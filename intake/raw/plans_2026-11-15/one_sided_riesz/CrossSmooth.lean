-- rh-lean's own (2026-11-15; Tom: "Go on"). The cross-correlation `X(y) = ∫ u(w) v(w + y) dw` of two compactly supported
-- functions is differentiable in `y`, with derivative the cross-correlation with `v′` (`hasDerivAt_crossCorr`), hence
-- continuous, with continuous derivative when `v` is `C²`. Needed to apply the Abel bridge to the far pairing
-- `RH.CrossPairing.weilSB_of_disjoint_kernel`. Compile against `.lake/intake_build` (it imports the intake module
-- `CrossPairing`). Intake only: not built, not in the DAG.
import CrossPairing
import AbelBridge

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.CrossPairing

/-- **The derivative of a cross-correlation.** For `u` continuous and `v` of class `C¹`, both compactly supported,
`X = crossCorr u v` has derivative `crossCorr u v′` at every point.
Proof path: the far pairing's kernel `t^(-1/2) X(log t)` is `C¹`, as the Abel bridge needs. -/
theorem hasDerivAt_crossCorr {u v : ℝ → ℝ} (hu : Continuous u) (hus : HasCompactSupport u)
    (hv : ContDiff ℝ 1 v) (hvs : HasCompactSupport v) (y₀ : ℝ) :
    HasDerivAt (crossCorr u v) (crossCorr u (deriv v) y₀) y₀ := by
  have hvc : Continuous v := hv.continuous
  have hdc : Continuous (deriv v) := hv.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := hdc.bounded_above_of_compact_support hvs.deriv
  have hui : Integrable u := hu.integrable_of_hasCompactSupport hus
  have hF_meas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (fun w => u w * v (w + y)) volume :=
    Eventually.of_forall fun y => (hu.mul (hvc.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  have hF_int : Integrable (fun w => u w * v (w + y₀)) volume :=
    (hu.mul (hvc.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport hus.mul_right
  have hF'_meas : AEStronglyMeasurable (fun w => u w * deriv v (w + y₀)) volume :=
    (hu.mul (hdc.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  have h_bound : ∀ᵐ w ∂volume, ∀ y ∈ Metric.ball y₀ 1, ‖u w * deriv v (w + y)‖ ≤ |u w| * M := by
    refine Eventually.of_forall fun w y _ => ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
  have h_diff : ∀ᵐ w ∂volume, ∀ y ∈ Metric.ball y₀ 1,
      HasDerivAt (fun y => u w * v (w + y)) (u w * deriv v (w + y)) y := by
    refine Eventually.of_forall fun w y _ => ?_
    have h1 : HasDerivAt v (deriv v (w + y)) (w + y) :=
      ((hv.differentiable one_ne_zero).differentiableAt).hasDerivAt
    exact (h1.comp_const_add w y).const_mul (u w)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y w => u w * v (w + y)) (F' := fun y w => u w * deriv v (w + y))
    (Metric.ball_mem_nhds y₀ one_pos) hF_meas hF_int hF'_meas h_bound (hui.abs.mul_const M) h_diff
  exact key.2

/-- The cross-correlation is continuous. -/
theorem continuous_crossCorr {u v : ℝ → ℝ} (hu : Continuous u) (hus : HasCompactSupport u)
    (hv : ContDiff ℝ 1 v) (hvs : HasCompactSupport v) : Continuous (crossCorr u v) :=
  continuous_iff_continuousAt.mpr fun y => (hasDerivAt_crossCorr hu hus hv hvs y).continuousAt

/-- The derivative of the cross-correlation is continuous when `v′` is `C¹`. -/
theorem continuous_crossCorr_deriv {u v : ℝ → ℝ} (hu : Continuous u) (hus : HasCompactSupport u)
    (hv1 : ContDiff ℝ 1 (deriv v)) (hvs : HasCompactSupport v) : Continuous (crossCorr u (deriv v)) :=
  continuous_crossCorr hu hus hv1 hvs.deriv

/-- For a smooth function, the derivative is `C¹`. -/
theorem contDiff_one_deriv_of_smooth {v : ℝ → ℝ} (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v) :
    ContDiff ℝ 1 (deriv v) :=
  ((contDiff_infty_iff_deriv.mp hv).2).of_le (by exact_mod_cast le_top)

end RH.OneSided

#print axioms RH.OneSided.hasDerivAt_crossCorr
#print axioms RH.OneSided.continuous_crossCorr_deriv
#print axioms RH.OneSided.contDiff_one_deriv_of_smooth

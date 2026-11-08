import CompositePhaseEscape
import RadialRegularizer
import CrossGradientBounds

/-! Uniform bounds for the exact V188 escape field and its first ambient
Frechet derivative. The radial bridge preserves the literal cutoff and scale. -/
noncomputable section
open scoped ContDiff
namespace DesertOctavian.V196

/-- The original field is exactly the original radial regularization of C. -/
theorem compositePhaseEscape_eq_radial (b i j : VecR) (ε : ℝ) (v : ClockEuclidean) :
    V188.compositePhaseEscape b i j ε v =
      (8 * euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v *
        euclideanPolynomial V180.orthonormalInputPolynomial v / ε ^ 2) •
          V193.phaseRadialRegularizer ε (V181.compositeCrossGradientVector b i j v) := by
  simp only [V188.compositePhaseEscape, V193.phaseRadialRegularizer,
    V187.compositeGradientRatio, smul_smul]

/-- The literal epsilon factor can be separated without any nonzero premise. -/
theorem compositePhaseEscape_eq_scaled_product (b i j : VecR) (ε : ℝ) :
    V188.compositePhaseEscape b i j ε = fun v => (8 / ε ^ 2) •
      ((euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v *
        euclideanPolynomial V180.orthonormalInputPolynomial v) •
          V193.phaseRadialRegularizer ε (V181.compositeCrossGradientVector b i j v)) := by
  funext v
  rw [compositePhaseEscape_eq_radial, smul_smul]
  congr 1
  ring

/-- Actual smoothness discharges the full product and composition rules. -/
theorem compositePhaseEscape_hasFDerivAt (b i j : VecR) (ε : ℝ) (v : ClockEuclidean) :
    let P := euclideanPolynomial (V180.orthonormalCompositePolynomial b i j)
    let Q := euclideanPolynomial V180.orthonormalInputPolynomial
    let C := V181.compositeCrossGradientVector b i j
    let R := V193.phaseRadialRegularizer ε
    HasFDerivAt (V188.compositePhaseEscape b i j ε)
      ((8 / ε ^ 2) • ((P v * Q v) • ((fderiv ℝ R (C v)).comp (fderiv ℝ C v)) +
        (P v • fderiv ℝ Q v + Q v • fderiv ℝ P v).smulRight (R (C v)))) v := by
  dsimp only
  rw [compositePhaseEscape_eq_scaled_product]
  have hP := ((euclideanPolynomial_contDiff
    (V180.orthonormalCompositePolynomial b i j)).differentiable (by simp) v).hasFDerivAt
  have hQ := ((euclideanPolynomial_contDiff
    V180.orthonormalInputPolynomial).differentiable (by simp) v).hasFDerivAt
  have hC := ((V195.compositeCrossGradientVector_contDiff b i j).differentiable
    (by simp) v).hasFDerivAt
  have hR := ((V193.phaseRadialRegularizer_contDiff ε).differentiable
    (by simp) (V181.compositeCrossGradientVector b i j v)).hasFDerivAt
  exact ((hP.mul hQ).smul (hR.comp v hC)).const_smul (8 / ε ^ 2)

/-- Finite product estimates in the actual vector and operator norms. -/
theorem escapeProduct_norm_bounds (p q : ℝ)
    (dp dq : ClockEuclidean →L[ℝ] ℝ) (r : ClockEuclidean)
    (dr dc : ClockEuclidean →L[ℝ] ClockEuclidean) (L M B : ℝ)
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hp : ‖p‖ ≤ L) (hq : ‖q‖ ≤ L) (hdp : ‖dp‖ ≤ L) (hdq : ‖dq‖ ≤ L)
    (hr : ‖r‖ ≤ M) (hdr : ‖dr‖ ≤ B) (hdc : ‖dc‖ ≤ M) :
    ‖(p * q) • r‖ ≤ L ^ 2 * M ∧
      ‖(p * q) • dr.comp dc + (p • dq + q • dp).smulRight r‖ ≤
        L ^ 2 * M * (B + 2) := by
  have hpq : ‖p * q‖ ≤ L ^ 2 := by
    rw [norm_mul, pow_two]
    exact mul_le_mul hp hq (norm_nonneg q) hL
  have hd : ‖p • dq + q • dp‖ ≤ 2 * L ^ 2 := by
    calc
      _ ≤ ‖p • dq‖ + ‖q • dp‖ := norm_add_le _ _
      _ = ‖p‖ * ‖dq‖ + ‖q‖ * ‖dp‖ := by rw [norm_smul, norm_smul]
      _ ≤ L * L + L * L := add_le_add
        (mul_le_mul hp hdq (norm_nonneg dq) hL)
        (mul_le_mul hq hdp (norm_nonneg dp) hL)
      _ = _ := by ring
  have hcomp : ‖dr.comp dc‖ ≤ B * M :=
    (ContinuousLinearMap.opNorm_comp_le dr dc).trans
      (mul_le_mul hdr hdc (norm_nonneg dc) hB)
  constructor
  · rw [norm_smul]
    exact mul_le_mul hpq hr (norm_nonneg r) (sq_nonneg L)
  · calc
      _ ≤ ‖(p * q) • dr.comp dc‖ + ‖(p • dq + q • dp).smulRight r‖ :=
        norm_add_le ((p * q) • dr.comp dc) ((p • dq + q • dp).smulRight r)
      _ ≤ ‖p * q‖ * ‖dr.comp dc‖ + ‖p • dq + q • dp‖ * ‖r‖ :=
        add_le_add (ContinuousLinearMap.opNorm_smul_le (p * q) (dr.comp dc))
          (le_of_eq (ContinuousLinearMap.norm_smulRight_apply (p • dq + q • dp) r))
      _ ≤ L ^ 2 * (B * M) + (2 * L ^ 2) * M := add_le_add
        (mul_le_mul hpq hcomp (norm_nonneg (dr.comp dc)) (sq_nonneg L))
        (mul_le_mul hd hr (norm_nonneg r) (by positivity))
      _ = _ := by ring

/-- One positive constant precedes all actual shells, triples and positive scales.
The stronger closed-ball scope retains zeros and exact profile matches. -/
theorem actual_escape_uniform_bounds_closedBall :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (m : ℕ), 1 ≤ m →
      ∀ (b : ShellIndex m) (i j : ShellIndex n) (ε : ℝ), 0 < ε →
      ∀ (v : ClockEuclidean), ‖v‖ ≤ 1 →
      ‖V188.compositePhaseEscape
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε v‖ ≤ K / ε ^ 2 ∧
      ‖fderiv ℝ (V188.compositePhaseEscape
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε) v‖ ≤ K / ε ^ 2 := by
  obtain ⟨L, hL, hprofile⟩ := V194.actual_profile_uniform_jets_closedBall
  obtain ⟨M, hM, hcross⟩ := V195.actual_crossGradient_uniform_bounds_closedBall
  obtain ⟨B, hB, hradial⟩ := V193.phaseRadialRegularizer_uniform_derivative_bound
  refine ⟨8 * L ^ 2 * M * (B + 2), by positivity, fun n hn m hm b i j ε hε v hv => ?_⟩
  obtain ⟨hp, hq, hdp, hdq, _, _⟩ := hprofile n hn m hm b i j v hv
  obtain ⟨hc, hdc⟩ := hcross n hn m hm b i j v hv
  have h := escapeProduct_norm_bounds
    (euclideanPolynomial (V180.orthonormalCompositePolynomial
      (physicalVec b.1) (physicalVec i.1) (physicalVec j.1)) v)
    (euclideanPolynomial V180.orthonormalInputPolynomial v)
    (fderiv ℝ (euclideanPolynomial (V180.orthonormalCompositePolynomial
      (physicalVec b.1) (physicalVec i.1) (physicalVec j.1))) v)
    (fderiv ℝ (euclideanPolynomial V180.orthonormalInputPolynomial) v)
    (V193.phaseRadialRegularizer ε (V181.compositeCrossGradientVector
      (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) v))
    (fderiv ℝ (V193.phaseRadialRegularizer ε) (V181.compositeCrossGradientVector
      (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) v))
    (fderiv ℝ (V181.compositeCrossGradientVector
      (physicalVec b.1) (physicalVec i.1) (physicalVec j.1)) v)
    L M B hL.le hB.le hp hq hdp hdq
    ((V193.phaseRadialRegularizer_norm_le _ _).trans hc) (hradial ε hε _) hdc
  have hscale : 0 ≤ 8 / ε ^ 2 := by positivity
  have hvalue : L ^ 2 * M ≤ L ^ 2 * M * (B + 2) := by
    nlinarith [mul_nonneg (sq_nonneg L) hM.le,
      mul_nonneg (mul_nonneg (sq_nonneg L) hM.le) hB.le]
  constructor
  · rw [compositePhaseEscape_eq_scaled_product]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale]
    calc
      _ ≤ (8 / ε ^ 2) * (L ^ 2 * M * (B + 2)) :=
        mul_le_mul_of_nonneg_left (h.1.trans hvalue) hscale
      _ = _ := by ring
  · rw [(compositePhaseEscape_hasFDerivAt _ _ _ _ _).fderiv]
    calc
      _ ≤ ‖8 / ε ^ 2‖ * _ := ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ (8 / ε ^ 2) * (L ^ 2 * M * (B + 2)) := by
        rw [Real.norm_eq_abs, abs_of_nonneg hscale]
        exact mul_le_mul_of_nonneg_left h.2 hscale
      _ = _ := by ring

/-- Explicit original-sphere endpoint, retaining the full ambient derivative. -/
theorem actual_escape_uniform_bounds_sphere :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (m : ℕ), 1 ≤ m →
      ∀ (b : ShellIndex m) (i j : ShellIndex n) (ε : ℝ), 0 < ε →
      ∀ (v : ClockSphere),
      ‖V188.compositePhaseEscape
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε v‖ ≤ K / ε ^ 2 ∧
      ‖fderiv ℝ (V188.compositePhaseEscape
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε) v‖ ≤ K / ε ^ 2 := by
  obtain ⟨K, hK, h⟩ := actual_escape_uniform_bounds_closedBall
  refine ⟨K, hK, fun n hn m hm b i j ε hε v => h n hn m hm b i j ε hε v ?_⟩
  exact le_of_eq (by simpa only [Metric.mem_sphere, dist_zero_right] using v.property)

end DesertOctavian.V196

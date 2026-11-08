import CompositeDifferential
import ActualProfileJets

/-! Uniform bounds for the exact V181 cross-gradient and its first ambient
Frechet derivative. The constants are supplied by actual V194 profile jets. -/
noncomputable section
open scoped ContDiff
namespace DesertOctavian.V195

/-- The unchanged vector is globally smooth, including its zero strata. -/
theorem compositeCrossGradientVector_contDiff (b i j : VecR) :
    ContDiff ℝ ∞ (V181.compositeCrossGradientVector b i j) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 8 => ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro r
  exact euclideanPolynomial_contDiff (V181.compositeCrossGradient b i j r)

/-- Exact identification with the actual first ambient profile derivatives. -/
theorem compositeCrossGradientCovector_eq_fderiv (b i j : VecR) (v : ClockEuclidean) :
    V181.compositeCrossGradientCovector b i j v =
      euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v •
        fderiv ℝ (euclideanPolynomial V180.orthonormalInputPolynomial) v -
      euclideanPolynomial V180.orthonormalInputPolynomial v •
        fderiv ℝ (euclideanPolynomial (V180.orthonormalCompositePolynomial b i j)) v := by
  rw [V181.compositeCrossGradientCovector_eq,
    (euclideanPolynomial_hasFDerivAt _ v).fderiv,
    (euclideanPolynomial_hasFDerivAt _ v).fderiv]

/-- The full continuous-linear-map product rule, with no nonzero assumption. -/
theorem compositeCrossGradientCovector_hasFDerivAt (b i j : VecR) (v : ClockEuclidean) :
    let P := euclideanPolynomial (V180.orthonormalCompositePolynomial b i j)
    let Q := euclideanPolynomial V180.orthonormalInputPolynomial
    HasFDerivAt (V181.compositeCrossGradientCovector b i j)
      ((P v • fderiv ℝ (fderiv ℝ Q) v + (fderiv ℝ P v).smulRight (fderiv ℝ Q v)) -
       (Q v • fderiv ℝ (fderiv ℝ P) v + (fderiv ℝ Q v).smulRight (fderiv ℝ P v))) v := by
  dsimp only
  have hP := euclideanPolynomial_contDiff (V180.orthonormalCompositePolynomial b i j)
  have hQ := euclideanPolynomial_contDiff V180.orthonormalInputPolynomial
  have hdP : ContDiff ℝ ∞ (fderiv ℝ
      (euclideanPolynomial (V180.orthonormalCompositePolynomial b i j))) :=
    hP.fderiv_right (by simp)
  have hdQ : ContDiff ℝ ∞ (fderiv ℝ
      (euclideanPolynomial V180.orthonormalInputPolynomial)) := hQ.fderiv_right (by simp)
  have he := funext (compositeCrossGradientCovector_eq_fderiv b i j)
  rw [he]
  exact ((hP.differentiable (by simp) v).hasFDerivAt.smul
    (hdQ.differentiable (by simp) v).hasFDerivAt).sub
      ((hQ.differentiable (by simp) v).hasFDerivAt.smul (hdP.differentiable (by simp) v).hasFDerivAt)

/-- Riesz identification retains the existing Euclidean and covector norms. -/
theorem compositeCrossGradientCovector_norm (b i j : VecR) (v : ClockEuclidean) :
    ‖V181.compositeCrossGradientCovector b i j v‖ =
      ‖V181.compositeCrossGradientVector b i j v‖ := by
  rw [V181.compositeCrossGradientCovector_eq_inner, innerSL_apply_norm]

/-- Exact ambient derivative transport of the actual vector through innerSL. -/
theorem compositeCrossGradientCovector_fderiv (b i j : VecR) (v : ClockEuclidean) :
    fderiv ℝ (V181.compositeCrossGradientCovector b i j) v =
      (innerSL ℝ).comp (fderiv ℝ (V181.compositeCrossGradientVector b i j) v) := by
  have he := funext (V181.compositeCrossGradientCovector_eq_inner b i j)
  rw [he]
  exact ((innerSL ℝ).hasFDerivAt.comp v
    (((compositeCrossGradientVector_contDiff b i j).differentiable (by simp) v).hasFDerivAt)).fderiv

/-- The derivative transport is isometric in the existing operator norm. -/
theorem compositeCrossGradientCovector_fderiv_norm (b i j : VecR) (v : ClockEuclidean) :
    ‖fderiv ℝ (V181.compositeCrossGradientCovector b i j) v‖ =
      ‖fderiv ℝ (V181.compositeCrossGradientVector b i j) v‖ := by
  rw [compositeCrossGradientCovector_fderiv]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro a
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_norm]
    exact (fderiv ℝ (V181.compositeCrossGradientVector b i j) v).le_opNorm a
  · refine (fderiv ℝ (V181.compositeCrossGradientVector b i j) v).opNorm_le_bound
      (norm_nonneg ((innerSL ℝ).comp
        (fderiv ℝ (V181.compositeCrossGradientVector b i j) v))) ?_
    intro a
    have h := ((innerSL ℝ).comp
      (fderiv ℝ (V181.compositeCrossGradientVector b i j) v)).le_opNorm a
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_norm] using h


/-- The two finite product estimates in the actual ambient operator norms. -/
theorem profileCrossProduct_norm_bounds (p q : ℝ)
    (dp dq : ClockEuclidean →L[ℝ] ℝ)
    (ddp ddq : ClockEuclidean →L[ℝ] (ClockEuclidean →L[ℝ] ℝ))
    (L : ℝ) (hL : 0 ≤ L)
    (hP : ‖p‖ ≤ L) (hQ : ‖q‖ ≤ L) (hdP : ‖dp‖ ≤ L) (hdQ : ‖dq‖ ≤ L)
    (hddP : ‖ddp‖ ≤ L) (hddQ : ‖ddq‖ ≤ L) :
    ‖p • dq - q • dp‖ ≤ 2 * L ^ 2 ∧
      ‖(p • ddq + dp.smulRight dq) - (q • ddp + dq.smulRight dp)‖ ≤ 4 * L ^ 2 := by
  constructor
  · calc
      ‖p • dq - q • dp‖ ≤
          ‖p • dq‖ + ‖q • dp‖ := norm_sub_le _ _
      _ = ‖p‖ * ‖dq‖ + ‖q‖ * ‖dp‖ := by
        rw [norm_smul, norm_smul]
      _ ≤ L * L + L * L := add_le_add
        (mul_le_mul hP hdQ (norm_nonneg _) hL)
        (mul_le_mul hQ hdP (norm_nonneg _) hL)
      _ = 2 * L ^ 2 := by ring
  · calc
      ‖(p • ddq + (dp).smulRight (dq)) -
        (q • ddp + (dq).smulRight (dp))‖ ≤
          ‖p • ddq + dp.smulRight dq‖ + ‖q • ddp + dq.smulRight dp‖ :=
        norm_sub_le (p • ddq + dp.smulRight dq) (q • ddp + dq.smulRight dp)
      _ ≤ (‖p • ddq‖ +
            ‖(dp).smulRight (dq)‖) +
          (‖q • ddp‖ +
            ‖(dq).smulRight (dp)‖) :=
        add_le_add (norm_add_le (p • ddq) (dp.smulRight dq))
          (norm_add_le (q • ddp) (dq.smulRight dp))
      _ ≤ (‖p‖ * ‖ddq‖ +
          ‖dp‖ * ‖dq‖) +
          (‖q‖ * ‖ddp‖ +
          ‖dq‖ * ‖dp‖) :=
        add_le_add
          (add_le_add (ContinuousLinearMap.opNorm_smul_le p ddq)
            (le_of_eq (ContinuousLinearMap.norm_smulRight_apply dp dq)))
          (add_le_add (ContinuousLinearMap.opNorm_smul_le q ddp)
            (le_of_eq (ContinuousLinearMap.norm_smulRight_apply dq dp)))
      _ ≤ (L * L + L * L) + (L * L + L * L) := add_le_add
        (add_le_add (mul_le_mul hP hddQ (norm_nonneg ddq) hL)
          (mul_le_mul hdP hdQ (norm_nonneg _) hL))
        (add_le_add (mul_le_mul hQ hddP (norm_nonneg ddp) hL)
          (mul_le_mul hdQ hdP (norm_nonneg _) hL))
      _ = 4 * L ^ 2 := by ring

/-- Product estimates from the actual six profile jets, without profile exclusions. -/
theorem compositeCrossGradient_bounds_of_profile_jets (b i j : VecR)
    (v : ClockEuclidean) (L : ℝ) (hL : 0 ≤ L)
    (hP : ‖euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v‖ ≤ L)
    (hQ : ‖euclideanPolynomial V180.orthonormalInputPolynomial v‖ ≤ L)
    (hdP : ‖fderiv ℝ (euclideanPolynomial (V180.orthonormalCompositePolynomial b i j)) v‖ ≤ L)
    (hdQ : ‖fderiv ℝ (euclideanPolynomial V180.orthonormalInputPolynomial) v‖ ≤ L)
    (hddP : ‖fderiv ℝ (fderiv ℝ
      (euclideanPolynomial (V180.orthonormalCompositePolynomial b i j))) v‖ ≤ L)
    (hddQ : ‖fderiv ℝ (fderiv ℝ
      (euclideanPolynomial V180.orthonormalInputPolynomial)) v‖ ≤ L) :
    ‖V181.compositeCrossGradientVector b i j v‖ ≤ 2 * L ^ 2 ∧
      ‖fderiv ℝ (V181.compositeCrossGradientVector b i j) v‖ ≤ 4 * L ^ 2 := by
  have h := profileCrossProduct_norm_bounds
    (euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v)
    (euclideanPolynomial V180.orthonormalInputPolynomial v)
    (fderiv ℝ (euclideanPolynomial (V180.orthonormalCompositePolynomial b i j)) v)
    (fderiv ℝ (euclideanPolynomial V180.orthonormalInputPolynomial) v)
    (fderiv ℝ (fderiv ℝ (euclideanPolynomial (V180.orthonormalCompositePolynomial b i j))) v)
    (fderiv ℝ (fderiv ℝ (euclideanPolynomial V180.orthonormalInputPolynomial)) v)
    L hL hP hQ hdP hdQ hddP hddQ
  constructor
  · rw [← compositeCrossGradientCovector_norm, compositeCrossGradientCovector_eq_fderiv]
    exact h.1
  · rw [← compositeCrossGradientCovector_fderiv_norm,
      (compositeCrossGradientCovector_hasFDerivAt b i j v).fderiv]
    exact h.2

/-- One positive bound precedes all actual physical shells and ordered triples.
The complete closed ball includes every zero and every profile match. -/
theorem actual_crossGradient_uniform_bounds_closedBall :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (m : ℕ), 1 ≤ m →
      ∀ (b : ShellIndex m) (i j : ShellIndex n) (v : ClockEuclidean), ‖v‖ ≤ 1 →
      ‖V181.compositeCrossGradientVector
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) v‖ ≤ M ∧
      ‖fderiv ℝ (V181.compositeCrossGradientVector
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1)) v‖ ≤ M := by
  obtain ⟨L, hL, h⟩ := V194.actual_profile_uniform_jets_closedBall
  refine ⟨4 * L ^ 2, by positivity, fun n hn m hm b i j v hv => ?_⟩
  obtain ⟨hP, hQ, hdP, hdQ, hddP, hddQ⟩ := h n hn m hm b i j v hv
  obtain ⟨hC, hdC⟩ := compositeCrossGradient_bounds_of_profile_jets
    (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) v L (le_of_lt hL)
    hP hQ hdP hdQ hddP hddQ
  exact ⟨hC.trans (by nlinarith [sq_nonneg L]), hdC⟩

/-- The exact original-sphere endpoint, with the first ambient derivative. -/
theorem actual_crossGradient_uniform_bounds_sphere :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (m : ℕ), 1 ≤ m →
      ∀ (b : ShellIndex m) (i j : ShellIndex n) (v : ClockSphere),
      ‖V181.compositeCrossGradientVector
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) v‖ ≤ M ∧
      ‖fderiv ℝ (V181.compositeCrossGradientVector
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1)) v‖ ≤ M := by
  obtain ⟨M, hM, h⟩ := actual_crossGradient_uniform_bounds_closedBall
  refine ⟨M, hM, fun n hn m hm b i j v => h n hn m hm b i j v ?_⟩
  exact le_of_eq (by simpa only [Metric.mem_sphere, dist_zero_right] using v.property)

end DesertOctavian.V195

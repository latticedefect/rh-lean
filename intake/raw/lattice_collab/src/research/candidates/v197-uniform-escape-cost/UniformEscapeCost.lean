import CompositeIntegration
import EscapeFieldBounds

/-! Uniform control of the unchanged V191 escape cost. Every ordered frame
coefficient keeps its literal half, and integration uses sphereMeasure. -/
noncomputable section
open scoped BigOperators ContDiff
open MeasureTheory
namespace DesertOctavian.V197

/-- Coordinate projections are contractions for the actual Euclidean norm. -/
theorem euclidean_proj_norm_le_one (r : Fin 8) :
    ‖(EuclideanSpace.proj r : ClockEuclidean →L[ℝ] ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  simpa only [one_mul] using PiLp.norm_apply_le v r

/-- Exact ambient product rule for the original ordered half coefficient. -/
theorem compositeEscapeRotationCoefficient_fderiv (b i j : VecR) (ε : ℝ)
    (r s : Fin 8) (v : ClockEuclidean) :
    fderiv ℝ (V189.compositeEscapeRotationCoefficient b i j ε r s) v =
      (1 / 2 : ℝ) •
        ((v r) • (EuclideanSpace.proj s).comp
            (fderiv ℝ (V188.compositePhaseEscape b i j ε) v) +
          (V188.compositePhaseEscape b i j ε v s) • EuclideanSpace.proj r -
          ((v s) • (EuclideanSpace.proj r).comp
            (fderiv ℝ (V188.compositePhaseEscape b i j ε) v) +
            (V188.compositePhaseEscape b i j ε v r) • EuclideanSpace.proj s)) := by
  have hE := ((V188.compositePhaseEscape_contDiff b i j ε).differentiable
    (by simp) v).hasFDerivAt
  have hr := (EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt (x := v)
  have hs := (EuclideanSpace.proj (𝕜 := ℝ) s).hasFDerivAt (x := v)
  have hEr := (EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt.comp v hE
  have hEs := (EuclideanSpace.proj (𝕜 := ℝ) s).hasFDerivAt.comp v hE
  have h := (((hr.mul hEs).sub (hs.mul hEr)).const_smul (1 / 2 : ℝ)).fderiv
  have heq : V189.compositeEscapeRotationCoefficient b i j ε r s =
      fun w : ClockEuclidean => (1 / 2 : ℝ) •
        (w r * V188.compositePhaseEscape b i j ε w s -
          w s * V188.compositePhaseEscape b i j ε w r) := by
    funext w
    simp only [V189.compositeEscapeRotationCoefficient, smul_eq_mul]
    ring
  rw [heq]
  exact h

/-- The value and full operator derivative bounds retain every ordered pair,
including the diagonal, with no nonzero profile or field premise. -/
theorem compositeEscapeRotationCoefficient_norm_bounds (b i j : VecR) (ε : ℝ)
    (r s : Fin 8) (v : ClockEuclidean) (A : ℝ) (hA : 0 ≤ A) (hv : ‖v‖ ≤ 1)
    (hE : ‖V188.compositePhaseEscape b i j ε v‖ ≤ A)
    (hDE : ‖fderiv ℝ (V188.compositePhaseEscape b i j ε) v‖ ≤ A) :
    ‖V189.compositeEscapeRotationCoefficient b i j ε r s v‖ ≤ A ∧
      ‖fderiv ℝ (V189.compositeEscapeRotationCoefficient b i j ε r s) v‖ ≤ 2 * A := by
  have hx (k : Fin 8) : ‖v k‖ ≤ 1 := (PiLp.norm_apply_le v k).trans hv
  have hy (k : Fin 8) : ‖V188.compositePhaseEscape b i j ε v k‖ ≤ A :=
    (PiLp.norm_apply_le (V188.compositePhaseEscape b i j ε v) k).trans hE
  have hcomp (k : Fin 8) :
      ‖(EuclideanSpace.proj k).comp
        (fderiv ℝ (V188.compositePhaseEscape b i j ε) v)‖ ≤ A := by
    calc
      _ ≤ ‖(EuclideanSpace.proj k : ClockEuclidean →L[ℝ] ℝ)‖ *
          ‖fderiv ℝ (V188.compositePhaseEscape b i j ε) v‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * A := mul_le_mul (euclidean_proj_norm_le_one k) hDE (norm_nonneg _) (by norm_num)
      _ = A := one_mul A
  have hprod (k l : Fin 8) :
      ‖v k * V188.compositePhaseEscape b i j ε v l‖ ≤ A := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (hx k) (hy l) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have hterm (k l : Fin 8) :
      ‖(v k) • (EuclideanSpace.proj l).comp
          (fderiv ℝ (V188.compositePhaseEscape b i j ε) v) +
        (V188.compositePhaseEscape b i j ε v l) •
          (EuclideanSpace.proj k : ClockEuclidean →L[ℝ] ℝ)‖ ≤ 2 * A := by
    calc
      _ ≤ ‖(v k) • (EuclideanSpace.proj l).comp
          (fderiv ℝ (V188.compositePhaseEscape b i j ε) v)‖ +
          ‖(V188.compositePhaseEscape b i j ε v l) •
            (EuclideanSpace.proj k : ClockEuclidean →L[ℝ] ℝ)‖ := norm_add_le _ _
      _ ≤ ‖v k‖ * ‖(EuclideanSpace.proj l).comp
          (fderiv ℝ (V188.compositePhaseEscape b i j ε) v)‖ +
          ‖V188.compositePhaseEscape b i j ε v l‖ *
            ‖(EuclideanSpace.proj k : ClockEuclidean →L[ℝ] ℝ)‖ :=
        add_le_add (ContinuousLinearMap.opNorm_smul_le _ _)
          (ContinuousLinearMap.opNorm_smul_le _ _)
      _ ≤ 1 * A + A * 1 := add_le_add
        (mul_le_mul (hx k) (hcomp l) (norm_nonneg _) (by norm_num))
        (mul_le_mul (hy l) (euclidean_proj_norm_le_one k) (norm_nonneg _) hA)
      _ = 2 * A := by ring
  constructor
  · change ‖(_ - _) / (2 : ℝ)‖ ≤ A
    rw [norm_div]
    rw [show ‖(2 : ℝ)‖ = 2 by norm_num]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    calc
      _ ≤ ‖v r * V188.compositePhaseEscape b i j ε v s‖ +
          ‖v s * V188.compositePhaseEscape b i j ε v r‖ := norm_sub_le _ _
      _ ≤ A + A := add_le_add (hprod r s) (hprod s r)
      _ = A * 2 := by ring
  · rw [compositeEscapeRotationCoefficient_fderiv]
    calc
      _ ≤ ‖(1 / 2 : ℝ)‖ * _ := ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ ‖(1 / 2 : ℝ)‖ * (2 * A + 2 * A) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (norm_sub_le _ _).trans (add_le_add (hterm r s) (hterm s r))
      _ = 2 * A := by norm_num; ring

/-- Bound for the unchanged tangent, without an off-diagonal restriction. -/
theorem coordinateTangent_norm_le (r s : Fin 8) (v : ClockEuclidean) :
    ‖coordinateTangent r s v‖ ≤ 2 * ‖v‖ := by
  calc
    _ ≤ ‖EuclideanSpace.single s (v r)‖ + ‖EuclideanSpace.single r (v s)‖ := norm_sub_le _ _
    _ = ‖v r‖ + ‖v s‖ := by rw [EuclideanSpace.norm_single, EuclideanSpace.norm_single]
    _ ≤ ‖v‖ + ‖v‖ := add_le_add (PiLp.norm_apply_le v r) (PiLp.norm_apply_le v s)
    _ = 2 * ‖v‖ := by ring

/-- The complete ordered Fin8-by-Fin8 divergence is controlled pointwise. -/
theorem compositeEscapeDivergence_abs_le (b i j : VecR) (ε : ℝ)
    (v : ClockEuclidean) (A : ℝ) (hA : 0 ≤ A) (hv : ‖v‖ ≤ 1)
    (hE : ‖V188.compositePhaseEscape b i j ε v‖ ≤ A)
    (hDE : ‖fderiv ℝ (V188.compositePhaseEscape b i j ε) v‖ ≤ A) :
    |V190.compositeEscapeDivergence b i j ε v| ≤ 256 * A := by
  have ht (r s : Fin 8) : ‖coordinateTangent r s v‖ ≤ 2 :=
    (coordinateTangent_norm_le r s v).trans (by linarith)
  have hterm (r s : Fin 8) :
      ‖fderiv ℝ (V189.compositeEscapeRotationCoefficient b i j ε r s) v
        (coordinateTangent r s v)‖ ≤ 4 * A := by
    calc
      _ ≤ ‖fderiv ℝ (V189.compositeEscapeRotationCoefficient b i j ε r s) v‖ *
          ‖coordinateTangent r s v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * A) * 2 := mul_le_mul
        (compositeEscapeRotationCoefficient_norm_bounds b i j ε r s v A hA hv hE hDE).2
        (ht r s) (norm_nonneg _) (by positivity)
      _ = 4 * A := by ring
  change ‖∑ r : Fin 8, ∑ s : Fin 8,
    fderiv ℝ (V189.compositeEscapeRotationCoefficient b i j ε r s) v
      (coordinateTangent r s v)‖ ≤ 256 * A
  calc
    _ ≤ ∑ r : Fin 8, ‖∑ s : Fin 8,
        fderiv ℝ (V189.compositeEscapeRotationCoefficient b i j ε r s) v
          (coordinateTangent r s v)‖ := norm_sum_le _ _
    _ ≤ ∑ r : Fin 8, ∑ s : Fin 8,
        ‖fderiv ℝ (V189.compositeEscapeRotationCoefficient b i j ε r s) v
          (coordinateTangent r s v)‖ := Finset.sum_le_sum (fun r _ => norm_sum_le _ _)
    _ ≤ ∑ _r : Fin 8, ∑ _s : Fin 8, 4 * A :=
      Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun s _ => hterm r s))
    _ = 256 * A := by norm_num; ring

/-- Integrate on the original probability sphere, using V191 integrability. -/
theorem compositeEscapeCost_le_of_pointwise (b i j : VecR) (ε B : ℝ)
    (h : ∀ y : ClockSphere, |V190.compositeEscapeDivergence b i j ε y.val| ≤ B) :
    V191.compositeEscapeCost b i j ε ≤ B := by
  unfold V191.compositeEscapeCost
  calc
    _ ≤ ∫ _y : ClockSphere, B ∂sphereMeasure :=
      integral_mono (V191.compositeEscapeDivergence_abs_integrable b i j ε)
        (integrable_const B) h
    _ = B := by simp

/-- One absolute positive constant precedes all positive shells, actual ordered
triples and all positive epsilon. No match or zero-stratum exclusion is used. -/
theorem actual_composite_uniform_escape_cost :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (m : ℕ), 1 ≤ m →
      ∀ (b : ShellIndex m) (i j : ShellIndex n) (ε : ℝ), 0 < ε →
      V191.compositeEscapeCost (physicalVec b.1) (physicalVec i.1)
        (physicalVec j.1) ε ≤ K / ε ^ 2 := by
  obtain ⟨K, hK, h⟩ := V196.actual_escape_uniform_bounds_sphere
  refine ⟨256 * K, by positivity, fun n hn m hm b i j ε hε => ?_⟩
  apply compositeEscapeCost_le_of_pointwise
  intro y
  obtain ⟨hE, hDE⟩ := h n hn m hm b i j ε hε y
  have hy : ‖y.val‖ ≤ 1 := le_of_eq
    (by simpa only [Metric.mem_sphere, dist_zero_right] using y.property)
  have hd := compositeEscapeDivergence_abs_le (physicalVec b.1)
    (physicalVec i.1) (physicalVec j.1) ε y.val (K / ε ^ 2)
    (by positivity) hy hE hDE
  convert hd using 1; ring

/-- The originally requested positive unit-interval endpoint. -/
theorem actual_composite_uniform_escape_cost_unit :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (m : ℕ), 1 ≤ m →
      ∀ (b : ShellIndex m) (i j : ShellIndex n) (ε : ℝ), 0 < ε → ε ≤ 1 →
      V191.compositeEscapeCost (physicalVec b.1) (physicalVec i.1)
        (physicalVec j.1) ε ≤ K / ε ^ 2 := by
  obtain ⟨K, hK, h⟩ := actual_composite_uniform_escape_cost
  exact ⟨K, hK, fun n hn m hm b i j ε hε _ => h n hn m hm b i j ε hε⟩

end DesertOctavian.V197

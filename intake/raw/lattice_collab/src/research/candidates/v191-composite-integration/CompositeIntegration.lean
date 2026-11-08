import CompositeRotationDivergence

/-! Integration on the original sphere of the actual ordered composite
divergence, with its independently defined finite derivative cost. No uniform
cost estimate, optimization, shell sum, height transfer or RH result. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ContDiff
namespace DesertOctavian.V191

/-- The localized actual phase is smooth through profile zeros. -/
theorem localizedCompositeOscillation_integrable (b i j : VecR)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    Integrable (fun y : ClockSphere =>
      V187.localizedCompositeOscillation b i j ε t y.val) sphereMeasure :=
  sphere_continuous_integrable
    ((V187.localizedCompositeOscillation_contDiff b i j ε hε t).continuous.comp
      continuous_subtype_val)

/-- Integrability comes from S - I*t*localized, including profile zeros;
it does not assume that the unweighted total-log phase is globally smooth. -/
theorem compositeEscape_weighted_integrable (b i j : VecR)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    Integrable (fun y : ClockSphere =>
      Complex.exp (Complex.I * ((t * V179.physicalCompositePhase b i j (unweigh y.val) : ℝ) : ℂ)) *
        (V190.compositeEscapeDivergence b i j ε y.val : ℂ)) sphereMeasure := by
  have hf (r s : Fin 8) : ContDiff ℝ 1 (V189.compositeEscapeOscillation b i j ε t r s) :=
    (V189.compositeEscapeOscillation_contDiff b i j ε hε t r s).of_le (by simp)
  have hi (r s : Fin 8) : Integrable
      (fun y : ClockSphere => tangentDeriv r s
        (V189.compositeEscapeOscillation b i j ε t r s) y.val) sphereMeasure :=
    sphere_continuous_integrable
      ((continuous_tangentDeriv r s (hf r s)).comp continuous_subtype_val)
  have hS := integrable_finset_sum Finset.univ (fun r _ =>
    integrable_finset_sum Finset.univ (fun s _ => hi r s))
  have hB := (localizedCompositeOscillation_integrable b i j ε hε t).const_mul
    (Complex.I * (t : ℂ))
  exact (hS.sub hB).congr (Filter.Eventually.of_forall fun y => by
    change (∑ r : Fin 8, ∑ s : Fin 8,
      tangentDeriv r s (V189.compositeEscapeOscillation b i j ε t r s) y.val) -
      Complex.I * (t : ℂ) * V187.localizedCompositeOscillation b i j ε t y.val = _
    rw [V190.compositeEscape_divergence_identity b i j ε hε t y]
    ring)

/-- Every ordered rotation pair, including the diagonal, integrates to zero.
The result holds for arbitrary real parameters and every real t. -/
theorem compositeEscape_integral_identity (b i j : VecR)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    (∫ y : ClockSphere,
      Complex.exp (Complex.I * ((t * V179.physicalCompositePhase b i j (unweigh y.val) : ℝ) : ℂ)) *
        (V190.compositeEscapeDivergence b i j ε y.val : ℂ) ∂sphereMeasure) +
      Complex.I * (t : ℂ) * (∫ y : ClockSphere,
        V187.localizedCompositeOscillation b i j ε t y.val ∂sphereMeasure) = 0 := by
  let S : ClockSphere → ℂ := fun y => ∑ r : Fin 8, ∑ s : Fin 8,
    tangentDeriv r s (V189.compositeEscapeOscillation b i j ε t r s) y.val
  let B : ClockSphere → ℂ := fun y => Complex.I * (t : ℂ) *
    V187.localizedCompositeOscillation b i j ε t y.val
  let D : ClockSphere → ℂ := fun y =>
    Complex.exp (Complex.I * ((t * V179.physicalCompositePhase b i j (unweigh y.val) : ℝ) : ℂ)) *
      (V190.compositeEscapeDivergence b i j ε y.val : ℂ)
  have hf (r s : Fin 8) : ContDiff ℝ 1 (V189.compositeEscapeOscillation b i j ε t r s) :=
    (V189.compositeEscapeOscillation_contDiff b i j ε hε t r s).of_le (by simp)
  have hi (r s : Fin 8) : Integrable
      (fun y : ClockSphere => tangentDeriv r s
        (V189.compositeEscapeOscillation b i j ε t r s) y.val) sphereMeasure :=
    sphere_continuous_integrable
      ((continuous_tangentDeriv r s (hf r s)).comp continuous_subtype_val)
  have hB : Integrable B sphereMeasure :=
    (localizedCompositeOscillation_integrable b i j ε hε t).const_mul _
  have hD : Integrable D sphereMeasure := compositeEscape_weighted_integrable b i j ε hε t
  have heq (y : ClockSphere) : S y = D y + B y :=
    V190.compositeEscape_divergence_identity b i j ε hε t y
  have hIz : (∫ y, S y ∂sphereMeasure) = 0 := by
    dsimp only [S]
    rw [integral_finset_sum _ (fun r _ => integrable_finset_sum _ (fun s _ => hi r s))]
    simp_rw [integral_finset_sum _ (fun s _ => hi _ s)]
    simp only [integral_tangentDeriv_eq_zero _ _ (hf _ _), Finset.sum_const_zero]
  have hI : (∫ y, D y ∂sphereMeasure) + (∫ y, B y ∂sphereMeasure) = 0 := by
    rw [← integral_add hD hB]
    calc
      _ = ∫ y, S y ∂sphereMeasure :=
        integral_congr_ae (Filter.Eventually.of_forall fun y => (heq y).symm)
      _ = 0 := hIz
  simpa only [B, D, integral_const_mul] using hI

/-- Exact original-sphere identity: physical k/12, both b appearances,
both inverse norms and literal return-after-outer order are unchanged. -/
theorem localizedCompositeCorrelation_integration_identity (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    Complex.I * (t : ℂ) * V187.localizedCompositeCorrelation n hn m hm b i j ε t =
      -(∫ y : ClockSphere,
        Complex.exp (Complex.I * ((t * V179.compositePhase n hn m hm b i j y : ℝ) : ℂ)) *
          (V190.compositeEscapeDivergence (physicalVec b.1) (physicalVec i.1)
            (physicalVec j.1) ε y.val : ℂ) ∂sphereMeasure) := by
  have h := eq_neg_of_add_eq_zero_right (compositeEscape_integral_identity
    (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε hε t)
  simpa only [V187.localizedCompositeCorrelation_eq_ambient_integral,
    V179.compositePhase_eq_physical] using h

/-- Independent finite derivative cost on the same original sphere measure. -/
def compositeEscapeCost (b i j : VecR) (ε : ℝ) : ℝ :=
  ∫ y : ClockSphere, |V190.compositeEscapeDivergence b i j ε y.val| ∂sphereMeasure

theorem compositeEscapeDivergence_abs_integrable (b i j : VecR) (ε : ℝ) :
    Integrable (fun y : ClockSphere => |V190.compositeEscapeDivergence b i j ε y.val|)
      sphereMeasure :=
  (((V190.compositeEscapeDivergence_continuous b i j ε).comp continuous_subtype_val).abs).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem compositeEscapeCost_nonneg (b i j : VecR) (ε : ℝ) :
    0 ≤ compositeEscapeCost b i j ε :=
  integral_nonneg (fun _ => abs_nonneg _)

/-- The product form retains t=0 and every ordered actual triple. -/
theorem localizedCompositeCorrelation_norm_mul_height (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    |t| * ‖V187.localizedCompositeCorrelation n hn m hm b i j ε t‖ ≤
      compositeEscapeCost (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε := by
  have heq := congrArg norm
    (localizedCompositeCorrelation_integration_identity n hn m hm b i j ε hε t)
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg] at heq
  rw [heq]
  calc
    _ ≤ ∫ y : ClockSphere, ‖Complex.exp
          (Complex.I * ((t * V179.compositePhase n hn m hm b i j y : ℝ) : ℂ)) *
            (V190.compositeEscapeDivergence (physicalVec b.1) (physicalVec i.1)
              (physicalVec j.1) ε y.val : ℂ)‖ ∂sphereMeasure := norm_integral_le_integral_norm _
    _ = compositeEscapeCost (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε := by
      unfold compositeEscapeCost
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        simp [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]

/-- All triples, with nonzero time required only for division. -/
theorem outerCorrelation_bound_by_escapeCost (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) (ht : t ≠ 0) :
    ‖V177.outerCorrelation n hn m hm b i j t‖ ≤
      sphereMeasure.real {y : ClockSphere | ‖V181.compositeCrossGradientVector
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y.val‖ ≤ 2 * ε} +
      compositeEscapeCost (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε / |t| := by
  have hloc := localizedCompositeCorrelation_norm_mul_height n hn m hm b i j ε hε t
  have hdiv : ‖V187.localizedCompositeCorrelation n hn m hm b i j ε t‖ ≤
      compositeEscapeCost (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε / |t| :=
    (le_div_iff₀ (abs_pos.mpr ht)).mpr (by simpa only [mul_comm] using hloc)
  calc
    ‖V177.outerCorrelation n hn m hm b i j t‖ ≤
        ‖V177.outerCorrelation n hn m hm b i j t -
          V187.localizedCompositeCorrelation n hn m hm b i j ε t‖ +
        ‖V187.localizedCompositeCorrelation n hn m hm b i j ε t‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add (V187.outerCorrelation_localization_error n hn m hm b i j ε hε t) hdiv

/-- One absolute localization constant; the finite derivative cost is still
unbounded uniformly in parameters, shells or epsilon by this result. -/
theorem actual_outerCorrelation_bound_by_escapeCost :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m),
      ∀ (b : ShellIndex m) (i j : ShellIndex n),
      ¬ V158.outerProfileMatch n hn m hm b i j →
      ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, t ≠ 0 →
        ‖V177.outerCorrelation n hn m hm b i j t‖ ≤
          K * ((m : ℝ)^8 * (n : ℝ)^8 * (2 * ε)) ^ (1 / 3840 : ℝ) +
          compositeEscapeCost (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε / |t| := by
  obtain ⟨K, hK, herror⟩ := V187.outerCorrelation_localization_error_uniform
  refine ⟨K, hK, ?_⟩
  intro n hn m hm b i j hmatch ε hε t ht
  have hloc := localizedCompositeCorrelation_norm_mul_height n hn m hm b i j ε hε t
  have hdiv : ‖V187.localizedCompositeCorrelation n hn m hm b i j ε t‖ ≤
      compositeEscapeCost (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε / |t| :=
    (le_div_iff₀ (abs_pos.mpr ht)).mpr (by simpa only [mul_comm] using hloc)
  calc
    ‖V177.outerCorrelation n hn m hm b i j t‖ ≤
        ‖V177.outerCorrelation n hn m hm b i j t -
          V187.localizedCompositeCorrelation n hn m hm b i j ε t‖ +
        ‖V187.localizedCompositeCorrelation n hn m hm b i j ε t‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add (herror n hn m hm b i j hmatch ε hε t) hdiv

end DesertOctavian.V191

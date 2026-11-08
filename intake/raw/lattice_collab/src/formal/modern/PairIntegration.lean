import EscapeOscillation
import RotationFrame
import PairLocalization

namespace DesertOctavian
open MeasureTheory
open scoped BigOperators

theorem escapeCoefficient_phase (n : ℕ) (k l : VecZ) (ε : ℝ) (hε : 0 < ε)
    (y : ClockSphere) (hk : euclideanClockProfile n k y.val ≠ 0)
    (hl : euclideanClockProfile n l y.val ≠ 0) :
    (∑ i : Fin 8, ∑ j : Fin 8, escapeRotationCoefficient n k l ε i j y.val *
      clockPairPhaseDifferential n k l y.val (coordinateTangent i j y.val)) =
        clockPhaseCutoff n k l ε y.val := by
  have h := congrArg (clockPairPhaseDifferential n k l y.val)
    (coordinateTangent_frame_sphere y (clockPhaseEscape n k l ε y.val)
      (clockPhaseEscape_inner_radial n k l ε y.val))
  simp only [map_sum, map_smul, smul_eq_mul] at h
  simp only [escapeRotationCoefficient, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [h, clockPairPhaseDifferential_escape n k l ε hε y.val hk hl]
  ring

/-- Divergence written through the exact finite coordinate-rotation frame. -/
noncomputable def escapeDivergence (n : ℕ) (k l : VecZ) (ε : ℝ)
    (v : ClockEuclidean) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8,
    fderiv ℝ (escapeRotationCoefficient n k l ε i j) v (coordinateTangent i j v)

theorem escapeDivergence_continuous (n : ℕ) (k l : VecZ) (ε : ℝ) :
    Continuous (escapeDivergence n k l ε) := by
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  exact ((escapeRotationCoefficient_contDiff n k l ε i j).continuous_fderiv (by norm_num)).clm_apply
    (contDiff_coordinateTangent i j).continuous

theorem escape_divergence_identity {n : ℕ} (hn : 1 ≤ n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) (y : ClockSphere) :
    (∑ i : Fin 8, ∑ j : Fin 8,
      tangentDeriv i j (escapeOscillation n k l ε t i j) y.val) =
      Complex.exp (Complex.I * ((t * clockPairPhase n k l y.val : ℝ) : ℂ)) *
        (escapeDivergence n k l ε y.val : ℂ) +
      Complex.I * (t:ℂ) * localizedPairOscillation n k l ε t y.val := by
  by_cases hz : euclideanClockProfile n k y.val = 0 ∨ euclideanClockProfile n l y.val = 0
  · have hF := clockCrossGradient_zero_of_profile_zero hn hk hl y.val hz
    have hχ := clockPhaseCutoff_zero n k l ε hε y.val (by simpa [hF] using hε.le)
    simp only [tangentDeriv,
      escapeOscillation_fderiv_zero_of_profile_zero hn hk hl ε hε t _ _ y.val hz,
      ContinuousLinearMap.zero_apply, Finset.sum_const_zero, escapeDivergence,
      escapeRotationCoefficient_fderiv_zero_of_profile_zero hn hk hl ε hε _ _ y.val hz,
      Complex.ofReal_zero, mul_zero, localizedPairOscillation, hχ, zero_mul, add_zero]
  · push_neg at hz
    simp only [tangentDeriv, escapeOscillation_fderiv n k l ε t _ _ y.val _ hz.1 hz.2,
      mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hphase := escapeCoefficient_phase n k l ε hε y hz.1 hz.2
    have hc : (∑ i : Fin 8, ∑ j : Fin 8,
        (escapeRotationCoefficient n k l ε i j y.val : ℂ) *
        (clockPairPhaseDifferential n k l y.val (coordinateTangent i j y.val) : ℂ)) =
          (clockPhaseCutoff n k l ε y.val : ℂ) := by exact_mod_cast hphase
    simp only [escapeDivergence, Complex.ofReal_sum, localizedPairOscillation]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hc]
    ring

theorem localizedPairOverlap_integration_identity {n : ℕ} (hn : 1 ≤ n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    Complex.I * (t:ℂ) * localizedPairOverlap n k l ε t =
      -(∫ y : ClockSphere,
        Complex.exp (Complex.I * ((t * clockPairPhase n k l y.val : ℝ) : ℂ)) *
          (escapeDivergence n k l ε y.val : ℂ) ∂sphereMeasure) := by
  let S : ClockSphere → ℂ := fun y => ∑ i : Fin 8, ∑ j : Fin 8,
    tangentDeriv i j (escapeOscillation n k l ε t i j) y.val
  let B : ClockSphere → ℂ := fun y => Complex.I * (t:ℂ) *
    localizedPairOscillation n k l ε t y.val
  let D : ClockSphere → ℂ := fun y =>
    Complex.exp (Complex.I * ((t * clockPairPhase n k l y.val : ℝ) : ℂ)) *
      (escapeDivergence n k l ε y.val : ℂ)
  have hf (i j : Fin 8) : ContDiff ℝ 1 (escapeOscillation n k l ε t i j) :=
    (escapeOscillation_contDiff hn hk hl ε hε t i j).of_le (by simp)
  have hi (i j : Fin 8) : Integrable
      (fun y : ClockSphere => tangentDeriv i j (escapeOscillation n k l ε t i j) y.val)
      sphereMeasure := sphere_continuous_integrable
        ((continuous_tangentDeriv i j (hf i j)).comp continuous_subtype_val)
  have hS : Integrable S sphereMeasure :=
    integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))
  have hB : Integrable B sphereMeasure :=
    (sphere_continuous_integrable
      ((localizedPairOscillation_contDiff hn hk hl ε hε t).continuous.comp continuous_subtype_val)).const_mul _
  have heq (y : ClockSphere) : S y = D y+B y :=
    escape_divergence_identity hn hk hl ε hε t y
  have hD : Integrable D sphereMeasure := (hS.sub hB).congr
    (Filter.Eventually.of_forall fun y => by
      change S y-B y = D y
      rw [heq]
      ring)
  have hIz : (∫ y, S y ∂sphereMeasure) = 0 := by
    dsimp only [S]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
    simp_rw [integral_finset_sum _ (fun j _ => hi _ j)]
    simp only [integral_tangentDeriv_eq_zero _ _ (hf _ _), Finset.sum_const_zero]
  have hI : (∫ y, D y ∂sphereMeasure) + (∫ y, B y ∂sphereMeasure) = 0 := by
    rw [← integral_add hD hB]
    calc
      _ = ∫ y, S y ∂sphereMeasure := integral_congr_ae (Filter.Eventually.of_forall fun y => (heq y).symm)
      _ = 0 := hIz
  have hneg := eq_neg_of_add_eq_zero_right hI
  simpa only [B, D, integral_const_mul, localizedPairOverlap] using hneg

/-- Exact, finite, nonnegative derivative cost. No uniform shell/epsilon estimate
is built into this definition. -/
noncomputable def escapeCost (n : ℕ) (k l : VecZ) (ε : ℝ) : ℝ :=
  ∫ y : ClockSphere, |escapeDivergence n k l ε y.val| ∂sphereMeasure

theorem escapeDivergence_abs_integrable (n : ℕ) (k l : VecZ) (ε : ℝ) :
    Integrable (fun y : ClockSphere => |escapeDivergence n k l ε y.val|) sphereMeasure :=
  (((escapeDivergence_continuous n k l ε).comp continuous_subtype_val).abs).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem escapeCost_nonneg (n : ℕ) (k l : VecZ) (ε : ℝ) : 0 ≤ escapeCost n k l ε :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem localizedPairOverlap_norm_mul_height {n : ℕ} (hn : 1 ≤ n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    |t| * ‖localizedPairOverlap n k l ε t‖ ≤ escapeCost n k l ε := by
  have heq := congrArg norm (localizedPairOverlap_integration_identity hn hk hl ε hε t)
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg] at heq
  rw [heq]
  calc
    _ ≤ ∫ y : ClockSphere, ‖Complex.exp
          (Complex.I * ((t * clockPairPhase n k l y.val : ℝ) : ℂ)) *
            (escapeDivergence n k l ε y.val : ℂ)‖ ∂sphereMeasure := norm_integral_le_integral_norm _
    _ = escapeCost n k l ε := by
      unfold escapeCost
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        simp [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]

/-- An actual-object pair-overlap bound with the only remaining analytic cost
shown explicitly. A bound on escapeCost uniform in shells and epsilon is open. -/
theorem actual_pairOverlap_bound_by_escapeCost :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 1 ≤ n) (k l : ShellIndex n),
      ¬ clockCollision k.val l.val → ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, t ≠ 0 →
      ‖pairOverlap n hn t k l‖ ≤
        C * ((n:ℝ)^8 * (2*ε))^(1/3840:ℝ) + escapeCost n k.val l.val ε / |t| := by
  obtain ⟨C,hC,herror⟩ := pairOverlap_localization_error_uniform
  refine ⟨C,hC,?_⟩
  intro n hn k l hkl ε hε t ht
  have hloc := localizedPairOverlap_norm_mul_height hn k.property l.property ε hε t
  have hdiv : ‖localizedPairOverlap n k.val l.val ε t‖ ≤ escapeCost n k.val l.val ε / |t| :=
    (le_div_iff₀ (abs_pos.mpr ht)).mpr (by simpa only [mul_comm] using hloc)
  calc
    ‖pairOverlap n hn t k l‖ ≤
        ‖pairOverlap n hn t k l - localizedPairOverlap n k.val l.val ε t‖ +
          ‖localizedPairOverlap n k.val l.val ε t‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add (herror n hn k l hkl ε hε t) hdiv

end DesertOctavian

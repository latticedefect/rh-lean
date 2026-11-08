import NaturalReturn
import SphereCollisions
import ShellGrowth

namespace DesertOctavian
open MeasureTheory
open scoped BigOperators

noncomputable local instance : DecidableRel clockCollision := fun _ _ => Classical.propDecidable _

noncomputable def pairOverlap (n : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (i j : ShellIndex n) : ℂ :=
  ∫ y, (starRingEnd ℂ) (sphereClock t (sphereRotation (shellRotation n hn i) y)) *
    sphereClock t (sphereRotation (shellRotation n hn j) y) ∂sphereMeasure

theorem pairOverlap_integrable (n : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (i j : ShellIndex n) :
    Integrable (fun y =>
      (starRingEnd ℂ) (sphereClock t (sphereRotation (shellRotation n hn i) y)) *
      sphereClock t (sphereRotation (shellRotation n hn j) y)) sphereMeasure :=
  rotation_pair_integrable (shellRotation n hn) (sphereClock_measurable t)
    (fun y => by simp) i j

theorem shellAmplitude_eq_pairSum (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (shellAmplitude n hn t : ℂ) = ((shell n).card : ℂ)⁻¹ *
      ∑ i : ShellIndex n, ∑ j : ShellIndex n, pairOverlap n hn t i j := by
  unfold shellAmplitude
  rw [rotationAmplitude_eq_integral,
    integral_rotationSum_square _ (sphereClock_measurable t) (fun y => by simp)]
  simp only [Fintype.card_coe, pairOverlap]

theorem pairOverlap_eq_one_of_collision (n : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (i j : ShellIndex n) (hij : clockCollision i.1 j.1) :
    pairOverlap n hn t i j = 1 := by
  have hprofiles := (clockCollision_iff_sphereProfiles hn i.2 j.2).mp hij
  have hc (y : ClockSphere) :
      sphereClock t (sphereRotation (shellRotation n hn i) y) =
      sphereClock t (sphereRotation (shellRotation n hn j) y) := by
    unfold sphereClock phaseClock
    rw [show sphereFieldNorm (sphereRotation (shellRotation n hn i) y) =
      sphereFieldNorm (sphereRotation (shellRotation n hn j) y) from congrFun hprofiles y]
  unfold pairOverlap
  have hi (y : ClockSphere) :
      (starRingEnd ℂ) (sphereClock t (sphereRotation (shellRotation n hn i) y)) *
      sphereClock t (sphereRotation (shellRotation n hn j) y) = 1 := by
    rw [hc y, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, sphereClock_norm]
    norm_num
  simp_rw [hi]
  simp

theorem collision_indicator_count (n : ℕ) :
    (∑ i : ShellIndex n, ∑ j : ShellIndex n,
      if clockCollision i.1 j.1 then (1 : ℕ) else 0) =
      (DesertCollisionCounting.matchingPairs (shell n) clockCollision).card := by
  classical
  calc
    _ = ∑ k ∈ shell n, ∑ j : ShellIndex n,
        if clockCollision k j.1 then (1:ℕ) else 0 :=
      (Finset.sum_subtype (p := fun k : VecZ => k ∈ shell n) (shell n)
        (fun _ => Iff.rfl) (fun k => ∑ j : ShellIndex n,
          if clockCollision k j.1 then (1:ℕ) else 0)).symm
    _ = ∑ k ∈ shell n, ∑ l ∈ shell n,
        if clockCollision k l then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      exact (Finset.sum_subtype (p := fun l : VecZ => l ∈ shell n) (shell n)
        (fun _ => Iff.rfl) (fun l => if clockCollision k l then (1:ℕ) else 0)).symm
    _ = _ := by
      simp only [DesertCollisionCounting.matchingPairs, Finset.card_filter, Finset.sum_product]

noncomputable def offCollisionOverlap (n : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (i j : ShellIndex n) : ℂ := by
  classical
  exact if clockCollision i.1 j.1 then 0 else pairOverlap n hn t i j

/-- Exact remaining oscillatory error for the actual complete shell. -/
theorem shellAmplitude_sub_collision_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ((shellAmplitude n hn t-collisionNormalization n : ℝ) : ℂ) =
      ((shell n).card : ℂ)⁻¹ *
        ∑ i : ShellIndex n, ∑ j : ShellIndex n, offCollisionOverlap n hn t i j := by
  classical
  have hpoint (i j : ShellIndex n) :
      pairOverlap n hn t i j =
        (if clockCollision i.1 j.1 then (1:ℂ) else 0) + offCollisionOverlap n hn t i j := by
    by_cases h : clockCollision i.1 j.1
    · simp only [offCollisionOverlap, if_pos h, add_zero,
        pairOverlap_eq_one_of_collision n hn t i j h]
    · simp only [offCollisionOverlap, if_neg h, zero_add]
  have hcount : (∑ i : ShellIndex n, ∑ j : ShellIndex n,
      if clockCollision i.1 j.1 then (1 : ℂ) else 0) =
      ((DesertCollisionCounting.matchingPairs (shell n) clockCollision).card : ℂ) := by
    exact_mod_cast collision_indicator_count n
  rw [Complex.ofReal_sub, shellAmplitude_eq_pairSum]
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [hcount]
  unfold collisionNormalization
  push_cast
  ring

/-- Summation step only: a bound on the actual distinct-pair integrals remains an explicit input. -/
theorem shellAmplitude_error_of_pair_bound (n : ℕ) (hn : 1 ≤ n) (t E : ℝ)
    (hE : 0 ≤ E)
    (hpair : ∀ i j : ShellIndex n, ¬ clockCollision i.1 j.1 →
      ‖pairOverlap n hn t i j‖ ≤ E) :
    |shellAmplitude n hn t-collisionNormalization n| ≤ ((shell n).card : ℝ)*E := by
  have hc : (0:ℝ) < (shell n).card := by exact_mod_cast shell_card_pos n
  have ho (i j : ShellIndex n) : ‖offCollisionOverlap n hn t i j‖ ≤ E := by
    classical
    unfold offCollisionOverlap
    split_ifs with h
    · simpa only [norm_zero] using hE
    · exact hpair i j h
  have hs : ‖∑ i : ShellIndex n, ∑ j : ShellIndex n, offCollisionOverlap n hn t i j‖ ≤
      ((shell n).card : ℝ)*((shell n).card : ℝ)*E := by
    calc
      _ ≤ ∑ i : ShellIndex n, ‖∑ j : ShellIndex n, offCollisionOverlap n hn t i j‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i : ShellIndex n, ∑ j : ShellIndex n, ‖offCollisionOverlap n hn t i j‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ ∑ _i : ShellIndex n, ∑ _j : ShellIndex n, E :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ho i j
      _ = _ := by simp [mul_assoc]
  calc
    _ = ‖((shellAmplitude n hn t-collisionNormalization n : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖((shell n).card : ℂ)⁻¹ *
        ∑ i : ShellIndex n, ∑ j : ShellIndex n, offCollisionOverlap n hn t i j‖ :=
      congrArg norm (shellAmplitude_sub_collision_eq n hn t)
    _ = ((shell n).card : ℝ)⁻¹ *
        ‖∑ i : ShellIndex n, ∑ j : ShellIndex n, offCollisionOverlap n hn t i j‖ := by simp
    _ ≤ ((shell n).card : ℝ)⁻¹ * (((shell n).card : ℝ)*((shell n).card : ℝ)*E) :=
      mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hc.le)
    _ = ((shell n).card : ℝ)*E := by field_simp

theorem shellAmplitude_error_quartic_of_pair_bound (n : ℕ) (hn : 1 ≤ n) (t E : ℝ)
    (hE : 0 ≤ E)
    (hpair : ∀ i j : ShellIndex n, ¬ clockCollision i.1 j.1 →
      ‖pairOverlap n hn t i j‖ ≤ E) :
    |shellAmplitude n hn t-collisionNormalization n| ≤ 25^8*(n : ℝ)^4*E := by
  have hcard : ((shell n).card : ℝ) ≤ 25^8*(n : ℝ)^4 := by
    exact_mod_cast shell_card_quartic_bound hn
  exact (shellAmplitude_error_of_pair_bound n hn t E hE hpair).trans
    (mul_le_mul_of_nonneg_right hcard hE)

end DesertOctavian

#print axioms DesertOctavian.pairOverlap_eq_one_of_collision
#print axioms DesertOctavian.shellAmplitude_sub_collision_eq
#print axioms DesertOctavian.shellAmplitude_error_quartic_of_pair_bound

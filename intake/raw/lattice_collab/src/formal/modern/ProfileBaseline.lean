import SignedCoefficient
import OscillatoryPairs

/-! The exact profile-preserving baseline and its complementary residual for
the complete signed history source. Profile preservation is an all-sphere
condition on the actual outer homeomorphism, not equality with the identity. -/
noncomputable section
namespace DesertOctavian.V159
open V158
open scoped BigOperators
open Classical

/-- I_m(b): the actual outer map preserves the full profile at every input. -/
def preservingProfile (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) : Prop :=
  ∀ y : ClockSphere, sphereFieldNorm (outerMap m hm b y) = sphereFieldNorm y

/-- Invariance of the inverse follows from the actual homeomorphism inverse. -/
theorem preservingProfile_inverse (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m)
    (hb : preservingProfile m hm b) (y : ClockSphere) :
    sphereFieldNorm ((outerMap m hm b).symm y) = sphereFieldNorm y := by
  have h := hb ((outerMap m hm b).symm y)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

/-- Under profile preservation, the literal ordered lookup is the original
collision relation with the conjugate of the first return factor. -/
theorem outerProfileMatch_iff_collision (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m)
    (hb : preservingProfile m hm b) (i j : ShellIndex n) :
    outerProfileMatch n hn m hm b i j ↔
      clockCollision j.1 (shellConjEquiv n i).1 := by
  rw [outerProfileMatch_lookup]
  simp only [preservingProfile_inverse m hm b hb]
  rw [clockCollision_iff_sphereProfiles hn j.2 (shellConjEquiv n i).2]
  exact ⟨fun h => funext h, fun h => congrFun h⟩

/-- The complete ordered collision indicator sum has the original r_n L_n
normalization. This reuses the existing matching-pair cardinality theorem. -/
theorem collision_sum_eq_normalization (n : ℕ) :
    (∑ i : ShellIndex n, ∑ j : ShellIndex n,
      if clockCollision i.1 j.1 then (1 : ℝ) else 0) =
      shellCard n * collisionNormalization n := by
  have hcount : (∑ i : ShellIndex n, ∑ j : ShellIndex n,
      if clockCollision i.1 j.1 then (1 : ℝ) else 0) =
      ((DesertCollisionCounting.matchingPairs (shell n) clockCollision).card : ℝ) := by
    exact_mod_cast collision_indicator_count n
  rw [hcount]
  have hr : ((shell n).card : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (shell_card_pos n))
  unfold shellCard collisionNormalization
  rw [Fintype.card_coe]
  field_simp

/-- Every preserving outer contributes exactly the original full collision
count, for every positive return shell and every positive outer shell. -/
theorem outerCount_of_preservingProfile (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m)
    (hb : preservingProfile m hm b) :
    outerCount n hn m hm b = shellCard n * collisionNormalization n := by
  unfold outerCount
  simp only [outerProfileMatch_iff_collision n hn m hm b hb]
  calc
    (∑ i : ShellIndex n, ∑ j : ShellIndex n,
        if clockCollision j.1 (shellConjEquiv n i).1 then (1 : ℝ) else 0) =
        ∑ i : ShellIndex n, ∑ j : ShellIndex n,
          if clockCollision j.1 i.1 then (1 : ℝ) else 0 :=
      Equiv.sum_comp (shellConjEquiv n) (fun i : ShellIndex n =>
        ∑ j : ShellIndex n, if clockCollision j.1 i.1 then (1 : ℝ) else 0)
    _ = ∑ i : ShellIndex n, ∑ j : ShellIndex n,
          if clockCollision i.1 j.1 then (1 : ℝ) else 0 := Finset.sum_comm
    _ = shellCard n * collisionNormalization n := collision_sum_eq_normalization n

/-- Exact shell-three minus shell-two preserving-profile indicator averages.
No numerical value, nonzero premise or sign is imposed on this constant. -/
def c_id : ℝ :=
  (1 / shellCard 3) *
      (∑ b : ShellIndex 3, if preservingProfile 3 (by omega) b then 1 else 0) -
  (1 / shellCard 2) *
      (∑ b : ShellIndex 2, if preservingProfile 2 (by omega) b then 1 else 0)

/-- Complementary outer counts, with exactly the original single inverse r_n
and the original L_n. Both source signs and all ordered counts remain. -/
def e_n (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  (shellCard n * collisionNormalization n)⁻¹ *
    ((1 / shellCard 3) * (∑ b : ShellIndex 3,
        if ¬ preservingProfile 3 (by omega) b then outerCount n hn 3 (by omega) b else 0) -
     (1 / shellCard 2) * (∑ b : ShellIndex 2,
        if ¬ preservingProfile 2 (by omega) b then outerCount n hn 2 (by omega) b else 0))

/-- Split each actual outer count without changing its multiplicity. -/
theorem outerCount_split (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) :
    outerCount n hn m hm b =
      (shellCard n * collisionNormalization n) *
        (if preservingProfile m hm b then 1 else 0) +
      (if ¬ preservingProfile m hm b then outerCount n hn m hm b else 0) := by
  by_cases hb : preservingProfile m hm b
  · simp only [hb, if_pos, not_true_eq_false, if_false, mul_one, add_zero]
    exact outerCount_of_preservingProfile n hn m hm b hb
  · simp only [hb, if_false, not_false_eq_true, if_true, mul_zero, zero_add]

/-- Complete outer-shell split into preserving indicators and complementary
counts; no shell representatives or lookup keys replace the actual indices. -/
theorem outerCount_sum_split (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m) :
    (∑ b : ShellIndex m, outerCount n hn m hm b) =
      (shellCard n * collisionNormalization n) *
        (∑ b : ShellIndex m, if preservingProfile m hm b then 1 else 0) +
      ∑ b : ShellIndex m,
        if ¬ preservingProfile m hm b then outerCount n hn m hm b else 0 := by
  calc
    _ = ∑ b : ShellIndex m,
        ((shellCard n * collisionNormalization n) *
          (if preservingProfile m hm b then 1 else 0) +
        (if ¬ preservingProfile m hm b then outerCount n hn m hm b else 0)) :=
      Finset.sum_congr rfl (fun b _ => outerCount_split n hn m hm b)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem normalize_baseline_split (D s₃ s₂ I₃ I₂ E₃ E₂ : ℝ) (hD : D ≠ 0) :
    D⁻¹ * (s₃ * (D * I₃ + E₃) - s₂ * (D * I₂ + E₂)) =
      s₃ * I₃ - s₂ * I₂ + D⁻¹ * (s₃ * E₃ - s₂ * E₂) := by
  field_simp
  ring

/-- The complete signed history coefficient is exactly the preserving-profile
baseline plus the residual, for every positive return shell. -/
theorem signedHistoryCoefficient_eq_baseline_add_residual (n : ℕ) (hn : 1 ≤ n) :
    signedHistoryCoefficient n hn = c_id + e_n n hn := by
  have hs := congrArg₂
    (fun P M : ℝ => (shellCard n * collisionNormalization n)⁻¹ *
      ((1 / shellCard 3) * P - (1 / shellCard 2) * M))
    (outerCount_sum_split n hn 3 (by omega))
    (outerCount_sum_split n hn 2 (by omega))
  exact (signedHistoryCoefficient_eq n hn).trans (hs.trans
    (normalize_baseline_split _ _ _ _ _ _ _
      (mul_ne_zero (ne_of_gt (shellCard_pos n))
        (ne_of_gt (collisionNormalization_pos hn)))))

end DesertOctavian.V159

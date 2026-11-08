import CircularBoundaryPairs

namespace DesertOctavian.V163
open V133

/-- A nonscalar represented unit operator has two independent Gram directions. -/
theorem unit_pair_gram_pos (u0 v0 : VecR)
    (_hu0 : normSq u0 = 1) (hv0 : normSq v0 = 1)
    (hns : ∀ c : ℝ, ¬ (∀ x, star v0 (star u0 x) = c • x)) :
    0 < gram2 v0 (octConj u0) := by
  by_contra hpos
  have hg : gram2 v0 (octConj u0) = 0 :=
    le_antisymm (le_of_not_gt hpos) (gram2_nonneg _ _)
  have hz : normSq v0 • octConj u0 -
      weightedInner v0 (octConj u0) • v0 = 0 := by
    apply (normSq_eq_zero_iff _).mp
    rw [two_vector_residual_norm, hg, mul_zero]
  have hp : octConj u0 = weightedInner v0 (octConj u0) • v0 := by
    simpa only [hv0, one_smul, sub_eq_zero] using hz
  have hu : u0 = weightedInner v0 (octConj u0) • octConj v0 := by
    calc
      u0 = octConj (octConj u0) := (octConj_involutive u0).symm
      _ = octConj (weightedInner v0 (octConj u0) • v0) := congrArg octConj hp
      _ = _ := by
        simpa only [zero_smul, add_zero] using
          V134.octConj_combination v0 v0 (weightedInner v0 (octConj u0)) 0
  apply hns (weightedInner v0 (octConj u0))
  intro x
  calc
    star v0 (star u0 x) =
        star v0 (star (weightedInner v0 (octConj u0) • octConj v0) x) :=
      congrArg (fun y => star v0 (star y x)) hu
    _ = _ := by
      rw [star_smul_left, star_smul_right, star_octConj_right, hv0, one_smul]

/-- Every competing real unit input has exactly this forced output and plane
condition. The output is arbitrary in the statement and the plane varies with
the represented base pair. -/
theorem represented_unit_pair_iff (u0 v0 : VecR)
    (hu0 : normSq u0 = 1) (hv0 : normSq v0 = 1)
    (hns : ∀ c : ℝ, ¬ (∀ x, star v0 (star u0 x) = c • x))
    (u v : VecR) (hu : normSq u = 1) :
    (∀ x, star v (star u x) = star v0 (star u0 x)) ↔
      v = star v0 (star u0 (octConj u)) ∧
      ∃ l k : ℝ, u = l • octConj v0 + k • u0 := by
  have hune : u ≠ 0 := by
    intro hz
    have hn : normSq u = 0 := (normSq_eq_zero_iff u).mpr hz
    rw [hu] at hn
    norm_num at hn
  simpa only [hu, inv_one, one_smul] using
    V144.scaled_product_pair_iff 1 v0 u0 u v (by norm_num)
      (unit_pair_gram_pos u0 v0 hu0 hv0 hns) hune

/-- For every real unit input, the forced output also has physical norm one. -/
theorem represented_forced_output_norm (u0 v0 u : VecR)
    (hu0 : normSq u0 = 1) (hv0 : normSq v0 = 1) (hu : normSq u = 1) :
    normSq (star v0 (star u0 (octConj u))) = 1 := by
  simp only [normSq_star, normSq_octConj, hu0, hv0, hu, one_mul]

end DesertOctavian.V163

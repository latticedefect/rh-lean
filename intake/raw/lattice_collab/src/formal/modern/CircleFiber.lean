import Mathlib

/-! Elementary line-circle fibers, including empty and tangent intersections.
The two-point containment is an algebraic statement on the entire real circle;
no finiteness hypothesis or geometric dimension assertion is used. -/
namespace DesertOctavian.V161

/-- The real unit-circle points satisfying one real linear equation. -/
def lineCircleFiber (α β c : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ^ 2 + z.2 ^ 2 = 1 ∧ α * z.1 + β * z.2 = c}

/-- The second intersection determined by a basepoint on the line and circle.
It equals the basepoint in the tangent case. -/
noncomputable def circleReflection (α β c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (2 * α * c / (α ^ 2 + β ^ 2) - z.1,
   2 * β * c / (α ^ 2 + β ^ 2) - z.2)

theorem lineCircle_denominator_pos {α β : ℝ} (hne : α ≠ 0 ∨ β ≠ 0) :
    0 < α ^ 2 + β ^ 2 := by
  rcases hne with hα | hβ
  · nlinarith [sq_pos_of_ne_zero hα, sq_nonneg β]
  · nlinarith [sq_pos_of_ne_zero hβ, sq_nonneg α]

/-- Every solution is the given basepoint or its reflection in the normal axis. -/
theorem lineCircle_eq_or_reflection {α β c : ℝ} (hne : α ≠ 0 ∨ β ≠ 0)
    {z z₀ : ℝ × ℝ} (hz : z ∈ lineCircleFiber α β c)
    (hz₀ : z₀ ∈ lineCircleFiber α β c) :
    z = z₀ ∨ z = circleReflection α β c z₀ := by
  rcases z with ⟨x, y⟩
  rcases z₀ with ⟨x₀, y₀⟩
  rcases hz with ⟨hcircle, hline⟩
  rcases hz₀ with ⟨hcircle₀, hline₀⟩
  dsimp at hcircle hline hcircle₀ hline₀
  have hden : α ^ 2 + β ^ 2 ≠ 0 := ne_of_gt (lineCircle_denominator_pos hne)
  have hcross : (β * x - α * y) ^ 2 = (β * x₀ - α * y₀) ^ 2 := by
    calc
      _ = (α ^ 2 + β ^ 2) * (x ^ 2 + y ^ 2) - (α * x + β * y) ^ 2 := by ring
      _ = (α ^ 2 + β ^ 2) * (x₀ ^ 2 + y₀ ^ 2) -
          (α * x₀ + β * y₀) ^ 2 := by rw [hcircle, hline, hcircle₀, hline₀]
      _ = _ := by ring
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hcross with hs | hs
  · left
    have hx : (α ^ 2 + β ^ 2) * (x - x₀) = 0 := by
      linear_combination α * hline - α * hline₀ + β * hs
    have hy : (α ^ 2 + β ^ 2) * (y - y₀) = 0 := by
      linear_combination β * hline - β * hline₀ - α * hs
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hden))
      (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hden))
  · right
    apply Prod.ext
    · change x = 2 * α * c / (α ^ 2 + β ^ 2) - x₀
      apply (eq_sub_iff_add_eq).2
      apply (eq_div_iff hden).2
      linear_combination α * hline + α * hline₀ + β * hs
    · change y = 2 * β * c / (α ^ 2 + β ^ 2) - y₀
      apply (eq_sub_iff_add_eq).2
      apply (eq_div_iff hden).2
      linear_combination β * hline + β * hline₀ - α * hs

/-- A nonempty line-circle fiber is contained in an explicitly given pair. -/
theorem lineCircleFiber_subset_pair {α β c : ℝ} (hne : α ≠ 0 ∨ β ≠ 0)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ lineCircleFiber α β c) :
    lineCircleFiber α β c ⊆ {z₀, circleReflection α β c z₀} := by
  intro z hz
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
    lineCircle_eq_or_reflection hne hz hz₀

/-- The extended cardinal bound includes finiteness, empty fibers and tangency. -/
theorem lineCircleFiber_encard_le_two {α β c : ℝ} (hne : α ≠ 0 ∨ β ≠ 0) :
    (lineCircleFiber α β c).encard ≤ 2 := by
  classical
  rcases (lineCircleFiber α β c).eq_empty_or_nonempty with hempty | ⟨z₀, hz₀⟩
  · simp [hempty]
  · apply (Set.encard_le_encard (lineCircleFiber_subset_pair hne hz₀)).trans
    simpa only [Set.encard_singleton, one_add_one_eq_two] using
      Set.encard_insert_le ({circleReflection α β c z₀} : Set (ℝ × ℝ)) z₀

theorem lineCircleFiber_finite {α β c : ℝ} (hne : α ≠ 0 ∨ β ≠ 0) :
    (lineCircleFiber α β c).Finite :=
  Set.finite_of_encard_le_coe (k := 2) (lineCircleFiber_encard_le_two hne)

/-- Pull back the circle bound through any map injective on the intended fiber. -/
theorem encard_le_two_of_injOn_lineCircleFiber {X : Type*} {s : Set X}
    {f : X → ℝ × ℝ} {α β c : ℝ} (hne : α ≠ 0 ∨ β ≠ 0)
    (hmap : Set.MapsTo f s (lineCircleFiber α β c)) (hinj : Set.InjOn f s) :
    s.encard ≤ 2 :=
  (Set.encard_le_encard_of_injOn hmap hinj).trans (lineCircleFiber_encard_le_two hne)

end DesertOctavian.V161

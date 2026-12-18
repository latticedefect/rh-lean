import Vendor.Whole.Dec14.CMCorners.CMCorners

/-!
# The vesica at the isotropic corner, Hartnoll–Yang's scale factors and the anharmonic group

The billiard's symmetry walls `|τ| = 1` and `Re τ = ½` meet at `e^{iπ/3}`; reflecting `|τ| = 1` in `Re τ = ½` gives
`|τ − 1| = 1`, and the two circles meet exactly at the roots of `m² − m + 1` (Turok's `x = 3`, `j = 0`). In Hartnoll–
Yang's variables `β₁ = sx/y`, `β₂ = s(1 − x)/y`, `β₃ = s(x(x − 1) + y²)/y` the walls are `β₁ = β₂` and `β₂ = β₃`, the
isotropic point `β₁ = β₂ = β₃` is `(½, √3/2)`, and the two wall reflections permute the three scale factors (`S₃`).
On Legendre's modulus the same `S₃` is the anharmonic group: it fixes Legendre's `j`, its fixed points are the roots of
`m² − m + 1` (`j = 0`), and `−1, ½, 2` is one orbit (`j = 1728`).
-/

namespace RH.Vesica

open Complex

/-! ## 1. The vesica -/

/-- **The vesica's two points are Turok's `x = 3` universe**: `|m| = 1` and `|m − 1| = 1` exactly at the roots of
`m² − m + 1`. -/
theorem vesica_iff (m : ℂ) : m ^ 2 - m + 1 = 0 ↔ normSq m = 1 ∧ normSq (m - 1) = 1 := by
  obtain ⟨x, y⟩ := m
  simp only [normSq_apply, Complex.ext_iff, sub_re, sub_im, one_re, one_im, pow_two, mul_re, mul_im,
    add_re, add_im, zero_re, zero_im]
  constructor
  · rintro ⟨h1, h2⟩
    have hy : y ≠ 0 := by
      intro hy
      subst hy
      nlinarith [sq_nonneg (x - 1 / 2)]
    have hx : x = 1 / 2 := by
      have : y * (2 * x - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hy
      · linarith
    subst hx
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    have hx : x = 1 / 2 := by nlinarith
    subst hx
    constructor <;> nlinarith

/-- The reflection in the wall `Re τ = ½`. -/
noncomputable def σHalf (τ : ℂ) : ℂ := 1 - (starRingEnd ℂ) τ

/-- The reflection in the wall `|τ| = 1`. -/
noncomputable def σUnit (τ : ℂ) : ℂ := 1 / (starRingEnd ℂ) τ

/-- `σHalf` carries the circle `|τ| = 1` onto the circle `|τ − 1| = 1`. -/
theorem σHalf_circle (τ : ℂ) : normSq (σHalf τ - 1) = normSq τ := by
  simp [σHalf, normSq_neg]

/-- The two reflections compose to `τ ↦ 1 − 1/τ`. -/
theorem σHalf_σUnit (τ : ℂ) : σHalf (σUnit τ) = 1 - 1 / τ := by
  simp [σHalf, σUnit]

/-- **`τ ↦ 1 − 1/τ` has order 3** away from `0, 1`. -/
theorem rot_cube (τ : ℂ) (h0 : τ ≠ 0) (h1 : τ ≠ 1) : 1 - 1 / (1 - 1 / (1 - 1 / τ)) = τ := by
  have h1' : τ - 1 ≠ 0 := sub_ne_zero.2 h1
  field_simp
  ring_nf

/-- The fixed points of the rotation are the roots of `τ² − τ + 1`: the corner `e^{±iπ/3}`. -/
theorem rot_fixed_iff (τ : ℂ) (h0 : τ ≠ 0) : 1 - 1 / τ = τ ↔ τ ^ 2 - τ + 1 = 0 := by
  constructor
  · intro h
    field_simp at h
    linear_combination -h
  · intro h
    field_simp
    linear_combination -h

/-- `1 + ρ` lies on both circles of the vesica. -/
theorem one_add_ρ_vesica :
    normSq (1 + (UpperHalfPlane.ρ : ℂ)) = 1 ∧ normSq (1 + (UpperHalfPlane.ρ : ℂ) - 1) = 1 := by
  refine (vesica_iff _).1 ?_
  linear_combination UpperHalfPlane.ρ_sq

/-! ## 2. Hartnoll–Yang's scale factors (their eq. (3), up to the common factor `s = e^τ/√2`) -/

/-- `β₁ = s x/y`. -/
noncomputable def β₁ (s x y : ℝ) : ℝ := s * x / y

/-- `β₂ = s (1 − x)/y`. -/
noncomputable def β₂ (s x y : ℝ) : ℝ := s * (1 - x) / y

/-- `β₃ = s (x(x − 1) + y²)/y`. -/
noncomputable def β₃ (s x y : ℝ) : ℝ := s * (x * (x - 1) + y ^ 2) / y

/-- **The wall `Re τ = ½`**: `β₁ = β₂ ↔ x = ½`. -/
theorem β₁_eq_β₂_iff {s x y : ℝ} (hs : s ≠ 0) (hy : y ≠ 0) : β₁ s x y = β₂ s x y ↔ x = 1 / 2 := by
  unfold β₁ β₂
  rw [div_left_inj' hy]
  constructor
  · intro h
    have := mul_left_cancel₀ hs h
    linarith
  · intro h
    rw [h]
    ring

/-- **The wall `|τ| = 1`**: `β₂ = β₃ ↔ x² + y² = 1`. -/
theorem β₂_eq_β₃_iff {s x y : ℝ} (hs : s ≠ 0) (hy : y ≠ 0) : β₂ s x y = β₃ s x y ↔ x ^ 2 + y ^ 2 = 1 := by
  unfold β₂ β₃
  rw [div_left_inj' hy]
  constructor
  · intro h
    have := mul_left_cancel₀ hs h
    linarith
  · intro h
    have : 1 - x = x * (x - 1) + y ^ 2 := by linarith
    rw [this]

/-- **The wall `Re τ = 0`**: `β₁ = 0 ↔ x = 0`. -/
theorem β₁_eq_zero_iff {s x y : ℝ} (hs : s ≠ 0) (hy : y ≠ 0) : β₁ s x y = 0 ↔ x = 0 := by
  unfold β₁
  rw [div_eq_zero_iff, mul_eq_zero]
  tauto

/-- **The isotropic point is the corner**: for `y > 0`, `β₁ = β₂ = β₃` exactly at `(x, y) = (½, √3/2)`. -/
theorem isotropic_iff {s x y : ℝ} (hs : s ≠ 0) (hy : 0 < y) :
    (β₁ s x y = β₂ s x y ∧ β₂ s x y = β₃ s x y) ↔ x = 1 / 2 ∧ y = √3 / 2 := by
  rw [β₁_eq_β₂_iff hs hy.ne', β₂_eq_β₃_iff hs hy.ne']
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    subst hx
    have hy2 : y ^ 2 = 3 / 4 := by linarith
    have h3 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hpos : 0 < √3 / 2 := by positivity
    nlinarith [sq_nonneg (y - √3 / 2), sq_nonneg (y + √3 / 2)]
  · rintro ⟨hx, hy'⟩
    refine ⟨hx, ?_⟩
    have h3 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hx, hy', h3]
    norm_num

/-- **The reflection in `Re τ = ½` swaps `β₁ ↔ β₂` and fixes `β₃`.** -/
theorem reflect_half (s x y : ℝ) :
    β₁ s (1 - x) y = β₂ s x y ∧ β₂ s (1 - x) y = β₁ s x y ∧ β₃ s (1 - x) y = β₃ s x y := by
  unfold β₁ β₂ β₃
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **The reflection in `|τ| = 1` swaps `β₂ ↔ β₃` and fixes `β₁`**: `(x, y) ↦ (x, y)/(x² + y²)`. -/
theorem reflect_unit (s x y : ℝ) (hy : y ≠ 0) :
    let r := x ^ 2 + y ^ 2
    β₁ s (x / r) (y / r) = β₁ s x y ∧ β₂ s (x / r) (y / r) = β₃ s x y ∧ β₃ s (x / r) (y / r) = β₂ s x y := by
  intro r
  have hr : r ≠ 0 := by
    have : 0 < r := by positivity
    exact this.ne'
  unfold β₁ β₂ β₃
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The isotropic point is the CM attractor of `(1, 1)` and the point `1 + ρ`. -/
theorem attractor_isotropic : RH.FabricEntropy.attractor 1 1 = ⟨1 / 2, √3 / 2⟩ := by
  apply Complex.ext <;> norm_num [RH.FabricEntropy.attractor]

/-! ## 3. The anharmonic group on Legendre's modulus -/

/-- **`m ↦ 1 − m` and `m ↦ 1/m` fix Legendre's `j`.** -/
theorem jLegendre_anharmonic (m : ℂ) (h0 : m ≠ 0) (h1 : m ≠ 1) :
    RH.CMCorners.jLegendre (1 - m) = RH.CMCorners.jLegendre m ∧
      RH.CMCorners.jLegendre (1 / m) = RH.CMCorners.jLegendre m := by
  have h1' : m - 1 ≠ 0 := sub_ne_zero.2 h1
  unfold RH.CMCorners.jLegendre
  constructor
  · congr 1 <;> ring
  · field_simp
    ring

/-- At the roots of `m² − m + 1` the two generators agree, `1 − m = 1/m`: the whole group fixes them. -/
theorem anharmonic_fixed (m : ℂ) (h : m ^ 2 - m + 1 = 0) (h0 : m ≠ 0) : 1 - m = 1 / m := by
  field_simp
  linear_combination -h

/-- **The `j = 1728` orbit** `{−1, ½, 2}`: closed under `m ↦ 1 − m`, `m ↦ 1/m`, all with `j = 1728`; Turok's `x` is
`0` at `−1` and `9/2` at `½` and `2`. -/
theorem orbit_1728 :
    (1 - (-1 : ℂ) = 2 ∧ 1 / (2 : ℂ) = 1 / 2 ∧ 1 - (1 / 2 : ℂ) = 1 / 2 ∧ 1 / (-1 : ℂ) = -1) ∧
      RH.CMCorners.jLegendre (-1 : ℂ) = 1728 ∧ RH.CMCorners.jLegendre (2 : ℂ) = 1728 ∧
      RH.CMCorners.jLegendre (1 / 2 : ℂ) = 1728 ∧
      RH.CMCorners.turokX (-1 : ℂ) = 0 ∧ RH.CMCorners.turokX (2 : ℂ) = 9 / 2 ∧
      RH.CMCorners.turokX (1 / 2 : ℂ) = 9 / 2 := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [RH.CMCorners.jLegendre, RH.CMCorners.turokX]

/-- **The `j = 0` points**: a root of `m² − m + 1` has `j = 0` and Turok's `x = 3`. -/
theorem fixed_j_zero (m : ℂ) (h : m ^ 2 - m + 1 = 0) (h0 : m ≠ 0) :
    RH.CMCorners.jLegendre m = 0 ∧ RH.CMCorners.turokX m = 3 := by
  refine ⟨?_, RH.CMCorners.turokX_eq_three h0 h⟩
  unfold RH.CMCorners.jLegendre
  rw [h]
  simp

end RH.Vesica

import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeHoles

/-! Quick test (not filed): the vesica piscis of the circles `|m| = 1` and `|m − 1| = 1` is Turok's `x = 3`
universe, and the two wall reflections through it generate a rotation of order 3. -/

open Complex

/-- The vesica's two points are exactly the roots of `m² − m + 1` (Turok's `x = 3`, `j = 0`). -/
example (m : ℂ) : m ^ 2 - m + 1 = 0 ↔ normSq m = 1 ∧ normSq (m - 1) = 1 := by
  obtain ⟨x, y⟩ := m
  simp only [normSq_apply, Complex.ext_iff, sub_re, sub_im, one_re, one_im, pow_two, mul_re, mul_im,
    add_re, add_im, zero_re, zero_im]
  constructor
  · rintro ⟨h1, h2⟩
    have hy : y ≠ 0 := by
      intro hy; subst hy; nlinarith [sq_nonneg (x - 1/2)]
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

/-- The two wall reflections `τ ↦ 1 − τ̄` (in `Re τ = ½`) and `τ ↦ 1/τ̄` (in `|τ| = 1`). -/
noncomputable def σHalf (τ : ℂ) : ℂ := 1 - (starRingEnd ℂ) τ
noncomputable def σUnit (τ : ℂ) : ℂ := 1 / (starRingEnd ℂ) τ

/-- `σHalf` carries the circle `|τ| = 1` onto `|τ − 1| = 1`: the vesica is the unit wall and its mirror image. -/
example (τ : ℂ) : normSq (σHalf τ - 1) = normSq τ := by
  simp [σHalf, normSq_neg]

/-- Their composite is `τ ↦ 1 − 1/τ`, of order 3 (`(1 − 1/·)³ = id` away from `0, 1`): the `S₃` of the three scale
factors at the isotropic corner. -/
example (τ : ℂ) (h0 : τ ≠ 0) (h1 : τ ≠ 1) :
    let r : ℂ → ℂ := fun z => 1 - 1 / z
    r (r (r τ)) = τ := by
  intro r
  have h1' : τ - 1 ≠ 0 := sub_ne_zero.2 h1
  simp only [r]
  field_simp
  ring_nf

example (τ : ℂ) : σHalf (σUnit τ) = 1 - 1 / τ := by
  simp [σHalf, σUnit]

/-- The anharmonic group acts on Legendre's `m` and fixes `j`: `m ↦ 1 − m` and `m ↦ 1/m` (so all six of `S₃`). -/
example (m : ℂ) (h0 : m ≠ 0) (h1 : m ≠ 1) :
    RH.CMCorners.jLegendre (1 - m) = RH.CMCorners.jLegendre m ∧
      RH.CMCorners.jLegendre (1 / m) = RH.CMCorners.jLegendre m := by
  have h1' : m - 1 ≠ 0 := sub_ne_zero.2 h1
  have h2 : 1 - m ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  unfold RH.CMCorners.jLegendre
  constructor
  · congr 1 <;> ring
  · field_simp
    ring

/-- The `j = 1728` orbit `{−1, ½, 2}` and the `j = 0` fixed points: `1 − (−1) = 2`, `1/2 = ½`, `1/(−1) = −1`, and
`m² − m + 1 = 0` is fixed by `m ↦ 1 − m̄`-free maps: `1 − m = 1/m` there. -/
example (m : ℂ) (h : m ^ 2 - m + 1 = 0) (h0 : m ≠ 0) : 1 - m = 1 / m := by
  field_simp
  linear_combination -h

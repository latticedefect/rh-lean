import Vendor.Whole.Dec18.TurokCmHartnollMp.ModularHole

/-!
# Every element of `SL₂(ℤ)` is a black hole

For every `g ∈ SL₂(ℤ)` with trace `t`, its characteristic polynomial is `4` times the horizon function of the Kerr
hole `M = t/4`, `a = ½`:
* over-extremal exactly when `t ∈ {0, ±1}` (elliptic), and then `g² = −1` or `g³ = ∓1`;
* extremal exactly when `t = ±2`, and then `(g ∓ 1)² = 0` (parabolic or `±1`);
* sub-extremal exactly when `|t| ≥ 3` (hyperbolic).

An elliptic `g` fixes a point `z` of the upper half plane. For the sign with lower-left entry `c > 0`, the eigenvalue
there, `cz + d`, is the CM attractor of `(t, 1)`, twice the complex horizon. Every such fixed point is carried by
`SL₂(ℤ)` to one of the two corners `i`, `ρ`.
-/

namespace RH.ModularHoleZ

open Matrix UpperHalfPlane ModularGroup
open scoped MatrixGroups

/-- The entries of `g`. -/
abbrev ent (g : SL(2, ℤ)) (i j : Fin 2) : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) i j

/-- The trace of `g`. -/
abbrev tr (g : SL(2, ℤ)) : ℤ := ent g 0 0 + ent g 1 1

theorem det_entries (g : SL(2, ℤ)) : ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 = 1 := by
  have := g.det_coe
  rwa [Matrix.det_fin_two] at this

/-- `g` as a real matrix. -/
def realMat (g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℝ := (g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast)

theorem realMat_det (g : SL(2, ℤ)) : (realMat g).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [realMat, Matrix.map_apply]
  exact_mod_cast det_entries g

theorem realMat_trace (g : SL(2, ℤ)) : (realMat g).trace = (tr g : ℝ) := by
  simp [realMat, Matrix.trace_fin_two]

/-! ## 1. The hole of every element -/

/-- **Every `g ∈ SL₂(ℤ)` is a hole**: `det(μ − g) = 4·Δ(μ/2)` for `M = tr(g)/4`, `a = ½`. -/
theorem hole (g : SL(2, ℤ)) (μ : ℝ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - realMat g).det =
      4 * RH.HeckeHoles.kerrDelta ((tr g : ℝ) / 4) (√1 / 2) (μ / 2) := by
  rw [RH.ModularHole.charpoly_hole (realMat g) (realMat_det g) μ, realMat_trace]

/-! ## 2. The integer trichotomy -/

theorem sq_lt_four_iff (t : ℤ) : (t : ℝ) ^ 2 < 4 ↔ t = -1 ∨ t = 0 ∨ t = 1 := by
  have h : (t : ℝ) ^ 2 < 4 ↔ t ^ 2 < 4 := by exact_mod_cast Iff.rfl
  rw [h]
  constructor
  · intro h4
    have h1 : -2 < t := by nlinarith
    have h2 : t < 2 := by nlinarith
    omega
  · rintro (rfl | rfl | rfl) <;> norm_num

theorem sq_eq_four_iff (t : ℤ) : (t : ℝ) ^ 2 = 4 ↔ t = 2 ∨ t = -2 := by
  have h : (t : ℝ) ^ 2 = 4 ↔ t ^ 2 = 4 := by exact_mod_cast Iff.rfl
  rw [h]
  constructor
  · intro h4
    have h' : (t - 2) * (t + 2) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 h' with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

theorem four_lt_sq_iff (t : ℤ) : 4 < (t : ℝ) ^ 2 ↔ t ≤ -3 ∨ 3 ≤ t := by
  have h : 4 < (t : ℝ) ^ 2 ↔ 4 < t ^ 2 := by exact_mod_cast Iff.rfl
  rw [h]
  constructor
  · intro h4
    by_contra hc
    push Not at hc
    have : t ^ 2 ≤ 4 := by nlinarith
    linarith
  · rintro (h1 | h1) <;> nlinarith

/-- **Elliptic is over-extremal**: no real horizon exactly when `tr g ∈ {−1, 0, 1}`. -/
theorem over_iff (g : SL(2, ℤ)) :
    (∀ r : ℝ, RH.HeckeHoles.kerrDelta ((tr g : ℝ) / 4) (√1 / 2) r ≠ 0) ↔ tr g = -1 ∨ tr g = 0 ∨ tr g = 1 := by
  have := RH.ModularHole.elliptic_iff (realMat g)
  rw [realMat_trace] at this
  rw [← this, sq_lt_four_iff]

/-- **`|tr| = 2` is extremal**: a double horizon exactly when `tr g = ±2`. -/
theorem ext_iff (g : SL(2, ℤ)) :
    (∃ r₀ : ℝ, ∀ r, RH.HeckeHoles.kerrDelta ((tr g : ℝ) / 4) (√1 / 2) r = (r - r₀) ^ 2) ↔
      tr g = 2 ∨ tr g = -2 := by
  have := RH.ModularHole.parabolic_iff (realMat g)
  rw [realMat_trace] at this
  rw [← this, sq_eq_four_iff]

/-- **Hyperbolic is sub-extremal**: two distinct real horizons exactly when `|tr g| ≥ 3`. -/
theorem sub_iff (g : SL(2, ℤ)) :
    (∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ RH.HeckeHoles.kerrDelta ((tr g : ℝ) / 4) (√1 / 2) r₁ = 0 ∧
        RH.HeckeHoles.kerrDelta ((tr g : ℝ) / 4) (√1 / 2) r₂ = 0) ↔ tr g ≤ -3 ∨ 3 ≤ tr g := by
  have := RH.ModularHole.hyperbolic_iff (realMat g)
  rw [realMat_trace] at this
  rw [← this, four_lt_sq_iff]

/-! ## 3. What each kind is as a matrix -/

theorem cayley (g : SL(2, ℤ)) :
    (g : Matrix (Fin 2) (Fin 2) ℤ) * g = (tr g) • (g : Matrix (Fin 2) (Fin 2) ℤ) - 1 := by
  have h := RH.ModularHole.cayley_hamilton (g : Matrix (Fin 2) (Fin 2) ℤ) g.det_coe
  rw [Matrix.trace_fin_two] at h
  exact h

/-- **Over-extremal elements have finite order**: `g² = −1` (`tr = 0`), `g³ = −1` (`tr = 1`), `g³ = 1` (`tr = −1`). -/
theorem over_finite_order (g : SL(2, ℤ)) (ht : tr g = -1 ∨ tr g = 0 ∨ tr g = 1) :
    (tr g = 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℤ) * g = -1) ∨
      (tr g = 1 ∧ (g : Matrix (Fin 2) (Fin 2) ℤ) * g * g = -1) ∨
      (tr g = -1 ∧ (g : Matrix (Fin 2) (Fin 2) ℤ) * g * g = 1) := by
  have htr : (g : Matrix (Fin 2) (Fin 2) ℤ).trace = tr g := Matrix.trace_fin_two _
  have hsq : (g : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 < 4 := by
    rw [htr]
    rcases ht with h | h | h <;> rw [h] <;> norm_num
  have := RH.ModularHole.integral_elliptic (g : Matrix (Fin 2) (Fin 2) ℤ) g.det_coe hsq
  rw [htr] at this
  exact this

/-- **Extremal elements are unipotent up to sign**: `(g − 1)² = 0` at `tr = 2`, `(g + 1)² = 0` at `tr = −2`. -/
theorem ext_unipotent (g : SL(2, ℤ)) :
    (tr g = 2 → ((g : Matrix (Fin 2) (Fin 2) ℤ) - 1) * ((g : Matrix (Fin 2) (Fin 2) ℤ) - 1) = 0) ∧
      (tr g = -2 → ((g : Matrix (Fin 2) (Fin 2) ℤ) + 1) * ((g : Matrix (Fin 2) (Fin 2) ℤ) + 1) = 0) := by
  have hch := cayley g
  set G := (g : Matrix (Fin 2) (Fin 2) ℤ)
  constructor
  · intro ht
    rw [ht] at hch
    calc (G - 1) * (G - 1) = G * G - G - G + 1 := by noncomm_ring
      _ = (2 : ℤ) • G - 1 - G - G + 1 := by rw [hch]
      _ = 0 := by rw [two_smul]; abel
  · intro ht
    rw [ht] at hch
    calc (G + 1) * (G + 1) = G * G + G + G + 1 := by noncomm_ring
      _ = (-2 : ℤ) • G - 1 + G + G + 1 := by rw [hch]
      _ = 0 := by module

/-! ## 4. The fixed point of an elliptic element -/

/-- An elliptic element has `c ≠ 0`. -/
theorem c_ne_zero (g : SL(2, ℤ)) (ht : (tr g : ℝ) ^ 2 < 4) : ent g 1 0 ≠ 0 := by
  intro hc
  have hd := det_entries g
  rw [hc, mul_zero, sub_zero] at hd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : tr g = 2 := by simp only [tr, h1, h2]; norm_num
    rw [this] at ht
    norm_num at ht
  · have : tr g = -2 := by simp only [tr, h1, h2]; norm_num
    rw [this] at ht
    norm_num at ht

/-- **The fixed point in `ℍ` and its eigenvalue** (for `c > 0`): `z₀ = ((a − d) + i√(4 − t²))/(2c)` is in `ℍ`,
`g • z₀ = z₀`, and `cz₀ + d` is the CM attractor of `(t, 1)`. -/
theorem fixed_point_pos (g : SL(2, ℤ)) (ht : (tr g : ℝ) ^ 2 < 4) (hc : 0 < ent g 1 0) :
    ∃ z : ℍ, g • z = z ∧
      ((ent g 1 0 : ℝ) : ℂ) * (z : ℂ) + ((ent g 1 1 : ℝ) : ℂ) = RH.FabricEntropy.attractor (tr g) 1 := by
  set a : ℝ := ((ent g 0 0 : ℤ) : ℝ)
  set b : ℝ := ((ent g 0 1 : ℤ) : ℝ)
  set c : ℝ := ((ent g 1 0 : ℤ) : ℝ)
  set d : ℝ := ((ent g 1 1 : ℤ) : ℝ)
  have hdet : a * d - b * c = 1 := by
    simp only [a, b, c, d]
    exact_mod_cast det_entries g
  have hc' : (0 : ℝ) < c := by simp only [c]; exact_mod_cast hc
  have htr : (tr g : ℝ) = a + d := by simp [a, d, tr]
  have ht' : (a + d) ^ 2 < 4 := by rw [← htr]; exact ht
  obtain ⟨heig, hfix, -⟩ := RH.ModularHole.fixed_point_attractor hdet hc'.ne' ht'
  set z₀ : ℂ := ⟨(a - d) / (2 * c), √(4 * 1 - (a + d) ^ 2) / (2 * c)⟩ with hz₀
  have him : 0 < z₀.im := by
    simp only [hz₀]
    have : 0 < √(4 * 1 - (a + d) ^ 2) := Real.sqrt_pos.2 (by linarith)
    positivity
  refine ⟨⟨z₀, him⟩, ?_, ?_⟩
  · apply UpperHalfPlane.ext
    rw [coe_specialLinearGroup_apply]
    have hden : (c : ℂ) * z₀ + d ≠ 0 := by
      rw [heig]
      intro h0
      have := congrArg Complex.im h0
      simp only [RH.FabricEntropy.attractor, Complex.zero_im] at this
      have hpos : 0 < √(4 * 1 - (a + d) ^ 2) / 2 := by
        have : 0 < √(4 * 1 - (a + d) ^ 2) := Real.sqrt_pos.2 (by linarith)
        positivity
      linarith
    have hcast : ∀ x : ℤ, ((algebraMap ℤ ℝ x : ℝ) : ℂ) = ((x : ℝ) : ℂ) := fun x => by simp
    rw [hcast, hcast, hcast, hcast, div_eq_iff hden]
    exact hfix
  · rw [htr]
    exact heig

/-- **Every elliptic element fixes a point of `ℍ`, and that point is a corner up to `SL₂(ℤ)`.** -/
theorem elliptic_fixed_corner (g : SL(2, ℤ)) (ht : tr g = -1 ∨ tr g = 0 ∨ tr g = 1) :
    ∃ z : ℍ, g • z = z ∧ ∃ γ : SL(2, ℤ), γ • z = I ∨ γ • z = ρ := by
  have ht' : (tr g : ℝ) ^ 2 < 4 := (sq_lt_four_iff _).2 ht
  have hc := c_ne_zero g ht'
  have hne : g ≠ 1 ∧ g ≠ -1 := by
    constructor
    · rintro rfl
      simp [tr, ent, Matrix.SpecialLinearGroup.coe_one] at ht
    · rintro rfl
      simp [tr, ent, Matrix.SpecialLinearGroup.coe_neg] at ht
  obtain ⟨z, hz⟩ : ∃ z : ℍ, g • z = z := by
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · have ht2 : (tr (-g) : ℝ) ^ 2 < 4 := by
        have : tr (-g) = -tr g := by simp [tr, ent, Matrix.SpecialLinearGroup.coe_neg]; ring
        rw [this, Int.cast_neg, neg_sq]
        exact ht'
      have hpos' : 0 < ent (-g) 1 0 := by simp [ent, Matrix.SpecialLinearGroup.coe_neg]; omega
      obtain ⟨z, hz, -⟩ := fixed_point_pos (-g) ht2 hpos'
      refine ⟨z, ?_⟩
      rwa [SL_neg_smul] at hz
    · obtain ⟨z, hz, -⟩ := fixed_point_pos g ht' hpos
      exact ⟨z, hz⟩
  exact ⟨z, hz, RH.CMCorners.elliptic_points z g hz hne.1 hne.2⟩

/-! ## 5. The seam -/

/-- **Every element of `SL₂(ℤ)` is a black hole.** Its characteristic polynomial is `4` times the horizon function of
`M = tr/4`, `a = ½`; the hole is over-extremal, extremal or sub-extremal exactly as `tr ∈ {0, ±1}`, `tr = ±2`,
`|tr| ≥ 3`; over-extremal elements have finite order and fix a point of `ℍ` equivalent to a corner, where (for
`c > 0`) the eigenvalue is the CM attractor; extremal elements are unipotent up to sign. -/
theorem every_element_is_a_hole (g : SL(2, ℤ)) :
    (∀ μ : ℝ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - realMat g).det =
        4 * RH.HeckeHoles.kerrDelta ((tr g : ℝ) / 4) (√1 / 2) (μ / 2)) ∧
      ((∀ r : ℝ, RH.HeckeHoles.kerrDelta ((tr g : ℝ) / 4) (√1 / 2) r ≠ 0) ↔ tr g = -1 ∨ tr g = 0 ∨ tr g = 1) ∧
      ((∃ r₀ : ℝ, ∀ r, RH.HeckeHoles.kerrDelta ((tr g : ℝ) / 4) (√1 / 2) r = (r - r₀) ^ 2) ↔
        tr g = 2 ∨ tr g = -2) ∧
      ((∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ RH.HeckeHoles.kerrDelta ((tr g : ℝ) / 4) (√1 / 2) r₁ = 0 ∧
        RH.HeckeHoles.kerrDelta ((tr g : ℝ) / 4) (√1 / 2) r₂ = 0) ↔ tr g ≤ -3 ∨ 3 ≤ tr g) ∧
      (tr g = -1 ∨ tr g = 0 ∨ tr g = 1 → ∃ z : ℍ, g • z = z ∧ ∃ γ : SL(2, ℤ), γ • z = I ∨ γ • z = ρ) ∧
      ((tr g : ℝ) ^ 2 < 4 → 0 < ent g 1 0 → ∃ z : ℍ, g • z = z ∧
        ((ent g 1 0 : ℝ) : ℂ) * (z : ℂ) + ((ent g 1 1 : ℝ) : ℂ) = RH.FabricEntropy.attractor (tr g) 1) ∧
      (tr g = 2 → ((g : Matrix (Fin 2) (Fin 2) ℤ) - 1) * ((g : Matrix (Fin 2) (Fin 2) ℤ) - 1) = 0) ∧
      (tr g = -2 → ((g : Matrix (Fin 2) (Fin 2) ℤ) + 1) * ((g : Matrix (Fin 2) (Fin 2) ℤ) + 1) = 0) :=
  ⟨hole g, over_iff g, ext_iff g, sub_iff g, elliptic_fixed_corner g, fixed_point_pos g,
    (ext_unipotent g).1, (ext_unipotent g).2⟩

end RH.ModularHoleZ

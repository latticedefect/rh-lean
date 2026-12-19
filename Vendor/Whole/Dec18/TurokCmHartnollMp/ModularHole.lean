import Vendor.Whole.Dec18.TurokCmHartnollMp.SupersingularJ

/-!
# A modular element is a black hole

A `2 × 2` matrix `g` of determinant 1 with trace `t` is the Kerr hole `M = t/4`, `a = ½`: its characteristic
polynomial `det(μ − g) = μ² − tμ + 1` is `4` times the horizon function at `μ/2`, so its eigenvalues are twice the
horizons. The modular trichotomy is the black-hole trichotomy: elliptic (`t² < 4`) is over-extremal, `t² = 4`
(parabolic or `±1`) is extremal, hyperbolic (`t² > 4`) is sub-extremal. For an elliptic `g = [[a, b], [c, d]]`, `c ≠ 0`,
the fixed point `z₀ = ((a − d) + i√(4 − t²))/(2c)` of `z ↦ (az + b)/(cz + d)` has eigenvalue `cz₀ + d`, the CM attractor
of `(t, 1)`. At `S` this is the corner `i` with eigenvalue `i`; at `ST` the fixed point is `ρ = e^{2πi/3}` and the
eigenvalue is `τ₀ = e^{iπ/3}`. `T` is the extremal hole, and the golden element `[[2, 1], [1, 1]]` has the horizons
`φ²/2`, `φ⁻²/2`. Cayley–Hamilton, `g² = t·g − 1`, is the unit equation of `RH.LadderSeam`: an integral elliptic element
has `t ∈ {0, ±1}` and `g⁴ = 1` or `g⁶ = 1`.
-/

namespace RH.ModularHole

open Matrix

/-! ## 1. Cayley–Hamilton and the characteristic polynomial -/

/-- **Cayley–Hamilton at determinant 1**: `g² = tr(g)·g − 1`. -/
theorem cayley_hamilton {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) (hg : g.det = 1) :
    g * g = g.trace • g - 1 := by
  rw [det_fin_two] at hg
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two] <;>
    first | ring1 | linear_combination hg | linear_combination -hg

/-- **The characteristic polynomial is the horizon function**: `det(μ − g) = 4·Δ(μ/2)` for the hole `M = t/4`,
`a = ½`. -/
theorem charpoly_hole (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : g.det = 1) (μ : ℝ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - g).det =
      4 * RH.HeckeHoles.kerrDelta (g.trace / 4) (√1 / 2) (μ / 2) := by
  rw [RH.HeckeHoles.kerrDelta_hole (by norm_num), det_fin_two]
  rw [det_fin_two] at hg
  simp [trace_fin_two]
  linear_combination hg

/-- **Eigenvalues are twice the horizons.** -/
theorem eigen_iff_horizon (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : g.det = 1) (μ : ℝ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - g).det = 0 ↔
      RH.HeckeHoles.kerrDelta (g.trace / 4) (√1 / 2) (μ / 2) = 0 := by
  rw [charpoly_hole g hg]
  constructor <;> intro h <;> linarith

/-! ## 2. The trichotomy -/

/-- **Elliptic is over-extremal**: `tr² < 4` iff the hole has no real horizon (no real eigenvalue). -/
theorem elliptic_iff (g : Matrix (Fin 2) (Fin 2) ℝ) :
    g.trace ^ 2 < 4 ↔ ∀ r : ℝ, RH.HeckeHoles.kerrDelta (g.trace / 4) (√1 / 2) r ≠ 0 := by
  rw [RH.HeckeHoles.hole_no_horizon_iff (by norm_num), mul_one]

/-- **`|tr| = 2` is extremal**: the horizon function is a perfect square. -/
theorem parabolic_iff (g : Matrix (Fin 2) (Fin 2) ℝ) :
    g.trace ^ 2 = 4 ↔
      ∃ r₀ : ℝ, ∀ r, RH.HeckeHoles.kerrDelta (g.trace / 4) (√1 / 2) r = (r - r₀) ^ 2 := by
  rw [RH.HeckeHoles.hole_extremal_iff (by norm_num), mul_one]

/-- **Hyperbolic is sub-extremal**: `tr² > 4` iff the hole has two distinct real horizons. -/
theorem hyperbolic_iff (g : Matrix (Fin 2) (Fin 2) ℝ) :
    4 < g.trace ^ 2 ↔
      ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ RH.HeckeHoles.kerrDelta (g.trace / 4) (√1 / 2) r₁ = 0 ∧
        RH.HeckeHoles.kerrDelta (g.trace / 4) (√1 / 2) r₂ = 0 := by
  rw [RH.HeckeHoles.hole_two_horizons_iff (by norm_num), mul_one]

/-! ## 3. The fixed point of an elliptic element and its eigenvalue -/

/-- **The fixed point's eigenvalue is the CM attractor**: for `ad − bc = 1`, `c ≠ 0`, `t = a + d` with `t² < 4`, the
point `z₀ = ((a − d) + i√(4 − t²))/(2c)` is fixed by `z ↦ (az + b)/(cz + d)` (`az₀ + b = z₀(cz₀ + d)`), is off the real
line, and `cz₀ + d` is the attractor of `(t, 1)`, twice the complex horizon of the hole. -/
theorem fixed_point_attractor {a b c d : ℝ} (hdet : a * d - b * c = 1) (hc : c ≠ 0) (ht : (a + d) ^ 2 < 4) :
    (c : ℂ) * ⟨(a - d) / (2 * c), √(4 * 1 - (a + d) ^ 2) / (2 * c)⟩ + d = RH.FabricEntropy.attractor (a + d) 1 ∧
      (a : ℂ) * ⟨(a - d) / (2 * c), √(4 * 1 - (a + d) ^ 2) / (2 * c)⟩ + b =
        (⟨(a - d) / (2 * c), √(4 * 1 - (a + d) ^ 2) / (2 * c)⟩ : ℂ) *
          ((c : ℂ) * ⟨(a - d) / (2 * c), √(4 * 1 - (a + d) ^ 2) / (2 * c)⟩ + d) ∧
      (⟨(a - d) / (2 * c), √(4 * 1 - (a + d) ^ 2) / (2 * c)⟩ : ℂ).im ≠ 0 := by
  have hs : √(4 * 1 - (a + d) ^ 2) ^ 2 = 4 * 1 - (a + d) ^ 2 := Real.sq_sqrt (by linarith)
  have hpos : 0 < √(4 * 1 - (a + d) ^ 2) := Real.sqrt_pos.2 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ext
    · simp [RH.FabricEntropy.attractor]
      field_simp
      ring
    · simp [RH.FabricEntropy.attractor]
      field_simp
  · set s := √(4 * 1 - (a + d) ^ 2) with hsdef
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    set w : ℂ := ((a - d : ℝ) : ℂ) + (s : ℂ) * Complex.I with hw
    have hz : (⟨(a - d) / (2 * c), s / (2 * c)⟩ : ℂ) = w / (2 * c) := by
      rw [Complex.mk_eq_add_mul_I, hw]
      push_cast
      field_simp
      try ring
    have hsC : (s : ℂ) ^ 2 = ((4 * 1 - (a + d) ^ 2 : ℝ) : ℂ) := by exact_mod_cast hs
    have hdetC : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdet
    have hG : w ^ 2 + 2 * ((d : ℂ) - a) * w - 4 * b * c = 0 := by
      rw [hw]
      push_cast at hsC ⊢
      linear_combination (s : ℂ) ^ 2 * Complex.I_sq - hsC + 4 * hdetC
    have key : (a : ℂ) * (w / (2 * c)) + b - w / (2 * c) * (c * (w / (2 * c)) + d) =
        -(w ^ 2 + 2 * ((d : ℂ) - a) * w - 4 * b * c) / (4 * c) := by
      field_simp
      ring
    rw [hz, ← sub_eq_zero, key, hG, neg_zero, zero_div]
  · simp only [ne_eq, div_eq_zero_iff, not_or]
    exact ⟨hpos.ne', mul_ne_zero two_ne_zero hc⟩

/-! ## 4. The four kinds, at their standard representatives -/

/-- **`S = [[0, −1], [1, 0]]` is the corner `i`**: trace 0, over-extremal; its fixed point is `i` and its eigenvalue
there is `i`, the attractor of `(0, 1)`. -/
theorem S_hole :
    ((0 : ℝ) + 0) ^ 2 < 4 ∧ (⟨(0 - 0) / (2 * 1), √(4 * 1 - ((0 : ℝ) + 0) ^ 2) / (2 * 1)⟩ : ℂ) = Complex.I ∧
      RH.FabricEntropy.attractor (0 + 0) 1 = Complex.I := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, ?_, ?_⟩
  · apply Complex.ext <;> simp [h4]
  · apply Complex.ext <;> simp [RH.FabricEntropy.attractor, h4]

/-- **`ST = [[0, −1], [1, 1]]` is the corner `ρ`**: trace 1, over-extremal; its fixed point is `ρ = e^{2πi/3}` and its
eigenvalue there is `τ₀ = e^{iπ/3}`, the attractor of `(1, 1)`. -/
theorem ST_hole :
    ((0 : ℝ) + 1) ^ 2 < 4 ∧
      (⟨(0 - 1) / (2 * 1), √(4 * 1 - ((0 : ℝ) + 1) ^ 2) / (2 * 1)⟩ : ℂ) = (UpperHalfPlane.ρ : ℂ) ∧
      RH.FabricEntropy.attractor (0 + 1) 1 = RH.LegendreLambda.τ₀ := by
  refine ⟨by norm_num, ?_, ?_⟩
  · apply Complex.ext <;> norm_num [UpperHalfPlane.ρ]
  · rw [show ((0 : ℝ) + 1) = 1 by norm_num]
    exact RH.Vesica.attractor_isotropic

/-- **`T = [[1, 1], [0, 1]]` is the extremal hole**: trace 2, horizon function `(r − ½)²`, the cusp. -/
theorem T_hole (r : ℝ) : RH.HeckeHoles.kerrDelta (2 / 4) (√1 / 2) r = (r - 1 / 2) ^ 2 := by
  unfold RH.HeckeHoles.kerrDelta
  rw [Real.sqrt_one]
  ring

/-- **The golden element `[[2, 1], [1, 1]]` is sub-extremal**: trace 3, horizons `φ²/2` and `φ⁻²/2`. -/
lemma golden_horizons_gen (x : ℝ) (h : x ^ 2 = x + 1) :
    RH.HeckeHoles.kerrDelta (3 / 4) (√1 / 2) (x ^ 2 / 2) = 0 ∧
      RH.HeckeHoles.kerrDelta (3 / 4) (√1 / 2) ((2 - x) / 2) = 0 ∧ x ^ 2 * (2 - x) = 1 := by
  unfold RH.HeckeHoles.kerrDelta
  rw [Real.sqrt_one]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ((x ^ 2 + x - 1) / 4) * h
  · linear_combination (1 / 4) * h
  · linear_combination (1 - x) * h

theorem golden_hole :
    RH.HeckeHoles.kerrDelta (3 / 4) (√1 / 2) (Real.goldenRatio ^ 2 / 2) = 0 ∧
      RH.HeckeHoles.kerrDelta (3 / 4) (√1 / 2) ((Real.goldenRatio ^ 2)⁻¹ / 2) = 0 := by
  obtain ⟨h1, h2, h3⟩ := golden_horizons_gen Real.goldenRatio Real.goldenRatio_sq
  rw [inv_eq_of_mul_eq_one_right h3]
  exact ⟨h1, h2⟩

/-! ## 5. Integral elliptic elements have finite order -/

/-- **An integral elliptic element** (`tr² < 4`) has trace `0` or `±1`, and then `g² = −1` or `g³ = ∓1`: orders 4 and
6 in `SL₂(ℤ)`, the corners' 2 and 3 in `PSL₂(ℤ)`. -/
theorem integral_elliptic (g : Matrix (Fin 2) (Fin 2) ℤ) (hg : g.det = 1) (ht : g.trace ^ 2 < 4) :
    (g.trace = 0 ∧ g * g = -1) ∨ (g.trace = 1 ∧ g * g * g = -1) ∨ (g.trace = -1 ∧ g * g * g = 1) := by
  have hch := cayley_hamilton g hg
  have hrange : g.trace = 0 ∨ g.trace = 1 ∨ g.trace = -1 := by
    have h1 : -2 < g.trace := by nlinarith
    have h2 : g.trace < 2 := by nlinarith
    omega
  rcases hrange with h | h | h
  · left
    refine ⟨h, ?_⟩
    rw [hch, h, zero_smul, zero_sub]
  · right; left
    refine ⟨h, ?_⟩
    rw [hch, h, one_smul, sub_mul, hch, h, one_smul, one_mul]
    abel
  · right; right
    refine ⟨h, ?_⟩
    rw [hch, h, neg_one_smul, sub_mul, neg_mul, hch, h, neg_one_smul, one_mul]
    abel

/-! ## 6. The seam -/

/-- **A modular element is a black hole.** For every real `g` of determinant 1 with trace `t`: `det(μ − g)` is `4` times
the horizon function of `M = t/4`, `a = ½` at `μ/2`; elliptic, `|t| = 2`, hyperbolic are over-extremal, extremal,
sub-extremal; the elliptic fixed point's eigenvalue is the CM attractor of `(t, 1)`; `S` and `ST` give the corners `i`
and `ρ` with eigenvalues `i` and `τ₀`; Cayley–Hamilton `g² = t·g − 1` is the unit equation of the ladder. -/
theorem modular_hole :
    (∀ g : Matrix (Fin 2) (Fin 2) ℝ, g.det = 1 → ∀ μ : ℝ,
        (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - g).det = 4 * RH.HeckeHoles.kerrDelta (g.trace / 4) (√1 / 2) (μ / 2)) ∧
      (∀ g : Matrix (Fin 2) (Fin 2) ℝ,
        (g.trace ^ 2 < 4 ↔ ∀ r : ℝ, RH.HeckeHoles.kerrDelta (g.trace / 4) (√1 / 2) r ≠ 0) ∧
        (g.trace ^ 2 = 4 ↔ ∃ r₀ : ℝ, ∀ r, RH.HeckeHoles.kerrDelta (g.trace / 4) (√1 / 2) r = (r - r₀) ^ 2) ∧
        (4 < g.trace ^ 2 ↔ ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ RH.HeckeHoles.kerrDelta (g.trace / 4) (√1 / 2) r₁ = 0 ∧
          RH.HeckeHoles.kerrDelta (g.trace / 4) (√1 / 2) r₂ = 0)) ∧
      (∀ a b c d : ℝ, a * d - b * c = 1 → c ≠ 0 → (a + d) ^ 2 < 4 →
        (c : ℂ) * ⟨(a - d) / (2 * c), √(4 * 1 - (a + d) ^ 2) / (2 * c)⟩ + d = RH.FabricEntropy.attractor (a + d) 1) ∧
      (RH.FabricEntropy.attractor (0 + 0) 1 = Complex.I ∧ RH.FabricEntropy.attractor (0 + 1) 1 = RH.LegendreLambda.τ₀) ∧
      (∀ {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R), g.det = 1 → g * g = g.trace • g - 1) :=
  ⟨charpoly_hole, fun g => ⟨elliptic_iff g, parabolic_iff g, hyperbolic_iff g⟩,
    fun _ _ _ _ hdet hc ht => (fixed_point_attractor hdet hc ht).1, ⟨S_hole.2.2, ST_hole.2.2⟩,
    fun g hg => cayley_hamilton g hg⟩

end RH.ModularHole

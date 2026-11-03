import Mathlib

/-!
# Complex harmonics of φ from the digamma image sum: the order-5 harmonic pair (2026-11-03)
Tom: "why we have complex harmonics of phi from digamma".  Checks the planner's reading: the order-n elliptic term of the
(2,3,n) ladder is the image sum `imageSum n x = (1/n) Σ_{k=1}^{n-1} cosh(x/2) / (cosh x - cos(2πk/n))` at the complex times
`x + 2πik/n` (`triangle_trace/EllipticLimit.lean`: `ellipticKernel_imageSum`, `ellipticKernel_imageSum_sinh`; restated here as
`imageSum`, not reproved).  Intake (not built); Mathlib only, `lean-lsp` checked.

* Part 1-2: `cos(2π/5) = φ⁻¹/2`, `cos(4π/5) = -φ/2`; `imageSum` expanded at n = 3, 4, 5, 6.
* Part 3: the order-5 harmonic orbits are `U ± V√5` (`harmonic_golden_pair`, `imageSum_five_orbits`), swapped by `√5 ↦ -√5`;
  their sum is rational in `cosh x`, `cosh (x/2)` (`imageSum_five_rational`): **φ lives in the separate harmonics, not in the total.**
* Part 4: `OrderLadder`'s normalised trace squares are `2 + 2cos(2πk/n)`: 1, 2, 3 (n = 3, 4, 6), `φ²`, `φ⁻²` (n = 5).
* Part 5: the pair is the eigenvalue pair of `E8Fold`'s `G = C⁶ + C⁻⁶`: `imageSum_five_eq_resolvent_trace`,
  `gR_harmonic_factor` (`goldE8` copied verbatim; `golden_split`, `two_shells` not reproved).
* Part 6: the ζ₅ Gauss periods are `φ⁻¹, -φ` and the harmonics (`periods_golden`, `periods_eq_cos`); Frobenius at 2 swaps them.
* Part 7: in `r`-space the weights of the two frequency orbits `3π/5`, `π/5` have ratio `φ⁻¹` (`ellipticKernel_five`);
  n = 3, 4, 6 in `ℚ(√3)`, `ℚ(√2)`, `ℚ(√3)`.
* Part 8: Gauss's digamma theorem as a named `Prop` (`GaussDigamma`; Mathlib has none); its `q = 5` reduction to `log φ` is proved.
* Part 9: harmonics rational for n = 3, 4, 6, irrational for n = 5.
See `NOTES.md` for what this does and does not show about "φ from digamma".
-/

open Real
open scoped goldenRatio

namespace RH.Plans.GoldenDigamma

/-! ## Part 1 : the cosines of the order-5 harmonics, through φ -/

lemma sqrt5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma cos_two_pi_div_five : Real.cos (2 * π / 5) = (√5 - 1) / 4 := by
  have h : 2 * π / 5 = 2 * (π / 5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [sqrt5_sq]

lemma cos_four_pi_div_five : Real.cos (4 * π / 5) = -((1 + √5) / 4) := by
  have h : 4 * π / 5 = π - π / 5 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_five]

lemma cos_two_pi_div_five_phi : Real.cos (2 * π / 5) = φ⁻¹ / 2 := by
  rw [cos_two_pi_div_five, Real.inv_goldenRatio]
  unfold Real.goldenConj
  ring

lemma cos_four_pi_div_five_phi : Real.cos (4 * π / 5) = -(φ / 2) := by
  rw [cos_four_pi_div_five]
  unfold Real.goldenRatio
  ring


/-! ## Part 2 : the finite image sum, copied from `ellipticKernel_imageSum` and expanded at n = 3, 4, 5, 6

`imageSum n x` is the right-hand side of `ellipticKernel_imageSum` (`triangle_trace/EllipticLimit.lean`, Part E, which proves
`∫ ellipticKernel n r · cos (x r) dr = imageSum n x`), verbatim.  It is the average over the `n - 1` complex times
`x + 2πik/n` on the `β = 2π` circle. -/

noncomputable def imageSum (n : ℕ) (x : ℝ) : ℝ :=
  (1 / (n:ℝ)) * ∑ k ∈ Finset.Ioo 0 n, Real.cosh (x/2) / (Real.cosh x - Real.cos (2*π*k/n))

/-- Order 3: the harmonics are `cos (2π/3) = cos (4π/3) = -1/2`, rational. -/
lemma imageSum_three (x : ℝ) :
    imageSum 3 x = (1/3) * (Real.cosh (x/2) / (Real.cosh x - (-(1/2))) + Real.cosh (x/2) / (Real.cosh x - (-(1/2)))) := by
  unfold imageSum
  have hI : Finset.Ioo 0 3 = {1, 2} := by decide
  rw [hI, Finset.sum_pair (by decide)]
  have c1 : Real.cos (2 * π * ((1:ℕ):ℝ) / ((3:ℕ):ℝ)) = -(1/2) := by
    rw [show 2 * π * ((1:ℕ):ℝ) / ((3:ℕ):ℝ) = π - π / 3 by push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have c2 : Real.cos (2 * π * ((2:ℕ):ℝ) / ((3:ℕ):ℝ)) = -(1/2) := by
    rw [show 2 * π * ((2:ℕ):ℝ) / ((3:ℕ):ℝ) = π / 3 + π by push_cast; ring, Real.cos_add_pi, Real.cos_pi_div_three]
  rw [c1, c2]
  push_cast
  ring

/-- Order 4: the harmonics are `cos (π/2) = cos (3π/2) = 0` and `cos π = -1`, rational. -/
lemma imageSum_four (x : ℝ) :
    imageSum 4 x = (1/4) * (Real.cosh (x/2) / (Real.cosh x - 0) + Real.cosh (x/2) / (Real.cosh x - (-1))
      + Real.cosh (x/2) / (Real.cosh x - 0)) := by
  unfold imageSum
  have hI : Finset.Ioo 0 4 = {1, 2, 3} := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have c1 : Real.cos (2 * π * ((1:ℕ):ℝ) / ((4:ℕ):ℝ)) = 0 := by
    rw [show 2 * π * ((1:ℕ):ℝ) / ((4:ℕ):ℝ) = π / 2 by push_cast; ring, Real.cos_pi_div_two]
  have c2 : Real.cos (2 * π * ((2:ℕ):ℝ) / ((4:ℕ):ℝ)) = -1 := by
    rw [show 2 * π * ((2:ℕ):ℝ) / ((4:ℕ):ℝ) = π by push_cast; ring, Real.cos_pi]
  have c3 : Real.cos (2 * π * ((3:ℕ):ℝ) / ((4:ℕ):ℝ)) = 0 := by
    rw [show 2 * π * ((3:ℕ):ℝ) / ((4:ℕ):ℝ) = π / 2 + π by push_cast; ring, Real.cos_add_pi, Real.cos_pi_div_two]
    ring
  rw [c1, c2, c3]
  push_cast
  ring

/-- Order 6: the harmonics are `1/2, -1/2, -1, -1/2, 1/2`, rational. -/
lemma imageSum_six (x : ℝ) :
    imageSum 6 x = (1/6) * (2 * (Real.cosh (x/2) / (Real.cosh x - 1/2))
      + 2 * (Real.cosh (x/2) / (Real.cosh x - (-(1/2)))) + Real.cosh (x/2) / (Real.cosh x - (-1))) := by
  unfold imageSum
  have hI : Finset.Ioo 0 6 = {1, 2, 3, 4, 5} := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  have c1 : Real.cos (2 * π * ((1:ℕ):ℝ) / ((6:ℕ):ℝ)) = 1/2 := by
    rw [show 2 * π * ((1:ℕ):ℝ) / ((6:ℕ):ℝ) = π / 3 by push_cast; ring, Real.cos_pi_div_three]
  have c2 : Real.cos (2 * π * ((2:ℕ):ℝ) / ((6:ℕ):ℝ)) = -(1/2) := by
    rw [show 2 * π * ((2:ℕ):ℝ) / ((6:ℕ):ℝ) = π - π / 3 by push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have c3 : Real.cos (2 * π * ((3:ℕ):ℝ) / ((6:ℕ):ℝ)) = -1 := by
    rw [show 2 * π * ((3:ℕ):ℝ) / ((6:ℕ):ℝ) = π by push_cast; ring, Real.cos_pi]
  have c4 : Real.cos (2 * π * ((4:ℕ):ℝ) / ((6:ℕ):ℝ)) = -(1/2) := by
    rw [show 2 * π * ((4:ℕ):ℝ) / ((6:ℕ):ℝ) = π / 3 + π by push_cast; ring, Real.cos_add_pi, Real.cos_pi_div_three]
  have c5 : Real.cos (2 * π * ((5:ℕ):ℝ) / ((6:ℕ):ℝ)) = 1/2 := by
    rw [show 2 * π * ((5:ℕ):ℝ) / ((6:ℕ):ℝ) = -(π / 3) + 2 * π by push_cast; ring, Real.cos_add_two_pi,
      Real.cos_neg, Real.cos_pi_div_three]
  rw [c1, c2, c3, c4, c5]
  push_cast
  ring

/-- Order 5: the harmonics are `2cos(2π/5)/2 = φ⁻¹/2` (k = 1, 4) and `-φ/2` (k = 2, 3), the golden pair. -/
lemma imageSum_five (x : ℝ) :
    imageSum 5 x = (1/5) * (2 * (Real.cosh (x/2) / (Real.cosh x - φ⁻¹ / 2))
      + 2 * (Real.cosh (x/2) / (Real.cosh x - (-(φ / 2))))) := by
  unfold imageSum
  have hI : Finset.Ioo 0 5 = {1, 2, 3, 4} := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have c1 : Real.cos (2 * π * ((1:ℕ):ℝ) / ((5:ℕ):ℝ)) = φ⁻¹ / 2 := by
    rw [show 2 * π * ((1:ℕ):ℝ) / ((5:ℕ):ℝ) = 2 * π / 5 by push_cast; ring, cos_two_pi_div_five_phi]
  have c2 : Real.cos (2 * π * ((2:ℕ):ℝ) / ((5:ℕ):ℝ)) = -(φ / 2) := by
    rw [show 2 * π * ((2:ℕ):ℝ) / ((5:ℕ):ℝ) = 4 * π / 5 by push_cast; ring, cos_four_pi_div_five_phi]
  have c3 : Real.cos (2 * π * ((3:ℕ):ℝ) / ((5:ℕ):ℝ)) = -(φ / 2) := by
    rw [show 2 * π * ((3:ℕ):ℝ) / ((5:ℕ):ℝ) = -(4 * π / 5) + 2 * π by push_cast; ring, Real.cos_add_two_pi,
      Real.cos_neg, cos_four_pi_div_five_phi]
  have c4 : Real.cos (2 * π * ((4:ℕ):ℝ) / ((5:ℕ):ℝ)) = φ⁻¹ / 2 := by
    rw [show 2 * π * ((4:ℕ):ℝ) / ((5:ℕ):ℝ) = -(2 * π / 5) + 2 * π by push_cast; ring, Real.cos_add_two_pi,
      Real.cos_neg, cos_two_pi_div_five_phi]
  rw [c1, c2, c3, c4]
  push_cast
  ring


/-! ## Part 3 : the order-5 harmonics split into a Galois pair; their sum is rational

The two harmonic orbits `{k, 5-k}` are `k = 1, 4` (cosine `φ⁻¹/2 = (√5-1)/4`) and `k = 2, 3` (cosine `-φ/2 = -(1+√5)/4`).
Each orbit contributes `U ± V√5` with `U, V` rational functions of `cosh x` and `cosh (x/2)` over `ℚ`; the Galois map
`√5 ↦ -√5` swaps the two orbits, and the total is `4U/5`, in `ℚ(cosh x, cosh (x/2))` with no `√5`. -/

lemma phi_inv_eq : φ⁻¹ = φ - 1 := by
  rw [Real.inv_goldenRatio]
  have := Real.one_sub_goldenConj
  have h2 : Real.goldenConj = 1 - φ := by linarith [Real.goldenRatio_add_goldenConj]
  rw [h2]; ring

lemma phi_eq_sqrt : φ = (1 + √5) / 2 := rfl

/-- The common denominator `D(c) = c² + c/2 - 1/4 = (c - φ⁻¹/2)(c + φ/2)`. -/
lemma harmonic_denominator (c : ℝ) : (c - φ⁻¹ / 2) * (c - (-(φ / 2))) = c ^ 2 + c / 2 - 1 / 4 := by
  rw [phi_inv_eq]
  have := Real.goldenRatio_sq
  nlinarith

lemma D_pos {c : ℝ} (hc : 1 ≤ c) : 0 < c ^ 2 + c / 2 - 1 / 4 := by nlinarith

lemma sub_alpha_ne {c : ℝ} (hc : 1 ≤ c) : c - φ⁻¹ / 2 ≠ 0 := by
  have : φ⁻¹ < 1 := by
    rw [phi_inv_eq]; linarith [Real.goldenRatio_lt_two]
  intro h; linarith

lemma sub_beta_ne {c : ℝ} (hc : 1 ≤ c) : c - (-(φ / 2)) ≠ 0 := by
  have := Real.goldenRatio_pos
  intro h; linarith

/-- **The golden pair of harmonics.**  For `c = cosh x ≥ 1`, the two order-5 harmonic orbits are
`1/(c - φ⁻¹/2) = u + v√5` and `1/(c + φ/2) = u - v√5` with `u = (c + 1/4)/D`, `v = 1/(4D)`: swapped by `√5 ↦ -√5`. -/
theorem harmonic_golden_pair {c : ℝ} (hc : 1 ≤ c) :
    1 / (c - φ⁻¹ / 2) = (c + 1/4) / (c ^ 2 + c / 2 - 1 / 4) + (1 / (4 * (c ^ 2 + c / 2 - 1 / 4))) * √5 ∧
    1 / (c - (-(φ / 2))) = (c + 1/4) / (c ^ 2 + c / 2 - 1 / 4) - (1 / (4 * (c ^ 2 + c / 2 - 1 / 4))) * √5 := by
  have hD := D_pos hc
  have h1 := sub_alpha_ne hc
  have h2 := sub_beta_ne hc
  have hD' := harmonic_denominator c
  have e1 : c - φ⁻¹ / 2 = c + 1/4 - √5 / 4 := by
    rw [phi_inv_eq]; unfold Real.goldenRatio; ring
  have e2 : c - (-(φ / 2)) = c + 1/4 + √5 / 4 := by
    unfold Real.goldenRatio; ring
  have s5 := sqrt5_sq
  have hpos : 0 < c + 1/4 + √5 / 4 := by positivity
  have h1' : c + 1/4 - √5 / 4 ≠ 0 := by rw [← e1]; exact h1
  have h2' : c + 1/4 + √5 / 4 ≠ 0 := hpos.ne'
  have hDe : c ^ 2 + c / 2 - 1 / 4 = (c + 1/4 - √5 / 4) * (c + 1/4 + √5 / 4) := by
    rw [← hD', e1, e2]
  rw [e1, e2, hDe]
  have h1'' : c * 4 + 1 - √5 ≠ 0 := by intro h; apply h1'; linarith
  have h2'' : c * 4 + 1 + √5 ≠ 0 := by intro h; apply h2'; linarith
  constructor
  · field_simp
  · field_simp

/-- The order-5 image sum in closed form: no `√5` and no `φ`; the full Galois orbit is rational. -/
theorem imageSum_five_rational (x : ℝ) :
    imageSum 5 x = (4 / 5) * Real.cosh (x/2) * (Real.cosh x + 1/4) / (Real.cosh x ^ 2 + Real.cosh x / 2 - 1 / 4) := by
  have hc := Real.one_le_cosh x
  obtain ⟨p1, p2⟩ := harmonic_golden_pair hc
  rw [imageSum_five]
  have : ∀ a b : ℝ, a / b = a * (1 / b) := fun a b => by ring
  rw [this (Real.cosh (x/2)) (Real.cosh x - φ⁻¹ / 2), this (Real.cosh (x/2)) (Real.cosh x - -(φ / 2)), p1, p2]
  have hD := D_pos hc
  field_simp
  ring

/-- The two harmonic orbits of the order-5 image sum, with their Galois-conjugate coefficients. -/
theorem imageSum_five_orbits (x : ℝ) :
    ∃ U V : ℝ, U = Real.cosh (x/2) * ((Real.cosh x + 1/4) / (Real.cosh x ^ 2 + Real.cosh x / 2 - 1 / 4)) ∧
      V = Real.cosh (x/2) * (1 / (4 * (Real.cosh x ^ 2 + Real.cosh x / 2 - 1 / 4))) ∧
      Real.cosh (x/2) / (Real.cosh x - φ⁻¹ / 2) = U + V * √5 ∧
      Real.cosh (x/2) / (Real.cosh x - (-(φ / 2))) = U - V * √5 ∧
      imageSum 5 x = (2 / 5) * ((U + V * √5) + (U - V * √5)) := by
  have hc := Real.one_le_cosh x
  obtain ⟨p1, p2⟩ := harmonic_golden_pair hc
  refine ⟨_, _, rfl, rfl, ?_, ?_, ?_⟩
  · rw [div_eq_mul_one_div, p1]; ring
  · rw [div_eq_mul_one_div, p2]; ring
  · rw [imageSum_five]
    have : ∀ a b : ℝ, a / b = a * (1 / b) := fun a b => by ring
    rw [this (Real.cosh (x/2)) (Real.cosh x - φ⁻¹ / 2), this (Real.cosh (x/2)) (Real.cosh x - -(φ / 2)), p1, p2]
    ring

/-! ## Part 4 : the normalised trace squares of `OrderLadder` are `2 + (harmonic)`

`connect_groups/OrderLadder.lean`: an element of order `n` has normalised trace square `s = t²/d` a root of
`n = 3: s - 1`, `n = 4: s - 2`, `n = 5: s² - 3s + 1`, `n = 6: s - 3`.  Here `s_k = 4cos²(πk/n) = 2 + 2cos(2πk/n)`: the
harmonic of the image sum, shifted by 2. -/

theorem trace_square_eq_two_add_harmonic (n k : ℕ) :
    4 * Real.cos (π * k / n) ^ 2 = 2 + 2 * Real.cos (2 * π * k / n) := by
  have h : 2 * π * (k:ℝ) / n = 2 * (π * k / n) := by ring
  rw [h, Real.cos_two_mul]; ring

theorem ladder_s_three : 2 + 2 * Real.cos (2 * π * ((1:ℕ):ℝ) / ((3:ℕ):ℝ)) = 1 := by
  rw [show 2 * π * ((1:ℕ):ℝ) / ((3:ℕ):ℝ) = π - π / 3 by push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

theorem ladder_s_four : 2 + 2 * Real.cos (2 * π * ((1:ℕ):ℝ) / ((4:ℕ):ℝ)) = 2 := by
  rw [show 2 * π * ((1:ℕ):ℝ) / ((4:ℕ):ℝ) = π / 2 by push_cast; ring, Real.cos_pi_div_two]
  ring

theorem ladder_s_six : 2 + 2 * Real.cos (2 * π * ((1:ℕ):ℝ) / ((6:ℕ):ℝ)) = 3 := by
  rw [show 2 * π * ((1:ℕ):ℝ) / ((6:ℕ):ℝ) = π / 3 by push_cast; ring, Real.cos_pi_div_three]
  ring

/-- Order 5, `k = 1`: `s = φ²`. -/
theorem ladder_s_five_one : 2 + 2 * Real.cos (2 * π * ((1:ℕ):ℝ) / ((5:ℕ):ℝ)) = φ ^ 2 := by
  rw [show 2 * π * ((1:ℕ):ℝ) / ((5:ℕ):ℕ) = 2 * π / 5 by push_cast; ring, cos_two_pi_div_five_phi, phi_inv_eq,
    Real.goldenRatio_sq]
  ring

/-- Order 5, `k = 2`: `s = φ⁻²`. -/
theorem ladder_s_five_two : 2 + 2 * Real.cos (2 * π * ((2:ℕ):ℝ) / ((5:ℕ):ℝ)) = (φ⁻¹) ^ 2 := by
  rw [show 2 * π * ((2:ℕ):ℝ) / ((5:ℕ):ℝ) = 4 * π / 5 by push_cast; ring, cos_four_pi_div_five_phi, phi_inv_eq]
  have := Real.goldenRatio_sq
  nlinarith

/-- The two order-5 values `φ^{±2}` are the roots of the `OrderLadder` quartic factor `s² - 3s + 1`. -/
theorem s_five_roots : (φ ^ 2) ^ 2 - 3 * φ ^ 2 + 1 = 0 ∧ ((φ⁻¹) ^ 2) ^ 2 - 3 * (φ⁻¹) ^ 2 + 1 = 0 := by
  have h := Real.goldenRatio_sq
  rw [phi_inv_eq]
  constructor <;> nlinarith

/-- On any ring, `G² + G - 1 = 0` is exactly `s² - 3s + 1 = 0` for `s = G + 2`. -/
theorem golden_iff_ladder_five {A : Type*} [CommRing A] (G : A) :
    G ^ 2 + G - 1 = (G + 2) ^ 2 - 3 * (G + 2) + 1 := by ring


/-! ## Part 5 : the order-5 harmonic pair IS the eigenvalue pair of `G = C⁶ + C⁻⁶` on `E₈`

`e8fold/E8Fold.lean` (names `goldE8`, `goldE8_golden`, `goldE8_trace`, `fG_golden`, `golden_split`, `two_shells`): the E₈
Coxeter element `C` has `C⁶` of order 5, and `G = C⁶ + C⁻⁶` has `G² + G - 1 = 0`, trace `-4`, eigenvalues `φ⁻¹` and `-φ`,
each on a 4-dimensional eigenspace (`golden_split`).  `goldE8` is copied verbatim (intake files are not modules); the two
`decide +kernel` facts are re-checked, `golden_split` and `two_shells` are not reproved.

The eigenvalues of `C⁶` are the primitive fifth roots `ζ^k`, `k = 1..4`, each on a 2-dimensional subspace of `E₈ ⊗ ℝ`, so
`G` has the eigenvalue `2 cos (2πk/5)` on it.  Those are exactly twice the harmonics of `imageSum 5`: **the harmonic pair of
the digamma image sum and the eigenvalue pair of `G` are the same two numbers `φ⁻¹, -φ`, both being the images of `ζ + ζ⁻¹`
and `ζ² + ζ⁻²`.**  The theorem below makes this a trace identity: the order-5 image sum is the trace of the resolvent
of `G` on `E₈ ⊗ ℝ`, computed from `G² + G - 1 = 0` and `tr G = -4` alone. -/

open Matrix in
/-- The golden matrix `C⁶ + C²⁴` of `E8Fold` (verbatim). -/
def goldE8 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 0, 0, 0, 1, -1, 0, 0; 0, -1, 0, 1, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0, -1, 0;
  0, 0, 0, 0, 1, 0, 0, -1; 0, -1, 0, 1, 0, 0, 0, 0; -1, -1, 0, 1, 1, -1, 0, 0; 0, -1, -1, 1, 1, 0, -1, 0;
  0, -1, 0, 0, 1, 0, 0, -1]

theorem goldE8_golden : goldE8 * goldE8 + goldE8 - 1 = 0 := by decide +kernel
theorem goldE8_trace : goldE8.trace = -4 := by decide +kernel

open Matrix in
/-- `goldE8` over `ℝ`. -/
noncomputable def gR : Matrix (Fin 8) (Fin 8) ℝ := (Int.castRingHom ℝ).mapMatrix goldE8

theorem gR_golden : gR * gR + gR - 1 = 0 := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix goldE8_golden
  simp only [map_sub, map_add, map_mul, map_one, map_zero] at h
  exact h

theorem gR_sq : gR * gR = 1 - gR := by
  have h : gR * gR - (1 - gR) = gR * gR + gR - 1 := by abel
  exact sub_eq_zero.mp (h.trans gR_golden)

theorem gR_trace : gR.trace = -4 := by
  have h := congrArg (Int.cast : ℤ → ℝ) goldE8_trace
  simpa [Matrix.trace, gR] using h

/-- The resolvent coefficients: `(c - G/2)⁻¹ = a + bG` on any `G` with `G² = 1 - G`. -/
noncomputable def resA (c : ℝ) : ℝ := (2 * c + 1) / (2 * (c ^ 2 + c / 2 - 1 / 4))
noncomputable def resB (c : ℝ) : ℝ := 1 / (2 * (c ^ 2 + c / 2 - 1 / 4))

/-- The explicit resolvent of `G / 2` at `c`. -/
noncomputable def resolvent (c : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  resA c • (1 : Matrix (Fin 8) (Fin 8) ℝ) + resB c • gR

lemma resAB1 {c : ℝ} (hD : c ^ 2 + c / 2 - 1 / 4 ≠ 0) : c * resA c - resB c / 2 = 1 := by
  have hd : (2:ℝ) * (c ^ 2 + c / 2 - 1 / 4) ≠ 0 := mul_ne_zero two_ne_zero hD
  unfold resA resB
  generalize hdef : 2 * (c ^ 2 + c / 2 - 1 / 4) = d at hd ⊢
  have key : d = 2 * c ^ 2 + c - 1 / 2 := by rw [← hdef]; ring
  field_simp
  rw [key]; ring

lemma resAB2 {c : ℝ} (hD : c ^ 2 + c / 2 - 1 / 4 ≠ 0) : c * resB c - resA c / 2 + resB c / 2 = 0 := by
  have hd : (2:ℝ) * (c ^ 2 + c / 2 - 1 / 4) ≠ 0 := mul_ne_zero two_ne_zero hD
  unfold resA resB
  generalize hdef : 2 * (c ^ 2 + c / 2 - 1 / 4) = d at hd ⊢
  have key : d = 2 * c ^ 2 + c - 1 / 2 := by rw [← hdef]; ring
  field_simp
  ring

theorem resolvent_left {c : ℝ} (hD : c ^ 2 + c / 2 - 1 / 4 ≠ 0) :
    (c • (1 : Matrix (Fin 8) (Fin 8) ℝ) - (1 / 2 : ℝ) • gR) * resolvent c = 1 := by
  unfold resolvent
  simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, gR_sq]
  have h1 := resAB1 hD
  have h2 := resAB2 hD
  match_scalars <;> linarith

theorem resolvent_trace (c : ℝ) : (resolvent c).trace = 8 * resA c - 4 * resB c := by
  unfold resolvent
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, gR_trace]
  simp
  ring


theorem resolvent_right {c : ℝ} (hD : c ^ 2 + c / 2 - 1 / 4 ≠ 0) :
    resolvent c * (c • (1 : Matrix (Fin 8) (Fin 8) ℝ) - (1 / 2 : ℝ) • gR) = 1 := by
  unfold resolvent
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, gR_sq]
  have h1 := resAB1 hD
  have h2 := resAB2 hD
  match_scalars <;> linarith

/-- **The order-5 image sum is the trace of the resolvent of `G = C⁶ + C⁻⁶` on `E₈ ⊗ ℝ`.**  Only `G² + G - 1 = 0` and
`tr G = -4` (the two `decide +kernel` facts above) are used; the harmonics `2cos(2πk/5)` of the image sum are the
eigenvalues `φ⁻¹, -φ` of `G`, each taken twice (`4 + 4 = 8`). -/
theorem imageSum_five_eq_resolvent_trace (x : ℝ) :
    imageSum 5 x = Real.cosh (x/2) / 10 * (resolvent (Real.cosh x)).trace := by
  have hc := Real.one_le_cosh x
  have hD := (D_pos hc).ne'
  have hd : (2:ℝ) * (Real.cosh x ^ 2 + Real.cosh x / 2 - 1 / 4) ≠ 0 := mul_ne_zero two_ne_zero hD
  rw [imageSum_five_rational, resolvent_trace]
  unfold resA resB
  generalize hdef : 2 * (Real.cosh x ^ 2 + Real.cosh x / 2 - 1 / 4) = d at hd ⊢
  have key : Real.cosh x ^ 2 + Real.cosh x / 2 - 1 / 4 = d / 2 := by rw [← hdef]; ring
  rw [key]
  have hd2 : d / 2 ≠ 0 := by positivity
  field_simp
  ring

/-- `G` is a root of `(X - 2cos(2π/5))(X - 2cos(4π/5))`: the minimal polynomial of the `E₈` golden operator is the product
over the two harmonic orbits of the image sum. -/
theorem gR_harmonic_factor :
    (gR - (2 * Real.cos (2 * π / 5)) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) *
      (gR - (2 * Real.cos (4 * π / 5)) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) = 0 := by
  rw [cos_two_pi_div_five, cos_four_pi_div_five]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, gR_sq]
  have h5 := sqrt5_sq
  match_scalars <;> nlinarith


/-! ## Part 6 : the ζ₅ Gauss periods are `φ⁻¹` and `-φ`; Frobenius at 2 (`ζ ↦ ζ²`, `√5 ↦ -√5`) swaps them

This is the `wick_zeta5.sage` statement of `gross_waldspurger` (I6) (`intake/raw/thesis_rh/review_checks_2026-10-19/openai_quasi_rh/
wick_zeta5.sage`: the orbit-a pair `{1/φ, -φ}` are the ζ₅ periods, `σ₂` is Frobenius at 2), here with the periods identified
with the image-sum harmonics `2cos(2πk/5)`. -/

/-- `ζ₅ = exp (2πi/5)`. -/
noncomputable def zeta5 : ℂ := Complex.exp (2 * π * Complex.I / (5 : ℕ))

theorem zeta5_primitive : IsPrimitiveRoot zeta5 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)

theorem zeta5_pow_five : zeta5 ^ 5 = 1 := zeta5_primitive.pow_eq_one

/-- The first Gauss period `ζ + ζ⁴ = ζ + ζ⁻¹`. -/
noncomputable def period1 : ℂ := zeta5 + zeta5 ^ 4
/-- The second Gauss period `ζ² + ζ³ = ζ² + ζ⁻²`. -/
noncomputable def period2 : ℂ := zeta5 ^ 2 + zeta5 ^ 3

theorem zeta5_geom : 1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4 = 0 := by
  have h := zeta5_primitive.geom_sum_eq_zero (by norm_num)
  simpa [Finset.sum_range_succ] using h

theorem periods_sum : period1 + period2 = -1 := by
  have h := zeta5_geom
  unfold period1 period2
  linear_combination h

theorem periods_prod : period1 * period2 = -1 := by
  have h := zeta5_geom
  have h5 := zeta5_pow_five
  unfold period1 period2
  linear_combination h + (zeta5 + zeta5 ^ 2) * h5

/-- **Frobenius at 2** (`ζ ↦ ζ²`, which sends `√5 ↦ -√5`) swaps the two periods:
`σ(ζ + ζ⁴) = ζ² + ζ⁸ = ζ² + ζ³` and `σ(ζ² + ζ³) = ζ⁴ + ζ⁶ = ζ⁴ + ζ`. -/
theorem frobenius_two_swaps :
    zeta5 ^ 2 + (zeta5 ^ 4) ^ 2 = period2 ∧ (zeta5 ^ 2) ^ 2 + (zeta5 ^ 3) ^ 2 = period1 := by
  have h5 := zeta5_pow_five
  unfold period1 period2
  constructor
  · linear_combination zeta5 ^ 3 * h5
  · linear_combination zeta5 * h5

/-- `ζ + ζ⁴ = 2 cos (2π/5)` and `ζ² + ζ³ = 2 cos (4π/5)`: the periods are the image-sum harmonics. -/
theorem periods_eq_cos :
    period1 = ((2 * Real.cos (2 * π / 5) : ℝ) : ℂ) ∧ period2 = ((2 * Real.cos (4 * π / 5) : ℝ) : ℂ) := by
  have h5 := zeta5_pow_five
  have hz : zeta5 = Complex.exp ((2 * π / 5 : ℝ) * Complex.I) := by
    unfold zeta5; congr 1; push_cast; ring
  have hinv4 : zeta5 ^ 4 = Complex.exp (-(2 * π / 5 : ℝ) * Complex.I) := by
    have : zeta5 ^ 4 = zeta5⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by linear_combination h5)
    rw [this, hz, ← Complex.exp_neg]; congr 1; push_cast; ring
  have hz2 : zeta5 ^ 2 = Complex.exp ((4 * π / 5 : ℝ) * Complex.I) := by
    rw [hz, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hinv3 : zeta5 ^ 3 = Complex.exp (-(4 * π / 5 : ℝ) * Complex.I) := by
    have : zeta5 ^ 3 = (zeta5 ^ 2)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by linear_combination h5)
    rw [this, hz2, ← Complex.exp_neg]; congr 1; push_cast; ring
  constructor
  · unfold period1
    rw [hinv4]; nth_rewrite 1 [hz]
    rw [← Complex.two_cos, ← Complex.ofReal_cos]; push_cast; ring
  · unfold period2
    rw [hinv3, hz2]
    rw [← Complex.two_cos, ← Complex.ofReal_cos]; push_cast; ring

/-- The periods are `φ⁻¹` and `-φ`. -/
theorem periods_golden :
    period1 = ((φ⁻¹ : ℝ) : ℂ) ∧ period2 = ((-φ : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := periods_eq_cos
  constructor
  · rw [h1, cos_two_pi_div_five_phi]; push_cast; ring
  · rw [h2, cos_four_pi_div_five_phi]; push_cast; ring


/-! ## Part 7 : the same order-n term in `r`-space, where `φ` is the ratio of two frequencies

`ellipticKernel n r` (verbatim from `EllipticLimit.lean`) is the Fourier dual of `imageSum n`: its `k`-th term is
`cosh((π - 2πk/n) r) / (2 n sin(πk/n) cosh πr)`.  The Fourier coefficients are `1/sin(πk/n)`, not `cos(2πk/n)`, so they live
in `ℚ(cos(2π/n))(sin(π/n))`: `ℚ(√3)` for n = 3 and 6, `ℚ(√2)` for n = 4, and for n = 5 the weights of the two frequency
orbits `3π/5` (k = 1, 4) and `π/5` (k = 2, 3) are `1/sin(π/5)` and `1/sin(2π/5)` with ratio **`φ`** (`sin(2π/5) = φ sin(π/5)`),
and `sin(π/5)² = (5 - √5)/8`. -/

noncomputable def ellipticKernel (n : ℕ) (r : ℝ) : ℝ :=
  (∑ k ∈ Finset.Ioo 0 n, Real.cosh ((π - 2 * π * k / n) * r) / (2 * n * Real.sin (π * k / n))) / Real.cosh (π * r)

theorem sin_two_pi_div_five : Real.sin (2 * π / 5) = φ * Real.sin (π / 5) := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.sin_two_mul, Real.cos_pi_div_five]
  unfold Real.goldenRatio
  ring

theorem sin_sq_pi_div_five : Real.sin (π / 5) ^ 2 = (5 - √5) / 8 := by
  have h := Real.sin_sq_add_cos_sq (π / 5)
  rw [Real.cos_pi_div_five] at h
  nlinarith [sqrt5_sq]

theorem sin_mul_sin_five : Real.sin (π / 5) * Real.sin (2 * π / 5) = √5 / 4 := by
  rw [sin_two_pi_div_five]
  have := sin_sq_pi_div_five
  unfold Real.goldenRatio
  nlinarith [sqrt5_sq]

theorem sin_pi_div_five_pos : 0 < Real.sin (π / 5) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

/-- **Order 5 in `r`-space: `φ⁻¹` is the relative weight of the `π/5` frequency against the `3π/5` frequency.** -/
theorem ellipticKernel_five (r : ℝ) :
    ellipticKernel 5 r = (Real.cosh (3 * π * r / 5) + φ⁻¹ * Real.cosh (π * r / 5))
      / (5 * Real.sin (π / 5) * Real.cosh (π * r)) := by
  unfold ellipticKernel
  have hI : Finset.Ioo 0 5 = {1, 2, 3, 4} := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have e1 : (π - 2 * π * ((1:ℕ):ℝ) / ((5:ℕ):ℝ)) * r = 3 * π * r / 5 := by push_cast; ring
  have e2 : (π - 2 * π * ((2:ℕ):ℝ) / ((5:ℕ):ℝ)) * r = π * r / 5 := by push_cast; ring
  have e3 : (π - 2 * π * ((3:ℕ):ℝ) / ((5:ℕ):ℝ)) * r = -(π * r / 5) := by push_cast; ring
  have e4 : (π - 2 * π * ((4:ℕ):ℝ) / ((5:ℕ):ℝ)) * r = -(3 * π * r / 5) := by push_cast; ring
  have s1 : Real.sin (π * ((1:ℕ):ℝ) / ((5:ℕ):ℝ)) = Real.sin (π / 5) := by
    congr 1; push_cast; ring
  have s2 : Real.sin (π * ((2:ℕ):ℝ) / ((5:ℕ):ℝ)) = φ * Real.sin (π / 5) := by
    rw [← sin_two_pi_div_five]; congr 1; push_cast; ring
  have s3 : Real.sin (π * ((3:ℕ):ℝ) / ((5:ℕ):ℝ)) = φ * Real.sin (π / 5) := by
    rw [← sin_two_pi_div_five, ← Real.sin_pi_sub]; congr 1; push_cast; ring
  have s4 : Real.sin (π * ((4:ℕ):ℝ) / ((5:ℕ):ℝ)) = Real.sin (π / 5) := by
    rw [← Real.sin_pi_sub]; congr 1; push_cast; ring
  rw [e1, e2, e3, e4, s1, s2, s3, s4, Real.cosh_neg, Real.cosh_neg]
  have p1 := sin_pi_div_five_pos
  have hp := Real.goldenRatio_pos
  have hc := Real.cosh_pos (π * r)
  rw [phi_inv_eq]
  have : φ - 1 = φ⁻¹ := phi_inv_eq.symm
  push_cast
  field_simp
  linear_combination (-(Real.cosh (π * r / 5))) * sqrt5_sq

/-- Order 3 in `r`-space (coefficients in `ℚ(√3)`). -/
theorem ellipticKernel_three (r : ℝ) :
    ellipticKernel 3 r = 2 * Real.cosh (π * r / 3) / (3 * √3 * Real.cosh (π * r)) := by
  unfold ellipticKernel
  have hI : Finset.Ioo 0 3 = {1, 2} := by decide
  rw [hI, Finset.sum_pair (by decide)]
  have e1 : (π - 2 * π * ((1:ℕ):ℝ) / ((3:ℕ):ℝ)) * r = π * r / 3 := by push_cast; ring
  have e2 : (π - 2 * π * ((2:ℕ):ℝ) / ((3:ℕ):ℝ)) * r = -(π * r / 3) := by push_cast; ring
  have s1 : Real.sin (π * ((1:ℕ):ℝ) / ((3:ℕ):ℝ)) = √3 / 2 := by
    rw [show π * ((1:ℕ):ℝ) / ((3:ℕ):ℝ) = π / 3 by push_cast; ring]
    exact Real.sin_pi_div_three
  have s2 : Real.sin (π * ((2:ℕ):ℝ) / ((3:ℕ):ℝ)) = √3 / 2 := by
    rw [show π * ((2:ℕ):ℝ) / ((3:ℕ):ℝ) = π - π / 3 by push_cast; ring, Real.sin_pi_sub]
    exact Real.sin_pi_div_three
  rw [e1, e2, s1, s2, Real.cosh_neg]
  have h3 : (0:ℝ) < √3 := by positivity
  have hc := Real.cosh_pos (π * r)
  push_cast
  field_simp
  ring

/-- Order 4 in `r`-space (coefficients in `ℚ(√2)`). -/
theorem ellipticKernel_four (r : ℝ) :
    ellipticKernel 4 r = (Real.cosh (π * r / 2) / (2 * √2) + 1 / 8) / Real.cosh (π * r) := by
  unfold ellipticKernel
  have hI : Finset.Ioo 0 4 = {1, 2, 3} := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have e1 : (π - 2 * π * ((1:ℕ):ℝ) / ((4:ℕ):ℝ)) * r = π * r / 2 := by push_cast; ring
  have e2 : (π - 2 * π * ((2:ℕ):ℝ) / ((4:ℕ):ℝ)) * r = 0 := by push_cast; ring
  have e3 : (π - 2 * π * ((3:ℕ):ℝ) / ((4:ℕ):ℝ)) * r = -(π * r / 2) := by push_cast; ring
  have s1 : Real.sin (π * ((1:ℕ):ℝ) / ((4:ℕ):ℝ)) = √2 / 2 := by
    rw [show π * ((1:ℕ):ℝ) / ((4:ℕ):ℝ) = π / 4 by push_cast; ring]
    exact Real.sin_pi_div_four
  have s2 : Real.sin (π * ((2:ℕ):ℝ) / ((4:ℕ):ℝ)) = 1 := by
    rw [show π * ((2:ℕ):ℝ) / ((4:ℕ):ℝ) = π / 2 by push_cast; ring]
    exact Real.sin_pi_div_two
  have s3 : Real.sin (π * ((3:ℕ):ℝ) / ((4:ℕ):ℝ)) = √2 / 2 := by
    rw [show π * ((3:ℕ):ℝ) / ((4:ℕ):ℝ) = π - π / 4 by push_cast; ring, Real.sin_pi_sub]
    exact Real.sin_pi_div_four
  rw [e1, e2, e3, s1, s2, s3, Real.cosh_neg, Real.cosh_zero]
  have h2 : (0:ℝ) < √2 := by positivity
  have hc := Real.cosh_pos (π * r)
  push_cast
  field_simp
  ring

/-- Order 6 in `r`-space (coefficients in `ℚ(√3)`). -/
theorem ellipticKernel_six (r : ℝ) :
    ellipticKernel 6 r = (Real.cosh (2 * π * r / 3) / 3 + Real.cosh (π * r / 3) / (3 * √3) + 1 / 12)
      / Real.cosh (π * r) := by
  unfold ellipticKernel
  have hI : Finset.Ioo 0 6 = {1, 2, 3, 4, 5} := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  have e1 : (π - 2 * π * ((1:ℕ):ℝ) / ((6:ℕ):ℝ)) * r = 2 * π * r / 3 := by push_cast; ring
  have e2 : (π - 2 * π * ((2:ℕ):ℝ) / ((6:ℕ):ℝ)) * r = π * r / 3 := by push_cast; ring
  have e3 : (π - 2 * π * ((3:ℕ):ℝ) / ((6:ℕ):ℝ)) * r = 0 := by push_cast; ring
  have e4 : (π - 2 * π * ((4:ℕ):ℝ) / ((6:ℕ):ℝ)) * r = -(π * r / 3) := by push_cast; ring
  have e5 : (π - 2 * π * ((5:ℕ):ℝ) / ((6:ℕ):ℝ)) * r = -(2 * π * r / 3) := by push_cast; ring
  have s1 : Real.sin (π * ((1:ℕ):ℝ) / ((6:ℕ):ℝ)) = 1 / 2 := by
    rw [show π * ((1:ℕ):ℝ) / ((6:ℕ):ℝ) = π / 6 by push_cast; ring]
    exact Real.sin_pi_div_six
  have s2 : Real.sin (π * ((2:ℕ):ℝ) / ((6:ℕ):ℝ)) = √3 / 2 := by
    rw [show π * ((2:ℕ):ℝ) / ((6:ℕ):ℝ) = π / 3 by push_cast; ring]
    exact Real.sin_pi_div_three
  have s3 : Real.sin (π * ((3:ℕ):ℝ) / ((6:ℕ):ℝ)) = 1 := by
    rw [show π * ((3:ℕ):ℝ) / ((6:ℕ):ℝ) = π / 2 by push_cast; ring]
    exact Real.sin_pi_div_two
  have s4 : Real.sin (π * ((4:ℕ):ℝ) / ((6:ℕ):ℝ)) = √3 / 2 := by
    rw [show π * ((4:ℕ):ℝ) / ((6:ℕ):ℝ) = π - π / 3 by push_cast; ring, Real.sin_pi_sub]
    exact Real.sin_pi_div_three
  have s5 : Real.sin (π * ((5:ℕ):ℝ) / ((6:ℕ):ℝ)) = 1 / 2 := by
    rw [show π * ((5:ℕ):ℝ) / ((6:ℕ):ℝ) = π - π / 6 by push_cast; ring, Real.sin_pi_sub]
    exact Real.sin_pi_div_six
  rw [e1, e2, e3, e4, e5, s1, s2, s3, s4, s5, Real.cosh_neg, Real.cosh_neg, Real.cosh_zero]
  have h3 : (0:ℝ) < √3 := by positivity
  have hc := Real.cosh_pos (π * r)
  push_cast
  field_simp
  ring


/-! ## Part 8 : Gauss's digamma theorem at q = 5 (named Prop; Mathlib has `digamma` only at 1 and 1/2)

Mathlib (`Mathlib/Analysis/SpecialFunctions/Gamma/Digamma.lean`) has `Complex.digamma = logDeriv Gamma`, `digamma_one`,
`digamma_one_half`, the shift `digamma (s+1) = digamma s + s⁻¹` and meromorphy; **no** Gauss theorem, no multiplication
formula for `ψ`, no value at any other rational.  So the closed form is a named `Prop`, not claimed here.

Gauss (1812): for `0 < p < q`,
`ψ(p/q) = -γ - log(2q) - (π/2) cot(πp/q) + 2 Σ_{k=1}^{⌊(q-1)/2⌋} cos(2πkp/q) log sin(πk/q)`.
The weights of the `log sin(πk/q)` are `2cos(2πkp/q)`: the same harmonics as the image sum, now as the Fourier transform of
`log sin` on `ℤ/q`.  For `q = 5` they are the golden pair, and **the reduction to `log φ` is proved below.** -/

/-- The `-γ - log (2q) - (π/2) cot (πp/q)` part of Gauss's formula. -/
noncomputable def gaussMain (q p : ℕ) : ℝ :=
  -Real.eulerMascheroniConstant - Real.log (2 * q) - (π / 2) * (Real.cos (π * p / q) / Real.sin (π * p / q))

/-- The `log sin` part: `2 Σ_{k=1}^{⌊(q-1)/2⌋} cos(2πkp/q) log sin(πk/q)`. -/
noncomputable def gaussLogSum (q p : ℕ) : ℝ :=
  2 * ∑ k ∈ Finset.Icc 1 ((q - 1) / 2), Real.cos (2 * π * k * p / q) * Real.log (Real.sin (π * k / q))

/-- Gauss's digamma theorem at `p/q`, as a named statement (not proved here, not in Mathlib). -/
def GaussDigamma (q p : ℕ) : Prop :=
  Complex.digamma ((p : ℂ) / (q : ℂ)) = ((gaussMain q p + gaussLogSum q p : ℝ) : ℂ)

/-- The `log sin` combination of Gauss's theorem at `q = 5`, `p = 1`, in closed form. -/
theorem gauss_five_logsum_one :
    gaussLogSum 5 1 = -Real.log (Real.sin (π / 5)) - φ * Real.log φ := by
  unfold gaussLogSum
  have hI : Finset.Icc 1 ((5 - 1) / 2) = {1, 2} := by decide
  rw [hI, Finset.sum_pair (by decide)]
  have c1 : Real.cos (2 * π * ((1:ℕ):ℝ) * ((1:ℕ):ℝ) / ((5:ℕ):ℝ)) = φ⁻¹ / 2 := by
    rw [show 2 * π * ((1:ℕ):ℝ) * ((1:ℕ):ℝ) / ((5:ℕ):ℝ) = 2 * π / 5 by push_cast; ring, cos_two_pi_div_five_phi]
  have c2 : Real.cos (2 * π * ((2:ℕ):ℝ) * ((1:ℕ):ℝ) / ((5:ℕ):ℝ)) = -(φ / 2) := by
    rw [show 2 * π * ((2:ℕ):ℝ) * ((1:ℕ):ℝ) / ((5:ℕ):ℝ) = 4 * π / 5 by push_cast; ring, cos_four_pi_div_five_phi]
  have l1 : Real.sin (π * ((1:ℕ):ℝ) / ((5:ℕ):ℝ)) = Real.sin (π / 5) := by congr 1; push_cast; ring
  have l2 : Real.sin (π * ((2:ℕ):ℝ) / ((5:ℕ):ℝ)) = φ * Real.sin (π / 5) := by
    rw [← sin_two_pi_div_five]; congr 1; push_cast; ring
  rw [c1, c2, l1, l2]
  have hp := Real.goldenRatio_pos
  have hs := sin_pi_div_five_pos
  rw [Real.log_mul hp.ne' hs.ne']
  have : φ⁻¹ = φ - 1 := phi_inv_eq
  rw [this]
  ring

/-- The same at `p = 2`: `-log sin(π/5) + φ⁻¹ log φ`. -/
theorem gauss_five_logsum_two :
    gaussLogSum 5 2 = -Real.log (Real.sin (π / 5)) + φ⁻¹ * Real.log φ := by
  unfold gaussLogSum
  have hI : Finset.Icc 1 ((5 - 1) / 2) = {1, 2} := by decide
  rw [hI, Finset.sum_pair (by decide)]
  have c1 : Real.cos (2 * π * ((1:ℕ):ℝ) * ((2:ℕ):ℝ) / ((5:ℕ):ℝ)) = -(φ / 2) := by
    rw [show 2 * π * ((1:ℕ):ℝ) * ((2:ℕ):ℝ) / ((5:ℕ):ℝ) = 4 * π / 5 by push_cast; ring, cos_four_pi_div_five_phi]
  have c2 : Real.cos (2 * π * ((2:ℕ):ℝ) * ((2:ℕ):ℝ) / ((5:ℕ):ℝ)) = φ⁻¹ / 2 := by
    rw [show 2 * π * ((2:ℕ):ℝ) * ((2:ℕ):ℝ) / ((5:ℕ):ℝ) = -(2 * π / 5) + 2 * π by push_cast; ring,
      Real.cos_add_two_pi, Real.cos_neg, cos_two_pi_div_five_phi]
  have l1 : Real.sin (π * ((1:ℕ):ℝ) / ((5:ℕ):ℝ)) = Real.sin (π / 5) := by congr 1; push_cast; ring
  have l2 : Real.sin (π * ((2:ℕ):ℝ) / ((5:ℕ):ℝ)) = φ * Real.sin (π / 5) := by
    rw [← sin_two_pi_div_five]; congr 1; push_cast; ring
  rw [c1, c2, l1, l2]
  have hp := Real.goldenRatio_pos
  have hs := sin_pi_div_five_pos
  rw [Real.log_mul hp.ne' hs.ne']
  have h1 : φ⁻¹ = φ - 1 := phi_inv_eq
  have h2 : φ * φ⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  rw [h1] at h2 ⊢
  nlinarith [Real.goldenRatio_sq]

/-- The `log φ` coefficients are `-φ` (p = 1) and `φ⁻¹` (p = 2); Galois conjugation `φ ↦ ψ = -φ⁻¹` carries the first to
the second: `σ(-φ) = -ψ = φ⁻¹`. -/
theorem gauss_five_coefficients_conjugate : -Real.goldenConj = φ⁻¹ := (Real.inv_goldenRatio).symm

/-- **Gauss at q = 5 through `log φ`** (conditional on the named `GaussDigamma`): `ψ(1/5)`. -/
theorem digamma_one_fifth_of_gauss (h : GaussDigamma 5 1) :
    Complex.digamma ((1:ℕ) / (5:ℕ) : ℂ) =
      ((gaussMain 5 1 + (-Real.log (Real.sin (π / 5)) - φ * Real.log φ) : ℝ) : ℂ) := by
  unfold GaussDigamma at h
  rw [gauss_five_logsum_one] at h
  exact h

/-- **Gauss at q = 5 through `log φ`**: `ψ(2/5)`. -/
theorem digamma_two_fifths_of_gauss (h : GaussDigamma 5 2) :
    Complex.digamma ((2:ℕ) / (5:ℕ) : ℂ) =
      ((gaussMain 5 2 + (-Real.log (Real.sin (π / 5)) + φ⁻¹ * Real.log φ) : ℝ) : ℂ) := by
  unfold GaussDigamma at h
  rw [gauss_five_logsum_two] at h
  exact h


/-! ## Part 9 : φ is specific to the icosahedral stage

The harmonics `cos(2πk/n)` of the image sum are rational for `n = 3, 4, 6` (the crystallographic orders; `ℚ(√3)`, `ℚ(√2)` enter
only through the `r`-space coefficients `1/sin(πk/n)` of Part 7) and irrational for `n = 5`, where they are the golden pair.
(`ℚ(cos(2π/n))` has degree `φ_Euler(n)/2`; only `n ∈ {1,2,3,4,6}` are rational, the next being `n = 5, 8, 10, 12`, all
quadratic. Not proved here beyond n = 3, 4, 5, 6.) -/

theorem harmonics_rational_three_four_six :
    (∃ q : ℚ, Real.cos (2 * π / 3) = q) ∧ (∃ q : ℚ, Real.cos (2 * π / 4) = q) ∧ (∃ q : ℚ, Real.cos (2 * π / 6) = q) := by
  refine ⟨⟨-(1/2), ?_⟩, ⟨0, ?_⟩, ⟨1/2, ?_⟩⟩
  · rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; push_cast; ring
  · rw [show 2 * π / 4 = π / 2 by ring, Real.cos_pi_div_two]; simp
  · rw [show 2 * π / 6 = π / 3 by ring, Real.cos_pi_div_three]; push_cast; ring

theorem harmonic_irrational_five : Irrational (Real.cos (2 * π / 5)) ∧ Irrational (Real.cos (4 * π / 5)) := by
  have hφ : Irrational φ := Real.goldenRatio_irrational
  constructor
  · rw [cos_two_pi_div_five_phi]
    simpa using (hφ.inv).div_natCast (m := 2) (by norm_num)
  · rw [cos_four_pi_div_five_phi]
    simpa using (hφ.div_natCast (m := 2) (by norm_num)).neg

end RH.Plans.GoldenDigamma

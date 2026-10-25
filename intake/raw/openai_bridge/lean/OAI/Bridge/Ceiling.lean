import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Where OpenAI's architecture stops (2026-10-20)

The two exponents of OpenAI's probe, with the structural constants as parameters:
* `z₀` — theta gain per unit of completed row length (the pole of `ζ_F(6z)`; `1/6` for the cubic theta);
* `κ` — cross-row cost: a bin of `U^R` rows costs `U^{κR}` (`κ = 1`: rows bounded one by one, as in
  `lem:high-bin`; `κ = 1/2`: square-root cancellation across rows).

Low side (paper eq. 5.10–5.11, `C(s) = s − (1 − z₀) + (½ − z₀) l_x + z₀ ℓ`), with the `M − 1` penalty
of the unmarked row moment (`M = l_x + l_y`):  `σ₀ ≥ 1 − z₀ h + b/12 + P`, `P ≥ (M − 1)/2`, `P ≥ 0`.

High side (`eq:common-high-exponent` at `d = h`):
`E = a(1 − l_y) − (1 − a)ℓ − σ₀ − (δ/2 − q)ℓ + h(κR + δ/2 − z₀)`, `a = (1 + δ)/2`.
Rows whose zeros sit at `a → ½` exist for every row (they are on the line under RH), so `R = 1` there;
the worst amplitude `q = δ/2` gives the *floor* `E₀ = (1 − l_y − ℓ)/2 + h(κ − z₀) − σ₀`, and `E ≥ E₀`
on every floor bin `δ ≥ 0`. Other constraints: small rows `h(17/50 − z₀) ≤ l_y/2` (`lem:outer-row-tails`),
Gram length `l_y ≥ 11b/6` (`prop:probe-low`), prime supply `ℓ ≥ 7h/37` (`physical_slot_widths`).

The marked-moment and rescaled-compensation losses are dropped, so every bound here holds a fortiori
for OpenAI's design. The exact minima were found by an exact rational LP (`ceiling_lp.sage`).
-/

namespace OAI.Bridge.Ceiling

/-- The constraint system of the probe with structural constants `z₀`, `κ`. -/
structure Design (z0 κ zc σ0 lx ly ell b P h : ℝ) : Prop where
  nonneg : 0 ≤ lx ∧ 0 ≤ ly ∧ 0 ≤ ell ∧ 0 ≤ b ∧ 0 ≤ P ∧ 0 ≤ h
  ly_eq : ly = lx + b
  h_eq : h = 1 + ell - lx
  low : 1 - z0 * h + b / 12 + P ≤ σ0
  penalty : (lx + ly - 1) / 2 ≤ P
  high : (1 - ly - ell) / 2 + h * (κ - z0) ≤ σ0
  small_rows : h * (zc - z0) ≤ ly / 2
  gram : 11 * b / 6 ≤ ly
  supply : 7 * h ≤ 37 * ell

/-- The high exponent of one bin, as in the paper (`R` row exponent, `q` mean amplitude). -/
noncomputable def highExponent (z0 κ σ0 ly ell h δ q R : ℝ) : ℝ :=
  (1 + δ) / 2 * (1 - ly) - (1 - δ) / 2 * ell - σ0 - (δ / 2 - q) * ell + h * (κ * R + δ / 2 - z0)

/-- At the critical line (`δ = 0`) with every row counted (`R = 1`) the exponent is the floor. -/
theorem floor_eq (z0 κ σ0 ly ell h : ℝ) :
    highExponent z0 κ σ0 ly ell h 0 0 1 = (1 - ly - ell) / 2 + h * (κ - z0) - σ0 := by
  unfold highExponent; ring

/-- On any floor bin `δ ≥ 0` (all rows, worst amplitude `q = δ/2`) the exponent is at least the floor,
so the `high` constraint is necessary whatever detector floor is chosen. -/
theorem floor_le_bin {z0 κ σ0 ly ell h δ : ℝ} (hδ : 0 ≤ δ) (hly : ly ≤ 1 + ell + h) :
    highExponent z0 κ σ0 ly ell h 0 0 1 ≤ highExponent z0 κ σ0 ly ell h δ (δ / 2) 1 := by
  unfold highExponent
  nlinarith [mul_nonneg hδ (sub_nonneg.mpr hly)]

/-- **Rows bounded one by one (`κ = 1`, OpenAI) stop at `5/6`.** -/
theorem ceiling_rowwise {zc σ0 lx ly ell b P h : ℝ} (D : Design (1 / 6) 1 zc σ0 lx ly ell b P h) :
    5 / 6 ≤ σ0 := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hly, hh, hlow, hpen, hhigh, hsm, hgr, hsup⟩ := D
  nlinarith

/-- **Cancellation only down to the Gauss-sum bias (`κ = 5/6`) stops at `373/496 ≈ 0.752`.** -/
theorem ceiling_bias {σ0 lx ly ell b P h : ℝ} (D : Design (1 / 6) (5 / 6) (17 / 50) σ0 lx ly ell b P h) :
    373 / 496 ≤ σ0 := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hly, hh, hlow, hpen, hhigh, hsm, hgr, hsup⟩ := D
  nlinarith

/-- **Any cross-row cancellation, of any strength `κ`, still stops at `583/832 ≈ 0.701`.**
The proof never uses the high side: the low side, the small rows, the Gram length and the `M − 1`
penalty alone give it. -/
theorem ceiling_any_cancellation {κ σ0 lx ly ell b P h : ℝ}
    (D : Design (1 / 6) κ (17 / 50) σ0 lx ly ell b P h) : 583 / 832 ≤ σ0 := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hly, hh, hlow, hpen, _hhigh, hsm, hgr, hsup⟩ := D
  nlinarith

/-- **The bias wall for every small-row contour: `3/4`.** With cancellation only down to the
Gauss-sum bias (`κ = 5/6`), moving the small-row contour (on `w = ½` the local compensation term
`p^{1−w−6z}` needs only `z > 1/4`) cannot take the boundary below `3/4`; the proof uses no small-row
condition. -/
theorem ceiling_bias_any_contour {zc σ0 lx ly ell b P h : ℝ}
    (D : Design (1 / 6) (5 / 6) zc σ0 lx ly ell b P h) : 3 / 4 ≤ σ0 := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hly, hh, hlow, hpen, hhigh, _hsm, hgr, hsup⟩ := D
  nlinarith

theorem bias_third_attained :
    Design (1 / 6) (5 / 6) (1 / 4) (3 / 4) (1 / 2) (1 / 2) 1 0 0 (3 / 2) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **What `½` needs.** On the low side alone, `σ₀ ≤ ½` forces `z₀·h ≥ ½`: at the cubic theta's
`z₀ = 1/6` a completed theta row of length `h ≥ 3`. -/
theorem half_needs_long_rows {z0 σ0 b P h : ℝ} (hb : 0 ≤ b) (hP : 0 ≤ P)
    (hlow : 1 - z0 * h + b / 12 + P ≤ σ0) (hhalf : σ0 ≤ 1 / 2) : 1 / 2 ≤ z0 * h := by
  linarith

theorem half_needs_three {σ0 b P h : ℝ} (hb : 0 ≤ b) (hP : 0 ≤ P)
    (hlow : 1 - 1 / 6 * h + b / 12 + P ≤ σ0) (hhalf : σ0 ≤ 1 / 2) : 3 ≤ h := by
  linarith

/-- The small-row condition caps the row length by the dual length: with `z₀ = 1/6`,
`h ≤ (75/26) l_y`. -/
theorem small_rows_cap {ly h : ℝ} (hsm : h * (17 / 50 - 1 / 6) ≤ ly / 2) : h ≤ 75 / 26 * ly := by
  linarith

/-- The ceilings are attained (exact LP optima), so they are the true minima of this system. -/
theorem rowwise_attained : Design (1 / 6) 1 (17 / 50) (5 / 6) (1 / 2) (1 / 2) (1 / 2) 0 0 1 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem bias_attained :
    Design (1 / 6) (5 / 6) (17 / 50) (373 / 496) (59 / 124) (65 / 124) (245 / 248) (3 / 62) 0 (375 / 248) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem any_attained :
    Design (1 / 6) 0 (17 / 50) (583 / 832) (5 / 16) (11 / 16) (539 / 416) (3 / 8) 0 (825 / 416) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

end OAI.Bridge.Ceiling

#print axioms OAI.Bridge.Ceiling.floor_le_bin
#print axioms OAI.Bridge.Ceiling.ceiling_rowwise
#print axioms OAI.Bridge.Ceiling.ceiling_bias
#print axioms OAI.Bridge.Ceiling.ceiling_any_cancellation
#print axioms OAI.Bridge.Ceiling.ceiling_bias_any_contour
#print axioms OAI.Bridge.Ceiling.half_needs_three
#print axioms OAI.Bridge.Ceiling.any_attained

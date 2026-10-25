import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Order.MinMax

/-!
# The thesis's teeth with the motive-moved contour (2026-10-20)

`TeethFit.TeethDesign` with the small-row contour `z_c` as a parameter (OpenAI: `17/50`;
`Bridge.LowContour` continues OpenAI's unramified product down to `Re z > 7/40`, given the
motive's continuation). The inputs are the teeth's floor cancellation `κ_f` and counts `c`.

* `teeth_fit_openai_contour`: at `z_c = 17/50` both teeth inputs fit at `2455/3328 ≈ 0.738`
  (the exact LP optimum; `TeethFit` proved `3/4`).
* `teeth_fit_low_contour`: at `z_c = 7/40` they fit at `29/40 = 0.725`.
* `teeth_wall`: `29/40` is a wall for **every** contour `z_c`, every floor cancellation `κ_f`, every
  floor `δ_f ≤ 5/6` and all counts `c ≥ 6/5`. Five constraints give it: the low side, the `M − 1`
  penalty, the marked-moment loss `(1 + ℓ − 2M)/8`, the Gram length, and the top bin `δ = 5/6`.

So once the contour has moved, the teeth inputs are no longer binding. The marked moment, the
penalty and the top bin are.

**Correction (same day).** `Design`'s marked loss `(1 + ℓ − 2M)/8` takes the active mark length
`z_a = 0` in OpenAI's row-norm bound (paper eq. 5.3–5.4, from `lem:reflected-energy`):
energy `≤ M' + (1 + ℓ' + 2z_a − 2M')/4`. The paper itself bounds `z_a ≤ ℓ'`, which gives
`(1 + 3ℓ − 2M)/8` at the empty rescaled subset. With that loss, `low_side_wall` below shows
`σ₀ ≥ 31/36` from the low side alone, whatever the high-side inputs. So the fits above
(`2455/3328`, `29/40`) hold only if the row norm can be proved with `z_a = 0`.
-/

namespace OAI.Bridge.TeethContour

noncomputable def highE (σ0 ly ell h δ q R κ : ℝ) : ℝ :=
  (1 + δ) / 2 * (1 - ly) - (1 - δ) / 2 * ell - σ0 - (δ / 2 - q) * ell + h * (κ * R + δ / 2 - 1 / 6)

/-- `TeethFit.TeethDesign` with the small-row contour `zc` as a parameter. -/
structure Design (zc κf c δf σ0 lx ly ell b P Pm h : ℝ) : Prop where
  nonneg : 0 ≤ lx ∧ 0 ≤ ly ∧ 0 ≤ ell ∧ 0 ≤ b ∧ 0 ≤ P ∧ 0 ≤ Pm ∧ 0 ≤ h
  ly_eq : ly = lx + b
  h_eq : h = 1 + ell - lx
  low : 1 - h / 6 + b / 12 + P + Pm ≤ σ0
  penalty : (lx + ly - 1) / 2 ≤ P
  marked : (1 + ell - 2 * (lx + ly)) / 8 ≤ Pm
  small_rows : h * (zc - 1 / 6) ≤ ly / 2
  gram : 11 * b / 6 ≤ ly
  supply : 7 * h ≤ 37 * ell
  floor : ∀ q : ℝ, 0 ≤ q → q ≤ δf / 2 → highE σ0 ly ell h δf q 1 κf ≤ 0
  bins : ∀ δ q : ℝ, δf ≤ δ → δ ≤ 5 / 6 → 0 ≤ q → q ≤ δ / 2 →
    highE σ0 ly ell h δ q (max 0 (1 - c * δ)) 1 ≤ 0

/-- **Teeth with the motive-moved contour fit at `29/40`.** -/
theorem teeth_fit_low_contour :
    Design (7 / 40) (1 / 2) 2 (1 / 4) (29 / 40) (5 / 16) (11 / 16) (8 / 5) (3 / 8) 0 (3 / 40)
      (183 / 80) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · intro q hq0 hq1
    unfold highE
    nlinarith
  · intro δ q hδ1 hδ2 hq0 hq1
    unfold highE
    rcases le_total (1 - 2 * δ) 0 with h | h
    · rw [max_eq_left h]
      nlinarith
    · rw [max_eq_right h]
      nlinarith

/-- **Teeth at OpenAI's own contour fit at `2455/3328`** (the LP optimum there). -/
theorem teeth_fit_openai_contour :
    Design (17 / 50) (1 / 2) 2 (1 / 5) (2455 / 3328) (5 / 16) (11 / 16) (539 / 416) (3 / 8) 0
      (123 / 3328) (825 / 416) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · intro q hq0 hq1
    unfold highE
    nlinarith
  · intro δ q hδ1 hδ2 hq0 hq1
    unfold highE
    rcases le_total (1 - 2 * δ) 0 with h | h
    · rw [max_eq_left h]
      nlinarith
    · rw [max_eq_right h]
      nlinarith

/-- **The wall after the contour move: `29/40`.** It holds for every contour, every floor
cancellation and all counts `c ≥ 6/5`. -/
theorem teeth_wall {zc κf c δf σ0 lx ly ell b P Pm h : ℝ} (hc : 6 / 5 ≤ c) (hδf : δf ≤ 5 / 6)
    (D : Design zc κf c δf σ0 lx ly ell b P Pm h) : 29 / 40 ≤ σ0 := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hly, hh, hlow, hpen, hmk, _hsm, hgr, _hsup, _hfl, hbins⟩ := D
  have top := hbins (5 / 6) (5 / 12) hδf le_rfl (by norm_num) (by norm_num)
  have hR : max 0 (1 - c * (5 / 6)) = 0 := max_eq_left (by linarith)
  rw [hR] at top
  unfold highE at top
  linarith

/-- **The low-side wall with the paper's row-norm loss: `31/36`.** Only the low side, the
`M − 1` penalty and the row-norm loss `(1 + 3ℓ − 2M)/8` (paper eq. 5.3–5.4 with `z_a ≤ ℓ'`) are
used. No high-side input (floor cancellation, counts, cross-row cancellation) and no small-row
contour enters. -/
theorem low_side_wall {σ0 lx ly ell b P Pm h : ℝ} (hly : ly = lx + b)
    (hh : h = 1 + ell - lx) (hlow : 1 - h / 6 + b / 12 + P + Pm ≤ σ0)
    (hpen : (lx + ly - 1) / 2 ≤ P) (hP : 0 ≤ P) (hPm : 0 ≤ Pm)
    (hmk : (1 + 3 * ell - 2 * (lx + ly)) / 8 ≤ Pm) : 31 / 36 ≤ σ0 := by
  subst hly hh
  linarith

/-- `31/36` is attained: `l_x = 5/16`, `l_y = 11/16`, `ℓ = 1/3`, `b = 3/8`, `h = 49/48`, with no
penalty and no row-norm loss. -/
theorem low_side_wall_attained :
    1 - (49 / 48 : ℝ) / 6 + (3 / 8) / 12 + 0 + 0 = 31 / 36 ∧
      ((5 / 16 : ℝ) + 11 / 16 - 1) / 2 ≤ 0 ∧ (1 + 3 * (1 / 3 : ℝ) - 2 * (5 / 16 + 11 / 16)) / 8 ≤ 0 ∧
      (49 / 48 : ℝ) = 1 + 1 / 3 - 5 / 16 ∧ 11 * (3 / 8 : ℝ) / 6 ≤ 11 / 16 := by
  norm_num

/-- OpenAI's own geometry (`l_x = 17/48`, `l_y = 23/48`, `ℓ = 1/6`, `b = 1/8`, `h = 13/16`) gives
exactly `7/8` on the low side, with either form of the row-norm loss. -/
theorem openai_geometry_low :
    1 - (13 / 16 : ℝ) / 6 + (1 / 8) / 12 = 7 / 8 ∧ (13 / 16 : ℝ) = 1 + 1 / 6 - 17 / 48 ∧
      (1 + 3 * (1 / 6 : ℝ) - 2 * (17 / 48 + 23 / 48)) / 8 ≤ 0 ∧ ((17 / 48 : ℝ) + 23 / 48 - 1) / 2 ≤ 0 := by
  norm_num

end OAI.Bridge.TeethContour

#print axioms OAI.Bridge.TeethContour.teeth_fit_low_contour
#print axioms OAI.Bridge.TeethContour.teeth_fit_openai_contour
#print axioms OAI.Bridge.TeethContour.teeth_wall
#print axioms OAI.Bridge.TeethContour.low_side_wall

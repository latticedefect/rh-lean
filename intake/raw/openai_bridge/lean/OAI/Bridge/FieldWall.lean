import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The low-side wall as a function of the theta gain, and √2, √3, √5 together (2026-10-20)

OpenAI's theta gain `z₀ = 1/6` is the pole of `ζ_F^S(6z)`, from the weight `q_a^{−6z}` of the
sextic index (paper l. 3811, 4045). The 6 is the order of the sextic residue symbols over
`ℚ(√−3)` (paper l. 651, `F(a^{1/6})/F`). With `n`-th power symbols the same weight gives
`z₀ = 1/n`, and the field must contain the `n`-th roots of unity. Carrying `√2`, `√3` and
`√5` at once needs `8, 12, 5 ∣ n`, so `n = 120` over `ℚ(ζ₁₂₀)`.

`theta_gain_wall` keeps OpenAI's other low-side constraints fixed (Gram cost `b/12`, the
`M − 1` penalty, and the row-norm loss `(1 + 3ℓ − 2M)/8` of paper eq. 5.3–5.4). Under those,
`σ₀ ≥ 1 − 5z₀/6` for every `0 ≤ z₀ ≤ 1/6`.

* `openai_sextic`: `z₀ = 1/6` gives `31/36`.
* `all_three`: `z₀ = 1/120` (√2, √3, √5 together) gives `σ₀ ≥ 143/144`.
* `golden_only`: `z₀ = 1/10` (`ℚ(ζ₅)`, √5) gives `11/12`.
* `sqrt_two_only`: `z₀ = 1/8` (`ℚ(ζ₈)`, √2) gives `43/48`.

So, in OpenAI's mechanism, combining the three fields in one residue-symbol field raises the wall
from `31/36` towards `1`. The other constants are sextic-derived and are held fixed here; in a
real `n`-th power architecture they would change too.
-/

namespace OAI.Bridge.FieldWall

/-- **The low-side wall at theta gain `z₀ ∈ [0, 1/6]`: `σ₀ ≥ 1 − 5z₀/6`.** -/
theorem theta_gain_wall {z0 σ0 lx ly ell b P Pm h : ℝ} (hz0 : 0 ≤ z0) (hz1 : z0 ≤ 1 / 6)
    (hb : 0 ≤ b) (hP : 0 ≤ P) (hPm : 0 ≤ Pm) (hly : ly = lx + b) (hh : h = 1 + ell - lx)
    (hlow : 1 - z0 * h + b / 12 + P + Pm ≤ σ0) (hpen : (lx + ly - 1) / 2 ≤ P)
    (hmk : (1 + 3 * ell - 2 * (lx + ly)) / 8 ≤ Pm) : 1 - 5 * z0 / 6 ≤ σ0 := by
  subst hly hh
  have e1 : 8 * z0 / 3 * ((1 + 3 * ell - 2 * (lx + (lx + b))) / 8) ≤ 8 * z0 / 3 * Pm :=
    mul_le_mul_of_nonneg_left hmk (by linarith)
  have e2 : z0 / 3 * ((lx + (lx + b) - 1) / 2) ≤ z0 / 3 * P :=
    mul_le_mul_of_nonneg_left hpen (by linarith)
  have e3 : 0 ≤ (1 - 8 * z0 / 3) * Pm := mul_nonneg (by linarith) hPm
  have e4 : 0 ≤ (1 - z0 / 3) * P := mul_nonneg (by linarith) hP
  have e5 : 0 ≤ (1 / 12 - z0 / 2) * b := mul_nonneg (by linarith) hb
  nlinarith

theorem openai_sextic {σ0 lx ly ell b P Pm h : ℝ} (hb : 0 ≤ b) (hP : 0 ≤ P) (hPm : 0 ≤ Pm)
    (hly : ly = lx + b) (hh : h = 1 + ell - lx) (hlow : 1 - 1 / 6 * h + b / 12 + P + Pm ≤ σ0)
    (hpen : (lx + ly - 1) / 2 ≤ P) (hmk : (1 + 3 * ell - 2 * (lx + ly)) / 8 ≤ Pm) :
    31 / 36 ≤ σ0 := by
  have := theta_gain_wall (by norm_num) le_rfl hb hP hPm hly hh hlow hpen hmk
  linarith

/-- **√2, √3 and √5 in one field (`ℚ(ζ₁₂₀)`, `z₀ = 1/120`): `σ₀ ≥ 143/144`.** -/
theorem all_three {σ0 lx ly ell b P Pm h : ℝ} (hb : 0 ≤ b) (hP : 0 ≤ P) (hPm : 0 ≤ Pm)
    (hly : ly = lx + b) (hh : h = 1 + ell - lx) (hlow : 1 - 1 / 120 * h + b / 12 + P + Pm ≤ σ0)
    (hpen : (lx + ly - 1) / 2 ≤ P) (hmk : (1 + 3 * ell - 2 * (lx + ly)) / 8 ≤ Pm) :
    143 / 144 ≤ σ0 := by
  have := theta_gain_wall (by norm_num) (by norm_num) hb hP hPm hly hh hlow hpen hmk
  linarith

theorem golden_only {σ0 lx ly ell b P Pm h : ℝ} (hb : 0 ≤ b) (hP : 0 ≤ P) (hPm : 0 ≤ Pm)
    (hly : ly = lx + b) (hh : h = 1 + ell - lx) (hlow : 1 - 1 / 10 * h + b / 12 + P + Pm ≤ σ0)
    (hpen : (lx + ly - 1) / 2 ≤ P) (hmk : (1 + 3 * ell - 2 * (lx + ly)) / 8 ≤ Pm) :
    11 / 12 ≤ σ0 := by
  have := theta_gain_wall (by norm_num) (by norm_num) hb hP hPm hly hh hlow hpen hmk
  linarith

theorem sqrt_two_only {σ0 lx ly ell b P Pm h : ℝ} (hb : 0 ≤ b) (hP : 0 ≤ P) (hPm : 0 ≤ Pm)
    (hly : ly = lx + b) (hh : h = 1 + ell - lx) (hlow : 1 - 1 / 8 * h + b / 12 + P + Pm ≤ σ0)
    (hpen : (lx + ly - 1) / 2 ≤ P) (hmk : (1 + 3 * ell - 2 * (lx + ly)) / 8 ≤ Pm) :
    43 / 48 ≤ σ0 := by
  have := theta_gain_wall (by norm_num) (by norm_num) hb hP hPm hly hh hlow hpen hmk
  linarith

end OAI.Bridge.FieldWall

#print axioms OAI.Bridge.FieldWall.theta_gain_wall
#print axioms OAI.Bridge.FieldWall.all_three

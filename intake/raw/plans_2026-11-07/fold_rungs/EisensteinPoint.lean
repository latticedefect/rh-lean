import Mathlib
import Definitions.Def_RH_Triangle_FoldOrbits
import Definitions.Def_RH_Triangle_HornWick
import Theorems.Thm_RH_FoldOrbits_rh_of_rungDefinite
import Theorems.Thm_RH_FoldOrbits_rungDefinite_of_rh
import Theorems.Thm_RH_HornWick_Cusp_ladderS_tendsto
import Theorems.Thm_RH_HornWick_Cusp_ladderS_lt_four
import Theorems.Thm_RH_HornWick_Cusp_ladderS_four
import Theorems.Thm_RH_HornWick_Cusp_ladderS_five
import Theorems.Thm_RH_HornWick_Cusp_ladderS_six

/-!
# The rungs are Eisenstein points

The rung function `M_D(w) = ζ(w) ζ(w − D/2 + 1)` is the Hecke `L`-function of the Eisenstein series `E(·, s)` at the real
point `s = D/4`, `L(E_s, w) = ζ(w + s − ½) ζ(w − s + ½)`, shifted so that the rung's midline `Re w = D/4` is the central
line `Re w = ½`. So a rung is definite exactly when the Eisenstein `L`-function at `s = D/4` has no zero on its central
line, and RH is that statement at every `s = D/4`, `D ∈ (2, 4]`. The Eisenstein point runs from the photon `s = 1`
(Casimir `0`) at rung `4` toward `s = ½` (Casimir `¼`) at rung `2`. The order-`n` corner of the triangle ladder sits at rung
`4 cos²(π/n)`: the square of the cusp width `2 cos(π/n)` of the Hecke group of order `n`; order `4` at rung `2`, order `5`
at `φ²`, order `6` at `3`, order `8` (Bolza) at `2 + √2`, the cusp (`n → ∞`) at rung `4`.
-/

open Complex RH.FoldOrbits

namespace RH.EisensteinPoint

/-- The Hecke `L`-function of the Eisenstein series `E(·, s)`: `L(E_s, w) = ζ(w + s − ½) ζ(w − s + ½)`. -/
noncomputable def eisL (s w : ℂ) : ℂ := riemannZeta (w + s - 1 / 2) * riemannZeta (w - s + 1 / 2)

/-- **The rung function is the Eisenstein `L`-function at `s = D/4`**, shifted by `½ − D/4`. -/
theorem rungM_eq_eisL (D : ℝ) (w : ℂ) : rungM D w = eisL ((D : ℂ) / 4) (w - (D : ℂ) / 4 + 1 / 2) := by
  unfold rungM eisL
  congr 1 <;> congr 1 <;> ring

/-- **A rung is definite exactly when the Eisenstein `L`-function at `s = D/4` has no zero on its central line.** -/
theorem rungDefinite_iff_eisL (D : ℝ) :
    RungDefinite D ↔ ∀ t : ℝ, eisL ((D : ℂ) / 4) (1 / 2 + t * I) ≠ 0 := by
  unfold RungDefinite
  refine forall_congr' fun t => ?_
  rw [rungM_eq_eisL]
  have : (D : ℂ) / 4 + t * I - (D : ℂ) / 4 + 1 / 2 = 1 / 2 + t * I := by ring
  rw [this]

/-- **RH at the Eisenstein points.** RH holds exactly when, for every `D ∈ (2, 4]`, the Eisenstein `L`-function at the real
point `s = D/4` has no zero on its central line. -/
theorem rh_iff_eisenstein_points :
    RiemannHypothesis ↔ ∀ D : ℝ, 2 < D → D ≤ 4 → ∀ t : ℝ, eisL ((D : ℂ) / 4) (1 / 2 + t * I) ≠ 0 := by
  constructor
  · intro hRH D h2 h4
    exact (rungDefinite_iff_eisL D).1 (rungDefinite_of_rh hRH h2 h4)
  · intro h
    exact rh_of_rungDefinite fun D h2 h4 => (rungDefinite_iff_eisL D).2 (h D h2 h4)

/-- The Casimir `s(1 − s)` of the Eisenstein point `s = D/4`. -/
noncomputable def eisCasimir (D : ℝ) : ℝ := D / 4 * (1 - D / 4)

/-- At rung `4` the Eisenstein point is the photon `s = 1`, Casimir `0`. -/
theorem eisCasimir_four : eisCasimir 4 = 0 := by norm_num [eisCasimir]

/-- At rung `2` the Eisenstein point is `s = ½`, Casimir `¼`. -/
theorem eisCasimir_two : eisCasimir 2 = 1 / 4 := by norm_num [eisCasimir]

/-- On the rungs `D ∈ (2, 4]` the Casimir of the Eisenstein point lies in `[0, ¼)`: the complementary series. -/
theorem eisCasimir_mem {D : ℝ} (h2 : 2 < D) (h4 : D ≤ 4) : 0 ≤ eisCasimir D ∧ eisCasimir D < 1 / 4 := by
  unfold eisCasimir
  constructor <;> nlinarith

/-- The cusp width `2 cos(π/q)` of the Hecke triangle group of order `q`. -/
noncomputable def heckeWidth (q : ℕ) : ℝ := 2 * Real.cos (Real.pi / q)

/-- **The order-`n` corner sits at rung `4 cos²(π/n)`**, the square of the Hecke cusp width. -/
theorem heckeWidth_sq (q : ℕ) : heckeWidth q ^ 2 = RH.HornWick.Cusp.ladderS q := by
  unfold heckeWidth RH.HornWick.Cusp.ladderS
  ring

/-- The Eisenstein point of the order-`n` rung is `s = cos²(π/n)`. -/
theorem ladder_eisPoint (n : ℕ) : RH.HornWick.Cusp.ladderS n / 4 = Real.cos (Real.pi / n) ^ 2 := by
  unfold RH.HornWick.Cusp.ladderS
  ring

/-- The Casimir of the order-`n` rung's Eisenstein point is `sin²(2π/n)/4`. -/
theorem ladder_eisCasimir (n : ℕ) :
    eisCasimir (RH.HornWick.Cusp.ladderS n) = Real.sin (2 * (Real.pi / n)) ^ 2 / 4 := by
  unfold eisCasimir RH.HornWick.Cusp.ladderS
  rw [Real.sin_two_mul]
  have h := Real.sin_sq_add_cos_sq (Real.pi / n)
  have hs : Real.sin (Real.pi / n) ^ 2 = 1 - Real.cos (Real.pi / n) ^ 2 := by linarith
  rw [mul_pow, mul_pow, hs]
  ring

/-- Order `4` sits at rung `2`, the critical line. -/
theorem ladder_four : RH.HornWick.Cusp.ladderS 4 = 2 := RH.HornWick.Cusp.ladderS_four

/-- Order `5` sits at rung `φ²`. -/
theorem ladder_five : RH.HornWick.Cusp.ladderS 5 = Real.goldenRatio ^ 2 := RH.HornWick.Cusp.ladderS_five

/-- Order `6` sits at rung `3`. -/
theorem ladder_six : RH.HornWick.Cusp.ladderS 6 = 3 := RH.HornWick.Cusp.ladderS_six

/-- Order `8` (the Bolza curve, `(2,3,8)`) sits at rung `2 + √2`. -/
theorem ladder_eight : RH.HornWick.Cusp.ladderS 8 = 2 + Real.sqrt 2 := by
  unfold RH.HornWick.Cusp.ladderS
  have h8 : Real.pi / ((8 : ℕ) : ℝ) = Real.pi / 8 := by push_cast; ring
  rw [h8, Real.cos_sq, show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  ring

/-- The cusp, order `n → ∞`, sits at rung `4`. -/
theorem ladder_cusp : Filter.Tendsto RH.HornWick.Cusp.ladderS Filter.atTop (nhds 4) :=
  RH.HornWick.Cusp.ladderS_tendsto

/-- Every order `n ≥ 5` sits strictly between rung `2` and rung `4`. -/
theorem ladder_mem_rungs {n : ℕ} (hn : 5 ≤ n) :
    2 < RH.HornWick.Cusp.ladderS n ∧ RH.HornWick.Cusp.ladderS n < 4 := by
  refine ⟨?_, RH.HornWick.Cusp.ladderS_lt_four (by omega)⟩
  unfold RH.HornWick.Cusp.ladderS
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlt : Real.pi / n < Real.pi / 4 := by
    apply div_lt_div_of_pos_left Real.pi_pos (by norm_num)
    exact_mod_cast (show 4 < n by omega)
  have hpos : 0 < Real.pi / n := div_pos Real.pi_pos hnpos
  have hcos : Real.cos (Real.pi / 4) < Real.cos (Real.pi / n) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hpos.le (by linarith [Real.pi_pos]) hlt
  rw [Real.cos_pi_div_four] at hcos
  have hs : Real.sqrt 2 / 2 > 0 := by positivity
  have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [sq_nonneg (Real.cos (Real.pi / n) - Real.sqrt 2 / 2)]

/-- **The order-`n` rung is definite exactly when the Eisenstein `L`-function at `s = cos²(π/n)` has no zero on its
central line.** -/
theorem ladder_rungDefinite_iff (n : ℕ) :
    RungDefinite (RH.HornWick.Cusp.ladderS n) ↔
      ∀ t : ℝ, eisL ((Real.cos (Real.pi / n) ^ 2 : ℝ) : ℂ) (1 / 2 + t * I) ≠ 0 := by
  rw [rungDefinite_iff_eisL]
  have : ((RH.HornWick.Cusp.ladderS n : ℝ) : ℂ) / 4 = ((Real.cos (Real.pi / n) ^ 2 : ℝ) : ℂ) := by
    rw [← ladder_eisPoint]; push_cast; ring
  rw [this]

end RH.EisensteinPoint

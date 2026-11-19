-- VENDORED from intake/raw/plans_2026-11-16/thesis_holonomy/HorizonWindow.lean@1493f853f (whole file, sealed as it is; source sha256 1ecd78defb53fdff6152d8e309fc9b2520a70ee67eacff03c8b4411ff986bda2): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Vendor.Whole.Nov16.HawkingPage

/-!
# The fold rungs on the temperature curve of the black hole at the place 2

At a prime `p`, the Hecke factor of a mode with spectral parameter `s` is `1 − (p^s + p^(1−s)) t + p t²`, with roots
`p^(−s)` and `p^(s−1)`, the two horizons. At `p = 2` it is the horizon equation `2ρ² − (2πRT) ρ + 1 = 0` of the
Schwarzschild black hole in five-dimensional anti-de Sitter space, with temperature `2πRT = 2^s + 2^(1−s)`: the
minimum temperature `2√2` is where the two horizons coincide (`Re s = ½`), and the Hawking–Page temperature `3` is
`s = 1`.

Rung `D` is definite when the rung function `ζ(w) ζ(w − D/2 + 1)` has no zero on the line `Re w = D/4`, so its
spectral parameter is `D/4` and its temperature is `rungTemp D = 2^(D/4) + 2^(1−D/4)`. The rungs strictly between the
two temperatures are exactly those with `0 < D < 4` and `D ≠ 2`: the range `2 < D < 4` and its mirror image
(`window_iff`).

Doors: `rh_iff_window_rungs`, RH iff every rung in that window is definite, on `RH.KerrComplexTime.rh_iff_corner`,
`RH.FoldOrbits.rungDefinite_four` and `RH.HawkingPage.rungDefinite_reflect`; and `rh_iff_zero_horizons_coincide`, RH
said per zero: every nontrivial zero's two horizons at the place 2 have the same modulus. Both are on the Kerr /
scattering route.
-/

namespace RH.HorizonWindow

open Real

/-- At any `p > 0`, the Hecke factor `1 − (p^s + p^(1−s)) t + p t²` of a mode with spectral parameter `s` splits as
`(1 − p^s t)(1 − p^(1−s) t)`, with roots the two horizons `p^(−s)` and `p^(s−1)`. On the Kerr / scattering route: the
horizon equation behind the doors `rh_iff_window_rungs` and `rh_iff_zero_horizons_coincide`. -/
theorem hecke_factor_split {p : ℝ} (hp : 0 < p) (s t : ℂ) :
    1 - ((p : ℂ) ^ s + (p : ℂ) ^ (1 - s)) * t + p * t ^ 2 =
      (1 - (p : ℂ) ^ s * t) * (1 - (p : ℂ) ^ (1 - s) * t) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h : (p : ℂ) ^ s * (p : ℂ) ^ (1 - s) = p := by
    rw [← Complex.cpow_add _ _ hp0]; simp
  linear_combination (-(t ^ 2)) * h

/-- At any `p > 1`, the two horizons `p^(−s)` and `p^(s−1)` of a mode have the same modulus exactly when `Re s = ½`.
On the Kerr / scattering route (the door `rh_iff_zero_horizons_coincide`). -/
theorem horizons_coincide_iff {p : ℝ} (hp : 1 < p) (s : ℂ) :
    ‖(p : ℂ) ^ (-s)‖ = ‖(p : ℂ) ^ (s - 1)‖ ↔ s.re = 1 / 2 := by
  have hp0 : 0 < p := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
  constructor
  · intro h
    have a := (Real.rpow_le_rpow_left_iff hp).mp h.le
    have b := (Real.rpow_le_rpow_left_iff hp).mp h.ge
    simp only [Complex.neg_re, Complex.sub_re, Complex.one_re] at a b
    linarith
  · intro h
    simp only [Complex.neg_re, Complex.sub_re, Complex.one_re, h]; norm_num

/-- **RH, per zero**: RH holds iff every zero `s ≠ 1` of `ζ` that is not a trivial zero `−2(n + 1)` has its two
horizons `2^(−s)` and `2^(s−1)` of the same modulus. On the Kerr / scattering route: RH said at each zero, at the
place 2. -/
theorem rh_iff_zero_horizons_coincide :
    RiemannHypothesis ↔ ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      ‖((2 : ℝ) : ℂ) ^ (-s)‖ = ‖((2 : ℝ) : ℂ) ^ (s - 1)‖ := by
  unfold RiemannHypothesis
  constructor
  · intro h s hs hn h1
    exact (horizons_coincide_iff (by norm_num) s).mpr (h s hs hn h1)
  · intro h s hs hn h1
    exact (horizons_coincide_iff (by norm_num) s).mp (h s hs hn h1)

/-- The temperature `2πRT` of rung `D` at the place 2: `2^(D/4) + 2^(1−D/4)`, the adjacency eigenvalue
`2^s + 2^(1−s)` of the 3-regular tree at the spectral parameter `s = D/4`. On the Kerr / scattering route (the door
`rh_iff_window_rungs`). -/
noncomputable def rungTemp (D : ℝ) : ℝ := (2 : ℝ) ^ (D / 4) + (2 : ℝ) ^ (1 - D / 4)

/-- The temperature of rung `D` is `u + 2/u` with `u = 2^(D/4)`. On the Kerr / scattering route (the door
`rh_iff_window_rungs`). -/
theorem rungTemp_eq (D : ℝ) : rungTemp D = (2 : ℝ) ^ (D / 4) + 2 / (2 : ℝ) ^ (D / 4) := by
  unfold rungTemp
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]

/-- The mirror `D ↦ 4 − D`, the exchange of the small and the large black hole, keeps the temperature:
`rungTemp (4 − D) = rungTemp D`. On the Kerr / scattering route (the door `rh_iff_window_rungs`). -/
theorem rungTemp_reflect (D : ℝ) : rungTemp (4 - D) = rungTemp D := by
  unfold rungTemp
  rw [show (4 - D) / 4 = 1 - D / 4 by ring, show 1 - (1 - D / 4) = D / 4 by ring, add_comm]

/-- The photon rung `D = 4` is at the Hawking–Page temperature: `rungTemp 4 = 3`. On the Kerr / scattering route (the
door `rh_iff_window_rungs`). -/
theorem rungTemp_four : rungTemp 4 = 3 := by
  unfold rungTemp; norm_num

/-- A rung is below the Hawking–Page temperature, `rungTemp D < 3`, exactly when `0 < D < 4`. On the Kerr /
scattering route (the door `rh_iff_window_rungs`). -/
theorem rungTemp_lt_three_iff (D : ℝ) : rungTemp D < 3 ↔ 0 < D ∧ D < 4 := by
  rw [rungTemp_eq]
  set u : ℝ := (2 : ℝ) ^ (D / 4) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : 1 < u ↔ 0 < D := by
    rw [hu, show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by simp,
      Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
    constructor <;> intro h <;> linarith
  have h2 : u < 2 ↔ D < 4 := by
    rw [hu]
    conv_lhs => rw [show (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) by simp]
    rw [show ((2 : ℝ) ^ (1 : ℝ)) ^ (D / 4) = (2 : ℝ) ^ (D / 4) by simp,
      Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
    constructor <;> intro h <;> linarith
  rw [← h1, ← h2]
  have key : u + 2 / u < 3 ↔ (u - 1) * (u - 2) < 0 := by
    rw [show u + 2 / u = (u ^ 2 + 2) / u by field_simp, div_lt_iff₀ hu0]
    constructor <;> intro h <;> nlinarith
  rw [key]
  constructor
  · intro h
    constructor <;> nlinarith [mul_pos hu0 hu0]
  · rintro ⟨a, b⟩
    nlinarith

/-- A rung is above the minimum temperature `2√2`, where the two horizons coincide, exactly when `D ≠ 2`. On the
Kerr / scattering route (the door `rh_iff_window_rungs`). -/
theorem minTemp_lt_rungTemp_iff (D : ℝ) : 2 * √2 < rungTemp D ↔ D ≠ 2 := by
  rw [rungTemp_eq]
  set u : ℝ := (2 : ℝ) ^ (D / 4) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have huD : u = √2 ↔ D = 2 := by
    rw [hu, Real.sqrt_eq_rpow]
    constructor
    · intro h
      have a := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h.le
      have b := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h.ge
      linarith
    · intro h; rw [h]; norm_num
  have key : 2 * √2 < u + 2 / u ↔ u ≠ √2 := by
    rw [show u + 2 / u = (u ^ 2 + 2) / u by field_simp, lt_div_iff₀ hu0]
    constructor
    · intro h e; rw [e] at h; nlinarith [hs]
    · intro h
      have hne : u - √2 ≠ 0 := sub_ne_zero.mpr h
      have : 0 < (u - √2) ^ 2 := by positivity
      nlinarith [this, hs]
  rw [key]; exact not_congr huD

/-- **The window is the range `2 < D < 4` and its mirror**: a rung is strictly between the minimum temperature and the
Hawking–Page temperature exactly when `0 < D < 4` and `D ≠ 2`. On the Kerr / scattering route (the door
`rh_iff_window_rungs`). -/
theorem window_iff (D : ℝ) : (2 * √2 < rungTemp D ∧ rungTemp D < 3) ↔ (0 < D ∧ D < 4 ∧ D ≠ 2) := by
  rw [minTemp_lt_rungTemp_iff, rungTemp_lt_three_iff]; tauto

/-- **RH is the window**: RH holds iff every rung strictly between the minimum black-hole temperature `2√2` and the
Hawking–Page temperature `3` is definite. The rung at the Hawking–Page temperature, `D = 4`, is definite
(`RH.FoldOrbits.rungDefinite_four`), and the rung at the minimum temperature, `D = 2`, has the critical line as its
line. On the Kerr / scattering route: the door through `RH.KerrComplexTime.rh_iff_corner`. -/
theorem rh_iff_window_rungs :
    RiemannHypothesis ↔
      ∀ D : ℝ, 2 * √2 < rungTemp D → rungTemp D < 3 → RH.FoldOrbits.RungDefinite D := by
  constructor
  · intro hRH D h1 h2
    obtain ⟨h0, h4, hne⟩ := (window_iff D).mp ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact (RH.HawkingPage.rungDefinite_reflect D).mp
        (RH.KerrComplexTime.rh_iff_corner.mp hRH (4 - D) (by linarith) (by linarith))
    · exact RH.KerrComplexTime.rh_iff_corner.mp hRH D h h4.le
  · intro h
    refine RH.KerrComplexTime.rh_iff_corner.mpr fun D h2 h4 => ?_
    rcases h4.lt_or_eq with h4 | rfl
    · exact h D ((window_iff D).mpr ⟨by linarith, h4, by linarith⟩).1
        ((window_iff D).mpr ⟨by linarith, h4, by linarith⟩).2
    · exact RH.FoldOrbits.rungDefinite_four

end RH.HorizonWindow

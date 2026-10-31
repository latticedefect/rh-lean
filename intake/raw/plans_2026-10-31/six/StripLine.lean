import Architect
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_Lam
import Theorems.Thm_RH_CMStrip_completed_swap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# `RH.CMStrip.StripLevel.Lam_re_im_on_line` (2026-10-31)
The level coefficients are real, so `θ_S` is real; `θ_D(y) = −θ_S(1/y)/y²` (the field `fricke`) is real on `(0, ∞)`;
hence `Λ_S(s̄) = conj Λ_S(s)` (`conj_Lam`), and `completed_swap` with `2 − s = s̄` on `Re s = 1` gives
`Λ_D(s) = −conj Λ_S(s)`. LSP-checked at the pin, pure trio. Intake (not built).
-/

namespace RH

noncomputable section
open Complex MeasureTheory

namespace CMStrip
open CMWindow Theta

variable {Tg : StripTarget}

namespace StripLevel

variable (L : StripLevel Tg)

lemma conj_coeff (n : ℕ) : (starRingEnd ℂ) (L.coeff n) = L.coeff n := by
  simp [CMWindow.Level.coeff, map_sum]

lemma conj_theta_coeff (t : ℝ) : (starRingEnd ℂ) (theta L.coeff L.q t) = theta L.coeff L.q t := by
  unfold theta
  rw [Complex.conj_tsum]
  congr 1; funext n
  rw [map_mul, conj_coeff, Complex.conj_ofReal]

lemma conj_theta_D {y : ℝ} (hy : 0 < y) : (starRingEnd ℂ) (theta L.D L.q y) = theta L.D L.q y := by
  have hf := L.fricke y hy
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hD : theta L.D L.q y = -theta L.coeff L.q (1 / y) / (y : ℂ) ^ 2 := by
    rw [hf]; field_simp
  rw [hD, map_div₀, map_neg, conj_theta_coeff, map_pow, Complex.conj_ofReal]

lemma conj_cpow_pos {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (starRingEnd ℂ) ((t : ℂ) ^ z) = (t : ℂ) ^ ((starRingEnd ℂ) z) := by
  have ht' : (t : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ht.le]; exact Real.pi_ne_zero.symm
  rw [Complex.cpow_conj _ _ ht', Complex.conj_ofReal]

lemma conj_Lam (s : ℂ) : (starRingEnd ℂ) (L.Lam s) = L.Lam ((starRingEnd ℂ) s) := by
  unfold Lam completed
  rw [map_sub, ← integral_conj, ← integral_conj]
  have hpos : ∀ t ∈ Set.Ioi (1 : ℝ), (0 : ℝ) < t := fun t ht => lt_trans one_pos ht
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [map_mul, conj_theta_coeff, conj_cpow_pos (hpos t ht), map_sub, map_one]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [map_mul, conj_theta_D L (hpos t ht), conj_cpow_pos (hpos t ht), map_sub, map_one]

theorem Lam_re_im_on_line (t : ℝ) :
    (L.Lam (1 + t * I) - completed L.D L.coeff L.q (1 + t * I)) / 2 = ((L.Lam (1 + t * I)).re : ℂ) ∧
      (L.Lam (1 + t * I) + completed L.D L.coeff L.q (1 + t * I)) / 2 =
        I * ((L.Lam (1 + t * I)).im : ℂ) := by
  set s : ℂ := 1 + t * I
  have hswap := completed_swap L (2 - s)
  rw [sub_sub_cancel] at hswap
  have hc : (2 : ℂ) - s = (starRingEnd ℂ) s := by
    apply Complex.ext <;> simp [s]; norm_num
  have hD : completed L.D L.coeff L.q s = -(starRingEnd ℂ) (L.Lam s) := by
    rw [conj_Lam, ← hc]
    show completed L.D L.coeff L.q s = -completed L.coeff L.D L.q (2 - s)
    rw [hswap]; ring
  rw [hD]
  constructor
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

end StripLevel

end CMStrip

end

end RH

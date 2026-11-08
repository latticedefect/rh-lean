import Mathlib
import Theorems.Thm_RH_NaturalOfMeasure_cosTransform_heckeW
import Theorems.Thm_RH_WalkAngle_tree_on_line
import Theorems.Thm_RH_NaturalHodge_poleMoment_heckeW

/-!
# The prime Hecke operator on windows is the Eisenstein eigenvalue

On the Fourier side of a window, the prime Hecke operator `heckeW p` multiplies by `p^s + p^{1-s}` at `s = ½ + iτ`, the
`T_p`-eigenvalue of the Eisenstein series `E(·, s)` on the unitary line; on the pole moment it multiplies by `p + 1`, the
same eigenvalue at `s = 1`. So the Weil form's Hecke spectrum is the Eisenstein continuum, with the photon at `s = 1`.
-/

open Complex RH.Thesis RH.NaturalHodge

namespace RH.EisensteinRung

/-- **The window Hecke symbol is the Eisenstein eigenvalue on the unitary line.** For a window `g` and a prime `p`,
`ĥ(τ) = (p^s + p^{1-s}) ĝ(τ)` at `s = ½ + iτ`, where `h = heckeW p g`. -/
theorem cosTransform_heckeW_eisenstein {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (p : ℕ) (hp : 0 < p) (τ : ℝ) :
    ((cosTransform (heckeW p g) τ : ℝ) : ℂ) =
      ((p : ℂ) ^ ((1 / 2 : ℂ) + τ * I) + (p : ℂ) ^ (1 - ((1 / 2 : ℂ) + τ * I))) * (cosTransform g τ : ℂ) := by
  have h := RH.WalkAngle.tree_on_line (p : ℝ) (by exact_mod_cast hp) τ
  simp only [Complex.ofReal_natCast] at h
  rw [RH.NaturalOfMeasure.cosTransform_heckeW hg p τ, h]
  push_cast
  ring

/-- **The photon is the Eisenstein eigenvalue at `s = 1`.** `heckeW p` multiplies the pole moment by `p^1 + p^0 = p + 1`. -/
theorem poleMoment_heckeW_eisenstein {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (p : ℕ) (hp : 0 < p) :
    poleMoment (heckeW p g) = ((p : ℝ) ^ (1 : ℝ) + (p : ℝ) ^ (0 : ℝ)) * poleMoment g := by
  rw [poleMoment_heckeW p hp hg, Real.rpow_one, Real.rpow_zero]

end RH.EisensteinRung

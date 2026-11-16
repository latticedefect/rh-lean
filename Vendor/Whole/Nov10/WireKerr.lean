-- VENDORED from intake/raw/plans_2026-11-10/wire_kerr/WireKerr.lean@d5336cf4 (whole file, sealed as it is; source sha256 2796dd6c27b92c4b0cd3e2f63044d6b73d28a3869beed09bf57060afe72703ca): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Whole.Nov07.KerrComplexTime
import Theorems.Thm_RH_KerrModeMap_hecke_eq_cos
import Theorems.Thm_RH_KerrModeMap_omega_real_iff
import Theorems.Thm_RH_Counting_D_rh_iff_strip
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The doors of the Kerr results

Each door puts a Kerr result on a route. The fold rung `D` is the Kerr black hole `M = D/4`, `a = √(D − 1)/2`, with inner
horizon `r₋ = ½` and inner surface gravity `κ₋ = (D − 2)/D`; the rungs with `2 < D ≤ 4` are those no hotter than the
photon rung `D = 4`, so the fold-rung door reads as RH from zero-free corners of the cool rungs. The modular surface's
resonances are the zeros of the photon rung's function `ζ(w) ζ(w − 1)` at `w = 2s`, so the resonance equivalence reads as
RH from those zeros sitting on the photon rung's inner horizon. The mode map `ω(ρ) = −i(ρ − ½)` turns the Hecke value
`ℓ^ρ + ℓ^{1−ρ}` into `2√ℓ cos(ω log ℓ)`, so a Ramanujan-type bound on it at one `ℓ > 1` makes the mode real, which is
the critical line.
-/

namespace RH.KerrComplexTime.Wire

open RH.KerrComplexTime

/-- Mathlib's `RiemannHypothesis` follows if every fold rung `D > 2` whose inner-horizon temperature
`κ₋/(2π)` (for the Kerr black hole `M = D/4`, `a = √(D − 1)/2`) is at most that of the photon rung `D = 4` has no zero
of `rungM D w = ζ(w) ζ(w − D/2 + 1)` on its corner line `Re w = D/4`. Proof path: riemannHypothesis_of_cool_corners (RH from zero-free corners
of the rungs no hotter than the photon rung) — it applies rh_iff_corner_temperature, which reads the fold-rung condition
`2 < D ≤ 4` as a bound on the inner surface gravity `κ₋ = (D − 2)/D`; its hypothesis is what the fold-rung route
leaves. -/
theorem riemannHypothesis_of_cool_corners
    (h : ∀ D : ℝ, 2 < D →
      km (D / 4) (Real.sqrt (D - 1) / 2) / (2 * Real.pi) ≤ km (4 / 4) (Real.sqrt (4 - 1) / 2) / (2 * Real.pi) →
        RH.FoldOrbits.RungDefinite D) :
    _root_.RiemannHypothesis :=
  rh_iff_corner_temperature.mpr h

/-- Mathlib's `RiemannHypothesis` follows if every `s` with `0 < Re s < ½` at which the photon rung's function
`rungM 4 w = ζ(w) ζ(w − 1)` vanishes at `w = 2s` has `Re (2s) = r₋`, the inner horizon of the Kerr black hole
`M = 1`, `a = √3/2`. Proof path: riemannHypothesis_of_photon_rung_inner_horizon (RH from the photon rung's strip zeros on its inner horizon) — it applies
photon_rung_resonances (those zeros are the poles of the modular scattering coefficient `φ`) and
rh_iff_resonances_inner_horizon (RH iff every such pole has `Re (2s) = r₋`); its hypothesis is what the scattering
route leaves. -/
theorem riemannHypothesis_of_photon_rung_inner_horizon
    (h : ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → RH.FoldOrbits.rungM 4 (2 * s) = 0 →
      (2 * s).re = rm (4 / 4) (Real.sqrt (4 - 1) / 2)) :
    _root_.RiemannHypothesis :=
  rh_iff_resonances_inner_horizon.mpr fun s h0 h1 hp => h s h0 h1 ((photon_rung_resonances h0 h1).mp hp)

end RH.KerrComplexTime.Wire

namespace RH.KerrModeMap.Wire

open RH.KerrModeMap

/-- Mathlib's `RiemannHypothesis` follows if every nontrivial zero `ρ` of `ζ` has some `ℓ > 1` at which the Hecke value
`ℓ^ρ + ℓ^{1−ρ}` is real with absolute value at most `2√ℓ`. Proof path: riemannHypothesis_of_hecke_bound (RH from a Ramanujan-type bound on the
Hecke value at each zero) — it applies hecke_eq_cos (the Hecke value is `2√ℓ cos(ω(ρ) log ℓ)`) and omega_real_iff (the
mode `ω(ρ)` is real exactly on the critical line): a cosine that is real and at most one in absolute value has a real
argument; its hypothesis is what the mode-map route leaves. -/
theorem riemannHypothesis_of_hecke_bound
    (h : ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ → ∃ ℓ : ℝ, 1 < ℓ ∧
      ((ℓ : ℂ) ^ ρ + (ℓ : ℂ) ^ (1 - ρ)).im = 0 ∧ |((ℓ : ℂ) ^ ρ + (ℓ : ℂ) ^ (1 - ρ)).re| ≤ 2 * Real.sqrt ℓ) :
    _root_.RiemannHypothesis := by
  refine RH.Counting.D.rh_iff_strip.mpr fun ρ hρ => ?_
  obtain ⟨ℓ, hℓ, him, hre⟩ := h ρ hρ
  have hℓ0 : 0 < ℓ := lt_trans one_pos hℓ
  have hc : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ0
  have hlog : 0 < Real.log ℓ := Real.log_pos hℓ
  rw [hecke_eq_cos hℓ0 ρ] at him hre
  set z := omega ρ * (Real.log ℓ : ℂ) with hz
  have e2 : (2 * ((Real.sqrt ℓ : ℝ) : ℂ) : ℂ) = ((2 * Real.sqrt ℓ : ℝ) : ℂ) := by push_cast; ring
  rw [e2, Complex.re_ofReal_mul] at hre
  rw [e2, Complex.im_ofReal_mul] at him
  have hci : (Complex.cos z).im = 0 := by
    rcases mul_eq_zero.mp him with h0 | h0
    · exact absurd h0 (by positivity)
    · exact h0
  have hcr : |(Complex.cos z).re| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt ℓ)] at hre
    by_contra hlt
    push Not at hlt
    nlinarith
  have hcz : Complex.cos z = ((Real.cos z.re * Real.cosh z.im : ℝ) : ℂ) -
      ((Real.sin z.re * Real.sinh z.im : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cos_eq]; push_cast; ring
  have hcre : (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
    rw [hcz]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hcim : (Complex.cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
    rw [hcz]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hcim] at hci
  rw [hcre] at hcr
  have hy : z.im = 0 := by
    have hs : Real.sin z.re * Real.sinh z.im = 0 := by linarith
    rcases mul_eq_zero.mp hs with h0 | h0
    · have hcos : Real.cos z.re ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq z.re]
      have habs : |Real.cos z.re| = 1 := by
        have : |Real.cos z.re| ^ 2 = 1 := by rw [sq_abs]; exact hcos
        nlinarith [abs_nonneg (Real.cos z.re)]
      rw [abs_mul, habs, one_mul, abs_of_pos (Real.cosh_pos _)] at hcr
      by_contra hne
      exact absurd hcr (not_le.mpr (Real.one_lt_cosh.mpr hne))
    · exact Real.sinh_eq_zero.mp h0
  have hω : (omega ρ).im = 0 := by
    rw [hz, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add] at hy
    rcases mul_eq_zero.mp hy with h0 | h0
    · exact h0
    · exact absurd h0 hlog.ne'
  exact (omega_real_iff ρ).mp hω

end RH.KerrModeMap.Wire

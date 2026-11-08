import Mathlib

open Real

namespace Generations

/-!
# Imaginary integrals (2026-10-28 (36))

Integrating along the imaginary direction reads the integers. Over a window `|t| ≤ T`, `n^{−it} = e^{−it log n}`
integrates to `2 sin(T log n)/log n` (`imag_window_integral`), so the window average is `sinc(T log n)`: exactly `1`
for `n = 1` (`imag_window_integral_zero`) and `0` on the dark lattice `T log n ∈ πℤ∖{0}` (`imag_window_dark`).
Pairing with `m^{it}` reads the coefficient of `m` (frequency `log(m/n)`).
-/

/-- **The imaginary window integral**: `∫_{−T}^{T} e^{iωt} dt = 2 sin(ωT)/ω` for `ω ≠ 0`. -/
theorem imag_window_integral {ω : ℝ} (hω : ω ≠ 0) (T : ℝ) :
    ∫ t in (-T)..T, Complex.exp ((ω * t : ℝ) * Complex.I) = ((2 * Real.sin (ω * T) / ω : ℝ) : ℂ) := by
  have hc : (ω : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hω) Complex.I_ne_zero
  have h := integral_exp_mul_complex (a := -T) (b := T) hc
  have e : (fun t : ℝ => Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)) =
      fun t : ℝ => Complex.exp ((ω : ℂ) * Complex.I * t) := by
    funext t; congr 1; push_cast; ring
  rw [e, h]
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  have hA : Complex.exp ((ω : ℂ) * Complex.I * (T : ℂ)) =
      Complex.cos ((ω : ℂ) * T) + Complex.sin ((ω : ℂ) * T) * Complex.I := by
    rw [show (ω : ℂ) * Complex.I * (T : ℂ) = ((ω : ℂ) * T) * Complex.I by ring, Complex.exp_mul_I]
  have hB : Complex.exp ((ω : ℂ) * Complex.I * ((-T : ℝ) : ℂ)) =
      Complex.cos ((ω : ℂ) * T) - Complex.sin ((ω : ℂ) * T) * Complex.I := by
    rw [show (ω : ℂ) * Complex.I * ((-T : ℝ) : ℂ) = (-((ω : ℂ) * T)) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  rw [hA, hB, div_eq_iff hc]
  push_cast
  field_simp
  ring

/-- The window integral at frequency `0` (the integer `1`, or `m = n`) is the full width `2T`. -/
theorem imag_window_integral_zero (T : ℝ) :
    ∫ t in (-T)..T, Complex.exp (((0 : ℝ) * t : ℝ) * Complex.I) = ((2 * T : ℝ) : ℂ) := by
  simp; ring

/-- **The window goes dark** on `ωT = kπ`, `k ≠ 0`: the integral vanishes. -/
theorem imag_window_dark {ω T : ℝ} (hω : ω ≠ 0) (k : ℤ) (hk : ω * T = k * π) :
    ∫ t in (-T)..T, Complex.exp ((ω * t : ℝ) * Complex.I) = 0 := by
  rw [imag_window_integral hω, hk, Real.sin_int_mul_pi]; simp

/-! ### Lucas–Lehmer runs the light unit (entry (37)) -/

/-- **Lucas–Lehmer runs the light unit.** Mathlib's Lucas–Lehmer unit `ω = 2 + √3` (in `ℤ[√3]/q`) satisfies
`ω² − 4ω + 1 = 0`, the trace-4 loop's polynomial (`light_eigen`, `light_slide`); with `ω·ω̄ = 1`
(`LucasLehmer.X.ω_mul_ωb`) and `s_i = ω^{2^i} + ω̄^{2^i}` (`LucasLehmer.X.closed_form`). -/
theorem lucasLehmer_light_unit (q : ℕ) :
    (LucasLehmer.X.ω : LucasLehmer.X q) ^ 2 + 1 = 4 * LucasLehmer.X.ω := by
  rw [LucasLehmer.X.ext_iff]
  simp only [pow_two, LucasLehmer.X.mul_fst, LucasLehmer.X.mul_snd, LucasLehmer.X.add_fst,
    LucasLehmer.X.add_snd, LucasLehmer.X.one_fst, LucasLehmer.X.one_snd, LucasLehmer.X.ofNat_fst,
    LucasLehmer.X.ofNat_snd, LucasLehmer.X.ω]
  constructor <;> ring

end Generations

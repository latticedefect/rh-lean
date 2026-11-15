-- VENDORED from intake/raw/plans_2026-11-08/kerr_superradiance/ModeMap.lean@b3115e30 (whole file; commit b3115e30, plans 2026-11-08/kerr superradiance: ModeMap): the module laid out at Gate A as Plans.Nov08.KerrModeMap, minus the
-- declarations frozen in ['Def_U63_KerrModeMap'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Mathlib
import Definitions.Def_U63_KerrModeMap

/-!
# The mode map: zeros as Kerr frequencies

A point `ρ` of the strip is sent to the frequency `ω(ρ) = −i(ρ − ½)` of a mode `e^{−iωt}`. Then the window Hecke
eigenvalue at a prime `ℓ` is `ℓ^ρ + ℓ^{1−ρ} = 2√ℓ cos(ω log ℓ)` (`hecke_eq_cos`): the Toeplitz angle of the Hecke picture
is `ω log ℓ`. The frequency is real exactly on the critical line (`omega_real_iff`), and `Im ω = ½ − Re ρ`
(`omega_im`): a zero off the line is a mode growing or decaying at rate `|Re ρ − ½|`, the Kerr picture of an unstable
mode. The photon `ρ = 1` is the purely imaginary mode `ω = −i/2` (`omega_photon`), decay rate `½`, the inner surface
gravity `κ₋ = ½` of the photon rung `D = 4`. So photon-free positivity reads: no mode except the photon leaves the real
frequency axis. Superradiance (`Superradiance.lean`) is the Kerr mechanism that would push an aligned mode off it; this
file does not identify an azimuthal number `m` on the Weil side.
-/

set_option autoImplicit false

open Complex

namespace RH.KerrModeMap




/-- **`Im ω = ½ − Re ρ`.**
Proof path: the growth rate of the mode is the distance of the zero from the critical line. -/
theorem omega_im_vendored (ρ : ℂ) : (omega ρ).im = 1 / 2 - ρ.re := by
  simp [omega]

/-- **`Re ω = Im ρ`.**
Proof path: the oscillation frequency of the mode is the height of the zero. -/
theorem omega_re_vendored (ρ : ℂ) : (omega ρ).re = ρ.im := by
  simp [omega]

/-- **The frequency is real exactly on the critical line.**
Proof path: stability of every mode is RH, read on the mode side. -/
theorem omega_real_iff_vendored (ρ : ℂ) : (omega ρ).im = 0 ↔ ρ.re = 1 / 2 := by
  rw [omega_im_vendored]; constructor <;> intro h <;> linarith

/-- **The photon is the mode `ω = −i/2`.**
Proof path: the photon's decay rate `½` is the inner surface gravity of the photon rung. -/
theorem omega_photon_vendored : omega 1 = -I / 2 := by
  simp [omega]; ring

/-- **The Hecke eigenvalue is `2√ℓ cos(ω log ℓ)`.** For `ℓ > 0`, `ℓ^ρ + ℓ^{1−ρ} = 2√ℓ cos(ω(ρ) log ℓ)`.
Proof path: identifies the Toeplitz angle of the Hecke picture with the Kerr mode frequency times `log ℓ`. -/
theorem hecke_eq_cos_vendored {ℓ : ℝ} (hℓ : 0 < ℓ) (ρ : ℂ) :
    (ℓ : ℂ) ^ ρ + (ℓ : ℂ) ^ (1 - ρ) =
      2 * ((Real.sqrt ℓ : ℝ) : ℂ) * Complex.cos (omega ρ * Real.log ℓ) := by
  have hne : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hlog : Complex.log (ℓ : ℂ) = (Real.log ℓ : ℂ) := (Complex.ofReal_log hℓ.le).symm
  have hsq : ((Real.sqrt ℓ : ℝ) : ℂ) = Complex.exp ((1 / 2 : ℂ) * Real.log ℓ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hℓ.le, Complex.cpow_def_of_ne_zero hne, hlog]
    push_cast; ring_nf
  rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne, hlog, hsq, Complex.cos, omega]
  have e1 : -I * (ρ - 1 / 2) * (Real.log ℓ : ℂ) * I = (ρ - 1 / 2) * Real.log ℓ := by
    ring_nf; rw [I_sq]; ring
  have e2 : -(-I * (ρ - 1 / 2) * (Real.log ℓ : ℂ)) * I = -((ρ - 1 / 2) * Real.log ℓ) := by
    ring_nf; rw [I_sq]; ring
  rw [e1, e2]
  have f1 : Complex.exp (Real.log ℓ * ρ) =
      Complex.exp ((1 / 2 : ℂ) * Real.log ℓ) * Complex.exp ((ρ - 1 / 2) * Real.log ℓ) := by
    rw [← Complex.exp_add]; ring_nf
  have f2 : Complex.exp (Real.log ℓ * (1 - ρ)) =
      Complex.exp ((1 / 2 : ℂ) * Real.log ℓ) * Complex.exp (-((ρ - 1 / 2) * Real.log ℓ)) := by
    rw [← Complex.exp_add]; ring_nf
  rw [f1, f2]
  ring

end RH.KerrModeMap

#print axioms RH.KerrModeMap.omega_im_vendored
#print axioms RH.KerrModeMap.omega_re_vendored
#print axioms RH.KerrModeMap.omega_real_iff_vendored
#print axioms RH.KerrModeMap.omega_photon_vendored
#print axioms RH.KerrModeMap.hecke_eq_cos_vendored

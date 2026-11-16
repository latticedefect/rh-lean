-- VENDORED from intake/raw/plans_2026-11-08/kerr_superradiance/Superradiance.lean@94def653 (whole file, sealed as it is; source sha256 1a96caa1d33fb736d5a62a16dfadc516cfb7a30cbcb328793fdba583139eb571): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib

/-!
# Superradiance on the fold-rung Kerr black holes

The rung `D > 2` of `RH.FoldOrbits` is the Kerr black hole with `M = D/4`, `a = √(D − 1)/2`, `r₊ = (D − 1)/2`
(`kerr_complex_time/KerrComplexTime.lean`, `foldKerr_horizons`). Its horizon angular velocity is
`Ω_H = a/(r₊² + a²) = 2/(D√(D − 1))` (`omegaH_rung`), equal to `1 = 1/(2M)` at the extremal end `D = 2` (`omegaH_two`).
A mode of frequency `ω > 0` and azimuthal number `m` carries horizon energy flux of the sign of `ω(ω − mΩ_H)`; it is
negative exactly on the superradiant band `0 < ω < mΩ_H` (`flux_neg_iff`). Modes with `m ≤ 0` (anti-aligned or
axisymmetric) are never in it (`not_superradiant_anti`). The superradiant band is the Kerr side of the Hecke middle band
`2√ℓ < |a| < ℓ + 1` where photon-free positivity would fail; the map from Weil-form modes to `(ω, m)` is not built.
-/

set_option autoImplicit false

namespace RH.KerrSuperradiance

/-- Horizon angular velocity of Kerr: `Ω_H = a / (r₊² + a²)`. -/
noncomputable def omegaH (rp a : ℝ) : ℝ := a / (rp ^ 2 + a ^ 2)

/-- The rung-`D` spin `a = √(D − 1)/2`. -/
noncomputable def aD (D : ℝ) : ℝ := Real.sqrt (D - 1) / 2

/-- The rung-`D` outer horizon `r₊ = (D − 1)/2`. -/
noncomputable def rpD (D : ℝ) : ℝ := (D - 1) / 2

/-- **The horizon angular velocity of rung `D`** is `2/(D√(D − 1))`.
Proof path: the rotation rate that bounds the superradiant band at each rung of the ladder. -/
theorem omegaH_rung {D : ℝ} (hD : 2 < D) :
    omegaH (rpD D) (aD D) = 2 / (D * Real.sqrt (D - 1)) := by
  have h1 : 0 < D - 1 := by linarith
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt h1.le
  have hs0 : 0 < Real.sqrt (D - 1) := Real.sqrt_pos.2 h1
  unfold omegaH rpD aD
  have hden : ((D - 1) / 2) ^ 2 + (Real.sqrt (D - 1) / 2) ^ 2 = D * (D - 1) / 4 := by
    rw [div_pow, div_pow, hs]; ring
  rw [hden]
  have hD0 : (0 : ℝ) < D := by linarith
  rw [div_div_eq_mul_div, eq_div_iff (by positivity)]
  field_simp
  nlinarith [hs]

/-- **At the extremal end `D = 2`** the formula `2/(D√(D − 1))` is `1 = 1/(2M)` with `M = 1/2`.
Proof path: the critical line as the extremal limit of the ladder, where the band is widest in `Ω_H`. -/
theorem omegaH_two : (2 : ℝ) / (2 * Real.sqrt (2 - 1)) = 1 := by norm_num

/-- Superradiance of a mode `(ω, m)` at rotation rate `Ω`: `0 < ω < m Ω`. -/
def Superradiant (Ω ω : ℝ) (m : ℤ) : Prop := 0 < ω ∧ ω < m * Ω

/-- **The energy-flux sign `ω(ω − mΩ)` is negative exactly on the superradiant band** (for `ω > 0`).
Proof path: the Kerr sign rule the alignment reading of positivity rests on. -/
theorem flux_neg_iff {Ω ω : ℝ} {m : ℤ} (hω : 0 < ω) :
    ω * (ω - m * Ω) < 0 ↔ Superradiant Ω ω m := by
  unfold Superradiant
  constructor
  · intro h
    refine ⟨hω, ?_⟩
    by_contra hc
    push Not at hc
    nlinarith
  · rintro ⟨_, h⟩
    nlinarith

/-- **Anti-aligned and axisymmetric modes (`m ≤ 0`) are never superradiant** when `Ω ≥ 0`.
Proof path: alignment decides the sign: only co-rotating modes can carry negative energy. -/
theorem not_superradiant_anti {Ω ω : ℝ} {m : ℤ} (hΩ : 0 ≤ Ω) (hm : m ≤ 0) :
    ¬ Superradiant Ω ω m := by
  unfold Superradiant
  rintro ⟨h1, h2⟩
  have : (m : ℝ) * Ω ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm) hΩ
  linarith

end RH.KerrSuperradiance

#print axioms RH.KerrSuperradiance.omegaH_rung
#print axioms RH.KerrSuperradiance.omegaH_two
#print axioms RH.KerrSuperradiance.flux_neg_iff
#print axioms RH.KerrSuperradiance.not_superradiant_anti

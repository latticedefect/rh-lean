import Mathlib
import Vendor.Nov01.Throat
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_DigammaSeries_hasSum_digamma_of_re_pos

/-!
# Heisenberg's logarithmic uncertainty operator is the archimedean kernel of the Weil form (2026-11-02)
Tom: "the heisenberg uncertainty and the h in the things kernel and berry keating".

Claim, in units where Planck's `h = 1` for the Fourier convention `𝓕f(w) = ∫ f(u) e^{−2πiuw} du` (Mathlib's `𝓕`):
the Mellin multiplier of the operator `ln|x| + ln|p|` on `L²(ℝ)` (even sector, Mellin transform on `(0,∞)`, critical line
`Re s = ½`) is `archKernel t = Re ψ(¼ + it/2) − log π` (`Definitions/Def_RH_Thesis_WeilForm.lean`). Semiclassically
`ln|x| + ln|p| ≈ ln|xp| = ln|H_BK|` and the committed `archKernel_sub_log_tendsto` (`BKDensity.lean`: `archKernel τ − log(τ/2π) → 0`)
reads: the `2π` there is the Planck cell `h` (`xp ~ 2π` per state, `BerryKeating.lean: bk_count`). Mathlib only plus
`Vendor.Nov01.Throat`, `Definitions.Def_RH_Thesis_WeilForm` and the sealed digamma series.

## Proved here (complete proofs; kernel dependencies checked: propext, Classical.choice, Quot.sound only)

* **(2) The log-derivative.** `tate s = Γℝ(s)/Γℝ(1−s)`; `hasDerivAt_Gammaℝ`, `hasDerivAt_tate`, `lg_add_critical`,
  **`logDeriv_tate_critical`**: `(γ′/γ)(½+it) = archKernel t` exactly (real, sign `+`), and `norm_tate_critical`:
  `|γ(½+it)| = 1`. So `d/ds` log of the Tate multiplier on the critical line IS the archimedean kernel.
* **(1) Tate's local functional equation for the dilated Gaussians** `u ↦ e^{−πc²u²}` (`gaussC`): **`tate_gaussC`**:
  `𝓜(ĝ)(s) = [Γℝ(s)/Γℝ(1−s)] 𝓜(g)(1−s)` for `0 < Re s < 1`, with `fourier_gaussC : 𝓕 g_c = c⁻¹ g_{1/c}` and
  `mellin_gaussC`. NB the brief's `γ(s) = Γℝ(1−s)/Γℝ(s)` is the inverse: it is the multiplier in `𝓜g(1−s) = γ·𝓜ĝ(s)`.
  Where `h` enters: `c = 1` is the self-dual Gaussian, and `𝓕g_c = c⁻¹ g_{1/c}` is the uncertainty trade-off between
  position width `c⁻¹` and momentum width `c`, with unit product exactly because `h = 1` in `e^{−2πiuw}`.
* **(3) The operator identity** on the throat ground state `ξ = 2^{1/4}e^{−πu²}` (`‖ξ‖₂ = 1`, `𝓕ξ = ξ`) and on all
  its dilates `U_xξ` (every normalised centred Gaussian): **`heis_xi`**
  `∫ ln|u| ξ² + ∫ ln|w| (𝓕ξ)² = (1/π) ∫_ℝ archKernel(t) ‖𝓜ξ(½+it)‖² dt`, and `heis_dilate_xi_eq_specQuad`
  for `U_xξ`. Route: `ln v ↔ d/ds` (`mellin_log_xi`, Mathlib's `mellin_hasDerivAt_of_isBigO_rpow`), the log variable
  `v = e^{−u}` (`mellin_eq_fourier`: `u·ψ(u) ↔ −𝓜(ln·ξ)`), Parseval against `ψ` by Fourier inversion
  (`parseval_pair`), and `Re (Γℝ′/Γℝ)(½+it) = ½ archKernel t` (`re_lg_critical`). The factor `1/π` is `2` (even,
  `ℝ` versus `(0,∞)`) times `1/2π` (Plancherel, `dt = 2π dw`: the `2π` is `h` in the Mellin/Fourier dictionary
  `t = 2πw`). Normalisation `integral_specM_sq`: `∫ ‖𝓜ξ(½+it)‖² dt = π`. Numerically both sides are
  `−γ − log 8π ≈ −3.8014` (checked with stdlib python before the proof).
* **(4) Beckner's constant.** `archKernel_mono`, `archKernel_zero_le`: `archKernel t ≥ archKernel 0 = Re ψ(¼) − log π`
  (digamma series, each term increases in `|t|`); `ge_archKernel_zero_of_spectral` (abstract: any functional with a
  spectral representation); **`archKernel_zero_le_heis_xi`**, `archKernel_zero_le_heis_dilate_xi`:
  `∫ ln|u| g² + ∫ ln|w| (𝓕g)² ≥ ψ(¼) − log π` for every normalised centred Gaussian.
  Dilation invariance: `lnMoment_dilate` (`⟨ln|x|⟩` shifts by `−x‖f‖²`), `fhat_dilate` (`|𝓕U_xf| = U_{−x}|𝓕f|`),
  **`heis_dilate`** (the functional is `U_x`-invariant, hypotheses: integrability and Plancherel), and the commutation
  with the Berry–Keating flow on the Mellin side: `mellin_dilate`, `norm_mellin_dilate_critical`, **`specQuad_dilate`**.

## Not proved (straight)

* Tate's equation for general even Schwartz `g` (needs the Poisson/theta route or Mellin inversion of `ĝ` against the
  Gaussian family; only the Gaussian family is here). Same for `heis g = (1/π)∫ archKernel ‖𝓜g‖²` beyond `U_xξ`: the
  proof uses `ĝ = g` (self-duality) to avoid the functional equation, so `tate_gaussC` and `logDeriv_tate_critical`
  are not inputs of `heis_xi`; the link is `lg_add_critical` (`2 Re (Γℝ′/Γℝ) = γ′/γ = archKernel` on the line).
* Sharpness of the Weil constant: that `ψ(¼) − log π` is the infimum over `L²` (the extremisers `|t|`-concentrated near
  `t = 0` are not Gaussians; Gaussians give the strictly larger `−γ − log 8π`). Only the lower bound is proved.
* Plancherel for general `f ∈ L²` is a hypothesis in `heis_dilate` (for `ξ` it is `integral_specM_sq`).
* Operator-theoretic statements (essential self-adjointness of `ln|x| + ln|p|`) are not formalised; the content is
  the quadratic form on the throat family and the multiplier algebra.
-/

namespace RH.Plans.BerryKeating.Heisenberg

open Real MeasureTheory RH.Thesis RH.Thesis.Throat
open scoped FourierTransform

/-- The Tate multiplier `γ(s) = Γℝ(s)/Γℝ(1−s)`: `𝓜(ĝ)(s) = γ(s) 𝓜(g)(1−s)`. -/
noncomputable def tate (s : ℂ) : ℂ := Complex.Gammaℝ s / Complex.Gammaℝ (1 - s)

/-- Derivative of `Γℝ` on `Re s > 0`. -/
theorem hasDerivAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt Complex.Gammaℝ
      (Complex.Gammaℝ s * (-(Real.log π : ℂ) / 2 + Complex.digamma (s / 2) / 2)) s := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have h1 : HasDerivAt (fun s : ℂ => (π : ℂ) ^ (-s / 2))
      ((π : ℂ) ^ (-s / 2) * Complex.log π * (-1 / 2)) s := by
    have : HasDerivAt (fun s : ℂ => -s / 2) (-1 / 2) s := by
      simpa using ((hasDerivAt_id s).neg).div_const 2
    exact this.const_cpow (Or.inl hpi)
  have hne : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hG : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hne
  have h2 : HasDerivAt (fun s : ℂ => Complex.Gamma (s / 2))
      (Complex.digamma (s / 2) * Complex.Gamma (s / 2) * (1 / 2)) s := by
    have hd : HasDerivAt Complex.Gamma (deriv Complex.Gamma (s / 2)) (s / 2) :=
      (Complex.differentiableAt_Gamma _ hne).hasDerivAt
    have hc : HasDerivAt (fun s : ℂ => s / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const 2
    have := hd.comp s hc
    have e : deriv Complex.Gamma (s / 2) = Complex.digamma (s / 2) * Complex.Gamma (s / 2) := by
      rw [Complex.digamma_def, logDeriv_apply]; field_simp
    rw [e] at this
    exact this
  have := h1.mul h2
  refine this.congr_deriv ?_
  rw [Complex.Gammaℝ_def, Complex.ofReal_log pi_pos.le]
  ring


/-- `ψ(z̄) = conj ψ(z)` for `Re z > 0` (from the sealed digamma series). -/
theorem digamma_conj {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Complex.digamma z) := by
  have h := RH.DigammaSeries.hasSum_digamma_of_re_pos hz
  have h' := RH.DigammaSeries.hasSum_digamma_of_re_pos (z₀ := (starRingEnd ℂ) z) (by simpa using hz)
  have hs := h.star
  have e : ∀ m : ℕ, star (((m : ℂ) + 1)⁻¹ - (z + m)⁻¹) =
      ((m : ℂ) + 1)⁻¹ - ((starRingEnd ℂ) z + m)⁻¹ := by
    intro m
    simp [star_sub, star_inv₀]
  simp_rw [e] at hs
  have := h'.unique hs
  have h3 : Complex.digamma ((starRingEnd ℂ) z) + (Real.eulerMascheroniConstant : ℂ) =
      (starRingEnd ℂ) (Complex.digamma z) + (Real.eulerMascheroniConstant : ℂ) := by
    rw [this]; simp
  exact add_right_cancel h3

/-- On the critical line `ψ(¼ + it/2) + ψ(¼ − it/2) = 2 Re ψ(¼ + it/2)`. -/
theorem digamma_add_conj (t : ℝ) :
    Complex.digamma (1 / 4 + (t : ℂ) / 2 * Complex.I) + Complex.digamma (1 / 4 - (t : ℂ) / 2 * Complex.I) =
      ((2 * (Complex.digamma (1 / 4 + (t : ℂ) / 2 * Complex.I)).re : ℝ) : ℂ) := by
  have hz : 0 < (1 / 4 + (t : ℂ) / 2 * Complex.I).re := by simp
  have h := digamma_conj hz
  have e : (starRingEnd ℂ) (1 / 4 + (t : ℂ) / 2 * Complex.I) = 1 / 4 - (t : ℂ) / 2 * Complex.I := by
    simp [map_add, map_mul, map_div₀, map_ofNat]
    ring
  rw [e] at h
  rw [h]
  apply Complex.ext <;> simp
  ring

/-- The `L(s) = Γℝ′/Γℝ (s) = −(log π)/2 + ψ(s/2)/2`. -/
noncomputable def lg (s : ℂ) : ℂ := -(Real.log π : ℂ) / 2 + Complex.digamma (s / 2) / 2

/-- Derivative of the Tate multiplier on the strip `0 < Re s < 1`: `γ′ = γ·(L(s) + L(1−s))`. -/
theorem hasDerivAt_tate {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    HasDerivAt tate (tate s * (lg s + lg (1 - s))) s := by
  have hA := hasDerivAt_Gammaℝ h0
  have hB' := hasDerivAt_Gammaℝ (s := 1 - s) (by simpa using h1)
  have hB : HasDerivAt (fun s : ℂ => Complex.Gammaℝ (1 - s))
      (-(Complex.Gammaℝ (1 - s) * lg (1 - s))) s := by
    have := hB'.comp s ((hasDerivAt_id s).const_sub 1)
    refine HasDerivAt.congr_deriv this ?_
    simp [lg]
  have hne : Complex.Gammaℝ (1 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using h1)
  have hne0 : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h0
  have := hA.div hB hne
  refine this.congr_deriv ?_
  simp only [tate, lg]
  field_simp
  ring


/-- On the critical line the two logarithmic derivatives add up to the archimedean kernel of the Weil form:
`Γℝ′/Γℝ(½+it) + Γℝ′/Γℝ(½−it) = Re ψ(¼ + it/2) − log π = archKernel t`. -/
theorem lg_add_critical (t : ℝ) :
    lg (1 / 2 + (t : ℂ) * Complex.I) + lg (1 - (1 / 2 + (t : ℂ) * Complex.I)) =
      ((archKernel t : ℝ) : ℂ) := by
  have h := digamma_add_conj t
  have e1 : (1 / 2 + (t : ℂ) * Complex.I) / 2 = 1 / 4 + (t : ℂ) / 2 * Complex.I := by ring
  have e2 : (1 - (1 / 2 + (t : ℂ) * Complex.I)) / 2 = 1 / 4 - (t : ℂ) / 2 * Complex.I := by ring
  simp only [lg, e1, e2]
  have : -(Real.log π : ℂ) / 2 + Complex.digamma (1 / 4 + (t : ℂ) / 2 * Complex.I) / 2 +
      (-(Real.log π : ℂ) / 2 + Complex.digamma (1 / 4 - (t : ℂ) / 2 * Complex.I) / 2) =
      -(Real.log π : ℂ) + (Complex.digamma (1 / 4 + (t : ℂ) / 2 * Complex.I) +
        Complex.digamma (1 / 4 - (t : ℂ) / 2 * Complex.I)) / 2 := by ring
  rw [this, h, archKernel]
  push_cast
  ring

/-- The derivative of the Tate multiplier at a point of the critical line is `γ(s)·k(t)`. -/
theorem hasDerivAt_tate_critical (t : ℝ) :
    HasDerivAt tate (tate (1 / 2 + (t : ℂ) * Complex.I) * ((archKernel t : ℝ) : ℂ))
      (1 / 2 + (t : ℂ) * Complex.I) := by
  have := hasDerivAt_tate (s := 1 / 2 + (t : ℂ) * Complex.I) (by simp) (by simp; norm_num)
  rwa [lg_add_critical] at this

/-- **The log-derivative of the Tate multiplier on the critical line is the archimedean kernel.**
`(γ′/γ)(½+it) = archKernel t`, in particular real. -/
theorem logDeriv_tate_critical (t : ℝ) :
    logDeriv tate (1 / 2 + (t : ℂ) * Complex.I) = ((archKernel t : ℝ) : ℂ) := by
  have hne : tate (1 / 2 + (t : ℂ) * Complex.I) ≠ 0 := by
    unfold tate
    refine div_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by simp))
      (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; norm_num))
  rw [logDeriv_apply, (hasDerivAt_tate_critical t).deriv]
  exact mul_div_cancel_left₀ _ hne

/-- `|Γℝ(½+it)| = |Γℝ(½−it)|`. -/
theorem norm_Gammaℝ_critical (t : ℝ) :
    ‖Complex.Gammaℝ (1 - (1 / 2 + (t : ℂ) * Complex.I))‖ = ‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I)‖ := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, norm_mul, norm_mul]
  congr 1
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos pi_pos, Complex.norm_cpow_eq_rpow_re_of_pos pi_pos]
    congr 1; simp; norm_num
  · have e : (1 - (1 / 2 + (t : ℂ) * Complex.I)) / 2 =
        (starRingEnd ℂ) ((1 / 2 + (t : ℂ) * Complex.I) / 2) := by
      simp [map_add, map_mul, map_div₀, map_ofNat]; ring
    rw [e, Complex.Gamma_conj, Complex.norm_conj]

/-- **The Tate multiplier is unitary on the critical line**: `|γ(½+it)| = 1`. -/
theorem norm_tate_critical (t : ℝ) : ‖tate (1 / 2 + (t : ℂ) * Complex.I)‖ = 1 := by
  unfold tate
  rw [norm_div, norm_Gammaℝ_critical]
  exact div_self (norm_ne_zero_iff.2 (Complex.Gammaℝ_ne_zero_of_re_pos (by simp)))


/-! ### Target (1): Tate's local functional equation on the dilated Gaussians -/

/-- `∫₀^∞ e^{−πu²} u^{s−1} du = Γℝ(s)/2` (copied from `BerryKeating.lean`). -/
theorem mellin_gaussian {s : ℂ} (hs : 0 < s.re) :
    mellin (fun u : ℝ => ((exp (-π * u ^ 2) : ℝ) : ℂ)) s = Complex.Gammaℝ s / 2 := by
  have h1 : (fun u : ℝ => ((exp (-π * u ^ 2) : ℝ) : ℂ)) =
      fun u => (fun t : ℝ => ((exp (-π * t) : ℝ) : ℂ)) (u ^ (2 : ℝ)) := by
    funext u; simp
  have hs2 : 0 < (s / 2).re := by simpa using hs
  have h2 : mellin (fun t : ℝ => ((exp (-π * t) : ℝ) : ℂ)) (s / 2) =
      (1 / (π : ℂ)) ^ (s / 2) * Complex.Gamma (s / 2) := by
    rw [← Complex.integral_cpow_mul_exp_neg_mul_Ioi hs2 pi_pos]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp [smul_eq_mul, Complex.ofReal_exp]
  have h3 : (1 / (π : ℂ)) ^ (s / 2) = (π : ℂ) ^ (-s / 2) := by
    rw [one_div, Complex.inv_cpow _ _ (by simp [Complex.arg_ofReal_of_nonneg pi_pos.le, pi_pos.ne]),
      ← Complex.cpow_neg, neg_div]
  rw [h1, mellin_comp_rpow (fun t : ℝ => ((exp (-π * t) : ℝ) : ℂ)) s 2,
    show (s / ((2 : ℝ) : ℂ)) = s / 2 by push_cast; rfl, h2, h3, Complex.Gammaℝ_def]
  simp; ring

/-- The dilated Gaussian `u ↦ e^{−π c² u²}` (`c > 0`; `c = 1` is the self-dual Gaussian, `c² = a` of the
brief), as a complex valued function. -/
noncomputable def gaussC (c : ℝ) (u : ℝ) : ℂ := ((Real.exp (-π * (c * u) ^ 2) : ℝ) : ℂ)

/-- Mellin transform of the dilated Gaussian: `𝓜(gaussC c)(s) = c^{−s} Γℝ(s)/2`. -/
theorem mellin_gaussC {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    mellin (gaussC c) s = (c : ℂ) ^ (-s) * (Complex.Gammaℝ s / 2) := by
  have h : gaussC c = fun u => (fun t : ℝ => ((exp (-π * t ^ 2) : ℝ) : ℂ)) (c * u) := rfl
  rw [h, mellin_comp_mul_left (fun t : ℝ => ((exp (-π * t ^ 2) : ℝ) : ℂ)) s hc, smul_eq_mul,
    mellin_gaussian hs]

/-- Fourier transform of the dilated Gaussian (`e^{−2πixξ}` convention):
`𝓕(e^{−πc²u²})(w) = c⁻¹ e^{−π w²/c²}`. This is where Planck's `h` is `1`: the self-dual Gaussian is `c = 1`. -/
theorem fourier_gaussC {c : ℝ} (hc : 0 < c) : 𝓕 (gaussC c) = fun w => (c : ℂ)⁻¹ • gaussC c⁻¹ w := by
  have hb : 0 < (((c ^ 2 : ℝ)) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have h := fourier_gaussian_pi hb
  have e : gaussC c = fun x : ℝ => Complex.exp (-π * ((c ^ 2 : ℝ) : ℂ) * x ^ 2) := by
    funext x
    simp only [gaussC, Complex.ofReal_exp]
    congr 1
    push_cast; ring
  rw [e, h]
  funext w
  have hs : (((c ^ 2 : ℝ)) : ℂ) ^ (1 / 2 : ℂ) = (c : ℂ) := by
    have h1 : (((c ^ 2 : ℝ)) : ℂ) ^ (1 / 2 : ℂ) = (((c ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by positivity)]; norm_num
    rw [h1, ← Real.sqrt_eq_rpow, Real.sqrt_sq hc.le]
  rw [hs]
  simp only [gaussC, Complex.ofReal_exp, smul_eq_mul]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [one_div]
  congr 2
  push_cast
  field_simp


/-- **Tate's local functional equation for the dilated Gaussians.** For `c > 0` and `0 < Re s < 1`,
`𝓜(ĝ)(s) = [Γℝ(s)/Γℝ(1−s)] · 𝓜(g)(1−s)` with `g = e^{−πc²u²}` (Mellin transform on `(0,∞)`,
Fourier transform `e^{−2πixξ}`). The multiplier is `tate s = Γℝ(s)/Γℝ(1−s) = π^{½−s} Γ(s/2)/Γ((1−s)/2)`
(the brief wrote the inverse `Γℝ(1−s)/Γℝ(s)`; that is the multiplier in `𝓜g(1−s) = γ·𝓜ĝ(s)`). -/
theorem tate_gaussC {c : ℝ} (hc : 0 < c) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    mellin (𝓕 (gaussC c)) s = tate s * mellin (gaussC c) (1 - s) := by
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hG : Complex.Gammaℝ (1 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using h1)
  rw [fourier_gaussC hc, mellin_const_smul, mellin_gaussC hci h0, mellin_gaussC hc (by simpa using h1)]
  unfold tate
  have e1 : ((c⁻¹ : ℝ) : ℂ) ^ (-s) = (c : ℂ) ^ s := by
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by simp [Complex.arg_ofReal_of_nonneg hc.le, pi_pos.ne]),
      Complex.cpow_neg, inv_inv]
  have e2 : (c : ℂ) ^ (-(1 - s)) = (c : ℂ) ^ s * (c : ℂ)⁻¹ := by
    rw [neg_sub, sub_eq_add_neg, Complex.cpow_add _ _ hc', Complex.cpow_neg_one, mul_comm]
  rw [e1, e2, smul_eq_mul]
  field_simp


/-! ### Target (4a): the Weil kernel is minimised at `t = 0` -/

/-- The real part of the sealed digamma series at `¼ + iy`:
`∑ₘ [1/(m+1) − (m+¼)/((m+¼)²+y²)] = Re ψ(¼+iy) + γ` (copied from `BKDensity.lean`). -/
theorem hasSum_re_digamma (y : ℝ) :
    HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1) - ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + y ^ 2))
      ((Complex.digamma (1 / 4 + (y : ℂ) * Complex.I)).re + Real.eulerMascheroniConstant) := by
  have h := RH.DigammaSeries.hasSum_digamma_of_re_pos (z₀ := 1 / 4 + (y : ℂ) * Complex.I) (by simp)
  have h2 := ((Complex.hasSum_iff _ _).1 h).1
  convert h2 using 1
  · funext m
    simp only [Complex.sub_re, Complex.inv_re, Complex.normSq_apply]
    simp
    ring
  · simp

/-- `archKernel t` in terms of the real digamma series at `y = t/2`. -/
theorem archKernel_eq (t : ℝ) :
    archKernel t = (Complex.digamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * Complex.I)).re - Real.log π := by
  unfold archKernel
  congr 4
  push_cast; ring

/-- **Monotonicity of the archimedean kernel in `|t|`.** Each term of the digamma series increases
with `|t|`, so `archKernel t ≤ archKernel u` whenever `|t| ≤ |u|`. -/
theorem archKernel_mono {t u : ℝ} (h : |t| ≤ |u|) : archKernel t ≤ archKernel u := by
  rw [archKernel_eq, archKernel_eq]
  have h1 := hasSum_re_digamma (t / 2)
  have h2 := hasSum_re_digamma (u / 2)
  have hle : ∀ m : ℕ, 1 / ((m : ℝ) + 1) - ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + (t / 2) ^ 2) ≤
      1 / ((m : ℝ) + 1) - ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + (u / 2) ^ 2) := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hsq : (t / 2) ^ 2 ≤ (u / 2) ^ 2 := by
      have : t ^ 2 ≤ u ^ 2 := by simpa using sq_le_sq.2 h
      nlinarith
    have : ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + (u / 2) ^ 2) ≤
        ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + (t / 2) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  have := hasSum_le hle h1 h2
  linarith

/-- `archKernel` is even. -/
theorem archKernel_neg (t : ℝ) : archKernel (-t) = archKernel t :=
  le_antisymm (archKernel_mono (by simp)) (archKernel_mono (by simp))

/-- **`archKernel t ≥ archKernel 0 = ψ(¼) − log π`** for every `t`. -/
theorem archKernel_zero_le (t : ℝ) : archKernel 0 ≤ archKernel t :=
  archKernel_mono (by simp)

/-- `archKernel 0 = ψ(¼) − log π`. -/
theorem archKernel_zero : archKernel 0 = (Complex.digamma (1 / 4)).re - Real.log π := by
  simp [archKernel]


/-! ### The Mellin–Plancherel layer (copied from `BKPlancherel.lean`, Mathlib only)

The log variable `v = e^{−u}` turns the Mellin transform of `ξ` on `Re s = ½` into the Fourier transform of
`ψ(u) = e^{−u/2} ξ(e^{−u})` (`mellin_eq_fourier`). -/

/-- The throat's ground state `ξ` has Mellin spectrum `2^{1/4} Γℝ(s)/2`. -/
theorem mellin_xi {s : ℂ} (hs : 0 < s.re) :
    mellin (fun u => ((xi u : ℝ) : ℂ)) s = ((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Complex.Gammaℝ s / 2) := by
  have h : (fun u => ((xi u : ℝ) : ℂ)) =
      fun u => ((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) • ((exp (-π * u ^ 2) : ℝ) : ℂ) := by
    funext u; simp [xi]
  rw [h, mellin_const_smul, mellin_gaussian hs, smul_eq_mul]

/-- The log-variable ground state `ψ(u) = e^{−u/2} ξ(e^{−u})` (complex valued). -/
noncomputable def psi (u : ℝ) : ℂ := ((Real.exp (-(1 / 2) * u) * xi (Real.exp (-u)) : ℝ) : ℂ)

/-- `𝓕ψ(w) = 2^{1/4} Γℝ(½ + 2πiw)/2`: the Fourier transform of the log-variable ground state is its Mellin spectrum on the critical line. -/
theorem fourier_psi (w : ℝ) :
    𝓕 psi w = ((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (Complex.Gammaℝ (1 / 2 + ((2 * π * w : ℝ) : ℂ) * Complex.I) / 2) := by
  have hs : 0 < ((1 / 2 : ℂ) + ((2 * π * w : ℝ) : ℂ) * Complex.I).re := by simp
  rw [← mellin_xi hs, mellin_eq_fourier]
  have h1 : ((1 / 2 : ℂ) + ((2 * π * w : ℝ) : ℂ) * Complex.I).im / (2 * π) = w := by
    simp
  rw [h1]
  have h2 : psi = fun u => Real.exp (-((1 / 2 : ℂ) + ((2 * π * w : ℝ) : ℂ) * Complex.I).re * u) •
      ((xi (Real.exp (-u)) : ℝ) : ℂ) := by
    funext u
    simp [psi]
  rw [h2]

/-! ### The substitution `v = e^{−u}` -/

/-- The image of `u ↦ e^{−u}` is `(0,∞)`. -/
theorem rexp_neg_image : (Real.exp ∘ Neg.neg) '' Set.univ = Set.Ioi (0 : ℝ) := by
  rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ, Real.range_exp]

/-- Derivative of `u ↦ e^{−u}`. -/
theorem rexp_neg_hasDeriv : ∀ x ∈ (Set.univ : Set ℝ),
    HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) Set.univ x :=
  fun x _ => mul_neg_one (Real.exp (-x)) ▸
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt

/-- `u ↦ e^{−u}` is injective. -/
theorem rexp_neg_injOn : (Set.univ : Set ℝ).InjOn (Real.exp ∘ Neg.neg) :=
  Real.exp_injective.injOn.comp neg_injective.injOn (Set.univ.mapsTo_univ _)

/-- `∫_{v>0} G(v) dv = ∫_ℝ G(e^{−u}) e^{−u} du`. -/
theorem integral_Ioi_eq_exp_neg (G : ℝ → ℝ) :
    ∫ v in Set.Ioi (0 : ℝ), G v = ∫ u, G (Real.exp (-u)) * Real.exp (-u) := by
  rw [← rexp_neg_image, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    rexp_neg_hasDeriv rexp_neg_injOn]
  rw [Measure.restrict_univ]
  congr 1; funext u
  simp [abs_of_pos (Real.exp_pos _), mul_comm]

/-- `G` is integrable on `(0,∞)` iff `u ↦ G(e^{−u}) e^{−u}` is integrable on `ℝ`. -/
theorem integrable_Ioi_iff_exp_neg (G : ℝ → ℝ) :
    IntegrableOn G (Set.Ioi (0 : ℝ)) ↔ Integrable (fun u => G (Real.exp (-u)) * Real.exp (-u)) := by
  rw [← rexp_neg_image, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    rexp_neg_hasDeriv rexp_neg_injOn, integrableOn_univ]
  refine integrable_congr (Filter.Eventually.of_forall fun u => ?_)
  simp [abs_of_pos (Real.exp_pos _), mul_comm]

/-- The real-valued log-variable ground state. -/
noncomputable def r (u : ℝ) : ℝ := Real.exp (-(1 / 2) * u) * xi (Real.exp (-u))

/-- `ψ` is the real function `r` cast to `ℂ`. -/
theorem psi_eq (u : ℝ) : psi u = ((r u : ℝ) : ℂ) := rfl

/-- `r` is continuous. -/
theorem continuous_r : Continuous r := by
  unfold r xi; fun_prop

/-- `r(u) = G(e^{−u}) e^{−u}` with `G(v) = v^{−1/2} ξ(v)`. -/
theorem r_eq_comp (u : ℝ) :
    r u = (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * xi v) (Real.exp (-u)) * Real.exp (-u) := by
  simp only [r]
  have h : Real.exp (-(1 / 2) * u) =
      Real.exp (-u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u) := by
    rw [← Real.exp_mul, ← Real.exp_add]; ring_nf
  rw [h]; ring

/-- `r` is integrable. -/
theorem integrable_r : Integrable r := by
  have h : IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * xi v) (Set.Ioi 0) := by
    have := Integrable.const_mul
      (integrableOn_rpow_mul_exp_neg_mul_sq pi_pos (s := -(1 / 2)) (by norm_num)) (2 ^ (1 / 4 : ℝ))
    refine this.congr (Filter.Eventually.of_forall fun v => ?_)
    simp only [xi]; ring
  have := (integrable_Ioi_iff_exp_neg _).1 h
  exact this.congr (Filter.Eventually.of_forall fun u => (r_eq_comp u).symm)

/-! ### Decay of the Mellin spectrum on the critical line -/

/-- `‖Γ(z)‖ ≤ Γ(Re z)` for `Re z > 0`. -/
theorem norm_Gamma_le {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, Real.Gamma_eq_integral hz]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx' : (0 : ℝ) < x := hx
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx']
  simp

/-- `‖Γ(¼ + iy)‖ · (1/16 + y²) ≤ Γ(9/4)`: quadratic decay on the line `Re = ¼`. -/
theorem norm_Gamma_quarter_le (y : ℝ) :
    ‖Complex.Gamma (1 / 4 + (y : ℂ) * Complex.I)‖ * (1 / 16 + y ^ 2) ≤ Real.Gamma (9 / 4) := by
  set z : ℂ := 1 / 4 + (y : ℂ) * Complex.I with hz
  have hzre : z.re = 1 / 4 := by simp [hz]
  have hz0 : z ≠ 0 := by intro h; rw [h] at hzre; simp at hzre
  have hz1 : z + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hzre] at this; linarith
  have e : Complex.Gamma (z + 1 + 1) = (z + 1) * (z * Complex.Gamma z) := by
    rw [Complex.Gamma_add_one _ hz1, Complex.Gamma_add_one _ hz0]
  have hb : ‖Complex.Gamma (z + 1 + 1)‖ ≤ Real.Gamma (9 / 4) := by
    have h := norm_Gamma_le (z := z + 1 + 1) (by simp [hzre]; norm_num)
    have : (z + 1 + 1).re = 9 / 4 := by simp [hzre]; norm_num
    rwa [this] at h
  rw [e, norm_mul, norm_mul] at hb
  have hn : ‖z‖ ^ 2 = 1 / 16 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [hz]; ring
  have hn1 : ‖z‖ ≤ ‖z + 1‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [hz]; nlinarith
  rw [← hn]
  calc ‖Complex.Gamma z‖ * ‖z‖ ^ 2 = ‖Complex.Gamma z‖ * (‖z‖ * ‖z‖) := by ring
    _ ≤ ‖Complex.Gamma z‖ * (‖z‖ * ‖z + 1‖) := by
        gcongr
    _ = ‖z + 1‖ * (‖z‖ * ‖Complex.Gamma z‖) := by ring
    _ ≤ _ := hb

/-- `‖𝓕ψ(w)‖ = (2^{1/4}/2 · π^{−1/4}) ‖Γ(¼ + iπw)‖`. -/
theorem norm_fourier_psi (w : ℝ) :
    ‖𝓕 psi w‖ = (2 ^ (1 / 4 : ℝ) / 2 * π ^ (-(1 / 4) : ℝ)) *
      ‖Complex.Gamma (1 / 4 + ((π * w : ℝ) : ℂ) * Complex.I)‖ := by
  rw [fourier_psi, norm_mul, Complex.norm_real, Complex.Gammaℝ_def, norm_div, norm_mul]
  have hs : (-(1 / 2 + ((2 * π * w : ℝ) : ℂ) * Complex.I) / 2) =
      -(1 / 4 : ℂ) + (-((π * w : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  have hs2 : (1 / 2 + ((2 * π * w : ℝ) : ℂ) * Complex.I) / 2 =
      1 / 4 + ((π * w : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hs2]
  have hp : ‖(π : ℂ) ^ (-(1 / 2 + ((2 * π * w : ℝ) : ℂ) * Complex.I) / 2)‖ = π ^ (-(1 / 4) : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos pi_pos, hs]; simp
  rw [hp, Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp; ring

/-- `‖𝓕ψ(w)‖ ≤ K/(1 + (4πw)²)`. -/
theorem norm_fourier_psi_le (w : ℝ) :
    ‖𝓕 psi w‖ ≤ (2 ^ (1 / 4 : ℝ) / 2 * π ^ (-(1 / 4) : ℝ) * (16 * Real.Gamma (9 / 4))) *
      (1 + (4 * π * w) ^ 2)⁻¹ := by
  rw [norm_fourier_psi]
  have h := norm_Gamma_quarter_le (π * w)
  have hN : 0 < 1 / 16 + (π * w) ^ 2 := by positivity
  have h1 : ‖Complex.Gamma (1 / 4 + ((π * w : ℝ) : ℂ) * Complex.I)‖ ≤
      16 * Real.Gamma (9 / 4) * (1 + (4 * π * w) ^ 2)⁻¹ := by
    have e : 1 / 16 + (π * w) ^ 2 = (1 + (4 * π * w) ^ 2) / 16 := by ring
    rw [e] at h
    have hp : 0 < 1 + (4 * π * w) ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hp]
    nlinarith
  have hc : 0 ≤ 2 ^ (1 / 4 : ℝ) / 2 * π ^ (-(1 / 4) : ℝ) := by positivity
  calc _ ≤ (2 ^ (1 / 4 : ℝ) / 2 * π ^ (-(1 / 4) : ℝ)) * (16 * Real.Gamma (9 / 4) * (1 + (4 * π * w) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left h1 hc
    _ = _ := by ring

/-- `ψ` is integrable. -/
theorem integrable_psi : Integrable psi := integrable_r.ofReal

/-- `𝓕ψ` is continuous. -/
theorem continuous_fourier_psi : Continuous (𝓕 psi) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ integrable_psi

/-- The Mellin spectrum of the ground state is integrable on the critical line (decay `O(1/t²)`). -/
theorem integrable_fourier_psi : Integrable (𝓕 psi) := by
  have hg : Integrable (fun w : ℝ => (2 ^ (1 / 4 : ℝ) / 2 * π ^ (-(1 / 4) : ℝ) * (16 * Real.Gamma (9 / 4))) *
      (1 + (4 * π * w) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_mul_left' (R := 4 * π) (by positivity)).const_mul _
  exact hg.mono' continuous_fourier_psi.aestronglyMeasurable
    (Filter.Eventually.of_forall norm_fourier_psi_le)


/-- Self-adjointness of `𝓕` on `ℝ`: `∫ 𝓕 f · g = ∫ f · 𝓕 g`. -/
theorem integral_fourier_mul {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ w, 𝓕 f w * g w = ∫ u, f u * 𝓕 g u := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume)
    (ν := volume) Real.continuous_fourierChar continuous_inner hf hg
  simpa using! this


/-- `ψ` is continuous. -/
theorem continuous_psi : Continuous psi := Complex.continuous_ofReal.comp continuous_r


/-- `ψ` is real, so `𝓕ψ(−w) = conj 𝓕ψ(w)`. -/
theorem fourier_psi_neg (w : ℝ) : 𝓕 psi (-w) = (starRingEnd ℂ) (𝓕 psi w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, psi_eq, Complex.conj_ofReal]
  congr 2
  simp


/-- `ξ` is even. -/
theorem xi_neg (u : ℝ) : xi (-u) = xi u := by simp [xi]


/-- The Mellin spectrum of the ground state on the critical line: `𝓜ξ(½ + it)`. -/
noncomputable def specM (t : ℝ) : ℂ := mellin (fun u => ((xi u : ℝ) : ℂ)) (1 / 2 + (t : ℂ) * Complex.I)

/-- `𝓕ψ(t/2π) = 𝓜ξ(½ + it)`. -/
theorem fourier_psi_eq_specM (w : ℝ) : 𝓕 psi w = specM (2 * π * w) := by
  rw [fourier_psi, specM, mellin_xi (by simp)]


/-! ### The logarithm: `ln|u|` is `d/ds` on the Mellin side -/

/-- `ξ` as a complex valued function. -/
noncomputable def xiC (v : ℝ) : ℂ := ((xi v : ℝ) : ℂ)

/-- `ξ > 0`. -/
theorem xi_pos (v : ℝ) : 0 < xi v := by unfold xi; positivity

/-- `ξ` is continuous. -/
theorem continuous_xi : Continuous xi := by unfold xi; fun_prop

/-- `ξ(t) = O(t⁻²)` at `+∞`. -/
theorem xiC_isBigO_top : xiC =O[Filter.atTop] (fun v : ℝ => v ^ (-(2 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound (2 ^ (1 / 4 : ℝ)) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with v hv
  have hv0 : 0 < v := by linarith
  rw [Real.rpow_neg hv0.le, Real.rpow_two, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg v))]
  simp only [xiC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (xi_pos v)]
  unfold xi
  have h1 : v ^ 2 ≤ π * v ^ 2 := by nlinarith [pi_gt_three, sq_nonneg v]
  have h2 : v ^ 2 ≤ Real.exp (π * v ^ 2) := by
    have := Real.add_one_le_exp (π * v ^ 2); linarith
  have h3 : Real.exp (-π * v ^ 2) ≤ (v ^ 2)⁻¹ := by
    rw [show -π * v ^ 2 = -(π * v ^ 2) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) h2
  calc 2 ^ (1 / 4 : ℝ) * Real.exp (-π * v ^ 2) ≤ 2 ^ (1 / 4 : ℝ) * (v ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- `ξ(t) = O(1)` at `0⁺`. -/
theorem xiC_isBigO_bot : xiC =O[nhdsWithin 0 (Set.Ioi 0)] (fun v : ℝ => v ^ (-(0 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound (2 ^ (1 / 4 : ℝ)) (Filter.Eventually.of_forall fun v => ?_)
  simp only [xiC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (xi_pos v), neg_zero,
    Real.rpow_zero, norm_one, mul_one]
  unfold xi
  have : Real.exp (-π * v ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [pi_pos, sq_nonneg v])
  calc 2 ^ (1 / 4 : ℝ) * Real.exp (-π * v ^ 2) ≤ 2 ^ (1 / 4 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- **`ln` is `d/ds`.** On `0 < Re s < 2`, `HasDerivAt (𝓜ξ) (𝓜(ln·ξ)) s`, with the Mellin integral of `ln·ξ` convergent. -/
theorem mellin_log_xi_hasDerivAt {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 2) :
    MellinConvergent (fun t => Real.log t • xiC t) s ∧
      HasDerivAt (mellin xiC) (mellin (fun t => Real.log t • xiC t) s) s :=
  mellin_hasDerivAt_of_isBigO_rpow (a := 2) (b := 0)
    ((Complex.continuous_ofReal.comp continuous_xi).continuousOn.locallyIntegrableOn measurableSet_Ioi) xiC_isBigO_top h1 xiC_isBigO_bot h0

/-- `𝓜ξ(s) = 2^{1/4} Γℝ(s)/2`. -/
theorem mellin_xiC {s : ℂ} (hs : 0 < s.re) :
    mellin xiC s = ((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Complex.Gammaℝ s / 2) := mellin_xi hs

/-- **The Mellin transform of `ln·ξ`** is the Mellin transform of `ξ` times the log-derivative of `Γℝ`:
`𝓜(ln·ξ)(s) = 𝓜ξ(s) · (−½ log π + ½ ψ(s/2))` on `0 < Re s < 2`. -/
theorem mellin_log_xi {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 2) :
    mellin (fun t => Real.log t • xiC t) s = mellin xiC s * lg s := by
  obtain ⟨-, hd⟩ := mellin_log_xi_hasDerivAt h0 h1
  have hT : HasDerivAt (fun z : ℂ => ((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Complex.Gammaℝ z / 2))
      (((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Complex.Gammaℝ s * lg s / 2)) s :=
    ((hasDerivAt_Gammaℝ h0).div_const 2).const_mul _
  have hev : (fun z : ℂ => ((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Complex.Gammaℝ z / 2)) =ᶠ[nhds s] mellin xiC := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h0] with z hz
    exact (mellin_xiC hz).symm
  have hd2 : HasDerivAt (mellin xiC) (((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Complex.Gammaℝ s * lg s / 2)) s :=
    hT.congr_of_eventuallyEq hev.symm
  rw [hd.unique hd2, mellin_xiC h0]
  ring

/-- `ln·ξ` has a convergent Mellin integral at `½ + it`; hence `u ↦ u·ψ(u)` is integrable. -/
theorem integrable_mul_r : Integrable (fun u => u * r u) := by
  have hc := (mellin_log_xi_hasDerivAt (s := 1 / 2) (by norm_num) (by norm_num)).1
  have hG : IntegrableOn (fun v : ℝ => -Real.log v * (v ^ (-(1 / 2 : ℝ)) * xi v)) (Set.Ioi 0) := by
    refine hc.norm.mono' ?_ ?_
    · have : Measurable (fun v : ℝ => -Real.log v * (v ^ (-(1 / 2 : ℝ)) * xi v)) := by
        unfold xi; fun_prop
      exact this.aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun v hv => ?_)
      have hv' : (0 : ℝ) < v := hv
      simp only [norm_smul, xiC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (xi_pos v),
        Complex.norm_cpow_eq_rpow_re_of_pos hv']
      norm_num
      rw [abs_of_pos (Real.rpow_pos_of_pos hv' _), abs_of_pos (xi_pos v)]
      exact le_of_eq (by ring)
  have := (integrable_Ioi_iff_exp_neg _).1 hG
  refine this.congr (Filter.Eventually.of_forall fun u => ?_)
  show -Real.log (Real.exp (-u)) * (Real.exp (-u) ^ (-(1 / 2 : ℝ)) * xi (Real.exp (-u))) * Real.exp (-u) = u * r u
  rw [Real.log_exp, r_eq_comp u]
  ring

/-! ### Parseval against `ψ`, and the transform of `u·ψ(u)` -/

/-- `‖𝓕 f w‖ ≤ ‖f‖₁`. -/
theorem norm_fourier_le {f : ℝ → ℂ} (w : ℝ) : ‖𝓕 f w‖ ≤ ∫ x, ‖f x‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ ℝ) f w

/-- **Parseval against `ψ`.** For integrable `f`, `∫ f ψ = ∫ 𝓕f(w) · 𝓕ψ(−w) dw` (Fourier inversion for `ψ`
and `∫ 𝓕f · g = ∫ f · 𝓕g`). -/
theorem parseval_pair {f : ℝ → ℂ} (hf : Integrable f) :
    ∫ u, f u * psi u = ∫ w, 𝓕 f w * 𝓕 psi (-w) := by
  have hg : 𝓕⁻ psi = fun w => 𝓕 psi (-w) := funext (fourierInv_eq_fourier_neg psi)
  have hgi : Integrable (𝓕⁻ psi) := by
    rw [hg]; exact integrable_fourier_psi.comp_neg
  have hinv : 𝓕 (𝓕⁻ psi) = psi :=
    continuous_psi.fourier_fourierInv_eq integrable_psi integrable_fourier_psi
  have h := integral_fourier_mul hf hgi
  rw [hinv] at h
  rw [← h, hg]

/-- The Parseval integrand is integrable. -/
theorem integrable_parseval_pair {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun w => 𝓕 f w * 𝓕 psi (-w)) := by
  refine (integrable_fourier_psi.comp_neg).bdd_mul (c := ∫ x, ‖f x‖) ?_ (Filter.Eventually.of_forall fun w => norm_fourier_le w)
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf).aestronglyMeasurable

/-- `ψ₁(u) = u·ψ(u)`, the log-variable image of `−ln·ξ`. -/
noncomputable def psi1 (u : ℝ) : ℂ := ((u * r u : ℝ) : ℂ)

/-- `u·ψ(u)` is integrable. -/
theorem integrable_psi1 : Integrable psi1 := integrable_mul_r.ofReal

/-- `𝓕ψ₁(w) = −𝓜(ln·ξ)(½ + 2πiw)`: multiplication by `u` in the log variable is `−d/ds` on the Mellin side. -/
theorem fourier_psi1 (w : ℝ) :
    𝓕 psi1 w = -mellin (fun t => Real.log t • xiC t) (1 / 2 + ((2 * π * w : ℝ) : ℂ) * Complex.I) := by
  rw [mellin_eq_fourier]
  have h1 : ((1 / 2 : ℂ) + ((2 * π * w : ℝ) : ℂ) * Complex.I).im / (2 * π) = w := by
    simp
  rw [h1]
  have h2 : (fun u : ℝ => Real.exp (-((1 / 2 : ℂ) + ((2 * π * w : ℝ) : ℂ) * Complex.I).re * u) •
      (Real.log (Real.exp (-u)) • xiC (Real.exp (-u)))) = fun u => -psi1 u := by
    funext u
    simp only [psi1, r, xiC, Real.log_exp, Complex.real_smul]
    push_cast
    simp
    ring
  rw [h2, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp [integral_neg]

/-- `Re (Γℝ′/Γℝ)(½ + it) = ½ archKernel t`. -/
theorem re_lg_critical (t : ℝ) : (lg (1 / 2 + (t : ℂ) * Complex.I)).re = archKernel t / 2 := by
  have e1 : (1 / 2 + (t : ℂ) * Complex.I) / 2 = 1 / 4 + (t : ℂ) / 2 * Complex.I := by ring
  simp only [lg, e1, archKernel]
  simp
  ring

/-- The Parseval integrand for the pair `(ψ₁, ψ)`: `𝓕ψ₁(w) 𝓕ψ(−w) = −(Γℝ′/Γℝ)(½+2πiw) ‖𝓜ξ(½+2πiw)‖²`. -/
theorem pairing_psi1 (w : ℝ) : 𝓕 psi1 w * 𝓕 psi (-w) =
      -(lg (1 / 2 + ((2 * π * w : ℝ) : ℂ) * Complex.I)) * ((‖specM (2 * π * w)‖ ^ 2 : ℝ) : ℂ) := by
  have h0 : 0 < ((1 / 2 : ℂ) + ((2 * π * w : ℝ) : ℂ) * Complex.I).re := by simp
  have h1 : ((1 / 2 : ℂ) + ((2 * π * w : ℝ) : ℂ) * Complex.I).re < 2 := by simp; norm_num
  rw [fourier_psi1, mellin_log_xi h0 h1, fourier_psi_neg, fourier_psi_eq_specM]
  have : mellin xiC (1 / 2 + ((2 * π * w : ℝ) : ℂ) * Complex.I) = specM (2 * π * w) := rfl
  rw [this, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

/-- Real part of the Parseval integrand: `−(1/2) · archKernel(2πw) · ‖𝓜ξ(½+2πiw)‖²`. -/
theorem re_pairing_psi1 (w : ℝ) :
    (-(lg (1 / 2 + ((2 * π * w : ℝ) : ℂ) * Complex.I)) * ((‖specM (2 * π * w)‖ ^ 2 : ℝ) : ℂ)).re =
      -(1 / 2) * (archKernel (2 * π * w) * ‖specM (2 * π * w)‖ ^ 2) := by
  rw [Complex.re_mul_ofReal, Complex.neg_re, re_lg_critical]
  ring

/-- `archKernel(t) · ‖𝓜ξ(½+it)‖²` is integrable in `t`. -/
theorem integrable_arch_specM : Integrable (fun t : ℝ => archKernel t * ‖specM t‖ ^ 2) := by
  have hint := (integrable_parseval_pair integrable_psi1).congr
    (Filter.Eventually.of_forall fun w => pairing_psi1 w)
  have h2 := hint.re
  simp only [RCLike.re_to_complex, re_pairing_psi1] at h2
  have h3 : Integrable (fun w : ℝ => archKernel (2 * π * w) * ‖specM (2 * π * w)‖ ^ 2) := by
    simpa using h2.const_mul (-2)
  exact (integrable_comp_mul_left_iff (fun t : ℝ => archKernel t * ‖specM t‖ ^ 2)
    (by positivity : (2 * π : ℝ) ≠ 0)).1 h3

/-- **The first moment of `r² = e^{−u}ξ(e^{−u})²` in the Mellin picture** (Parseval for the pair `(ψ₁, ψ)`):
`∫ u·r(u)² du = −(1/4π) ∫_ℝ archKernel(t) ‖𝓜ξ(½+it)‖² dt`. -/
theorem integral_mul_r_sq_spectral :
    ∫ u, u * r u ^ 2 = -(1 / (4 * π)) * ∫ t : ℝ, archKernel t * ‖specM t‖ ^ 2 := by
  have h := parseval_pair integrable_psi1
  have hL : ∫ u, psi1 u * psi u = ((∫ u, u * r u ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [psi1, psi_eq]
    push_cast; ring
  have hR := pairing_psi1
  rw [hL] at h
  simp_rw [hR] at h
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re] at hre
  have hint : Integrable (fun w : ℝ => -(lg (1 / 2 + ((2 * π * w : ℝ) : ℂ) * Complex.I)) *
      ((‖specM (2 * π * w)‖ ^ 2 : ℝ) : ℂ)) := by
    have := integrable_parseval_pair integrable_psi1
    refine this.congr (Filter.Eventually.of_forall fun w => hR w)
  have hre2 := integral_re hint
  simp only [RCLike.re_to_complex] at hre2
  rw [← hre2] at hre
  have hpt := re_pairing_psi1
  simp_rw [hpt] at hre
  rw [integral_const_mul] at hre
  have hc := Measure.integral_comp_mul_left (fun t : ℝ => archKernel t * ‖specM t‖ ^ 2) (2 * π)
  have hpi : (0 : ℝ) < 2 * π := by positivity
  rw [abs_of_pos (inv_pos.mpr hpi), smul_eq_mul] at hc
  rw [hre, hc]
  field_simp
  ring

/-! ### Normalisation: `∫ ‖𝓜ξ(½+it)‖² dt = π` -/

/-- `∫₀^∞ ξ² = ½`. -/
theorem half_line_xi_sq : ∫ v in Set.Ioi (0 : ℝ), xi v ^ 2 = 1 / 2 := by
  have h := integral_comp_abs (f := fun v : ℝ => xi v ^ 2)
  have h2 : ∫ v : ℝ, xi |v| ^ 2 = ∫ v, xi v * xi v := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    show xi |v| ^ 2 = xi v * xi v
    rcases abs_choice v with h | h <;> rw [h]
    · ring
    · rw [xi_neg]; ring
  rw [h2, xi_normalized_vendored] at h
  linarith

/-- `∫ r² = ½`. -/
theorem integral_r_sq : ∫ u, r u ^ 2 = 1 / 2 := by
  have h := integral_Ioi_eq_exp_neg (fun v : ℝ => xi v ^ 2)
  rw [half_line_xi_sq] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [r]
  rw [mul_pow, ← Real.exp_nat_mul]
  have : ((2 : ℕ) : ℝ) * (-(1 / 2) * u) = -u := by push_cast; ring
  rw [this]; ring

/-- The two-sided pairing `ψ·ψ`, in the Mellin variable. -/
theorem pairing_psi (w : ℝ) : 𝓕 psi w * 𝓕 psi (-w) = ((‖specM (2 * π * w)‖ ^ 2 : ℝ) : ℂ) := by
  rw [fourier_psi_neg, fourier_psi_eq_specM, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `‖𝓜ξ(½+it)‖²` is integrable in `t`. -/
theorem integrable_specM_sq : Integrable (fun t : ℝ => ‖specM t‖ ^ 2) := by
  have hint := (integrable_parseval_pair integrable_psi).congr
    (Filter.Eventually.of_forall fun w => pairing_psi w)
  have h2 := hint.re
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at h2
  exact (integrable_comp_mul_left_iff (fun t : ℝ => ‖specM t‖ ^ 2)
    (by positivity : (2 * π : ℝ) ≠ 0)).1 h2

/-- **Normalisation (Mellin–Plancherel for `ξ`).** `∫_ℝ ‖𝓜ξ(½+it)‖² dt = π`. -/
theorem integral_specM_sq : ∫ t : ℝ, ‖specM t‖ ^ 2 = π := by
  have h := parseval_pair integrable_psi
  have hL : ∫ u, psi u * psi u = ((∫ u, r u ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [psi_eq]; push_cast; ring
  rw [hL, integral_r_sq] at h
  simp_rw [pairing_psi] at h
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re] at hre
  have hre2 := integral_re ((integrable_parseval_pair integrable_psi).congr
    (Filter.Eventually.of_forall fun w => pairing_psi w))
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at hre2
  rw [← hre2] at hre
  have hc := Measure.integral_comp_mul_left (fun t : ℝ => ‖specM t‖ ^ 2) (2 * π)
  have hpi : (0 : ℝ) < 2 * π := by positivity
  rw [abs_of_pos (inv_pos.mpr hpi), smul_eq_mul] at hc
  rw [hc] at hre
  field_simp at hre
  linarith

/-! ### The Heisenberg logarithmic functional `∫ ln|u| f² + ∫ ln|w| (𝓕f)²` -/

/-- A function that is integrable on `(0,∞)` and even is integrable. -/
theorem integrable_of_even {F : ℝ → ℝ} (he : ∀ u, F (-u) = F u)
    (h : IntegrableOn F (Set.Ioi 0)) : Integrable F := by
  have h1 : IntegrableOn F (Set.Iio 0) := by
    have := IntegrableOn.comp_neg_Iio (c := (0 : ℝ)) (f := F) (by simpa using h)
    simpa [he] using this
  have h2 : IntegrableOn F (Set.Ici 0) := Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h
  have h3 : IntegrableOn F (Set.Iio 0 ∪ Set.Ici 0) := h1.union h2
  rwa [Set.Iio_union_Ici, integrableOn_univ] at h3

/-- `ln·ξ` is integrable on `(0,∞)`. -/
theorem integrableOn_log_xi : IntegrableOn (fun v : ℝ => Real.log v * xi v) (Set.Ioi 0) := by
  have hc := (mellin_log_xi_hasDerivAt (s := 1) (by norm_num) (by norm_num)).1
  refine hc.norm.mono' ?_ ?_
  · have : Measurable (fun v : ℝ => Real.log v * xi v) := by unfold xi; fun_prop
    exact this.aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun v hv => ?_)
    have hv' : (0 : ℝ) < v := hv
    simp only [norm_smul, xiC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (xi_pos v),
      Complex.norm_cpow_eq_rpow_re_of_pos hv']
    simp [abs_mul, abs_of_pos (xi_pos v)]

/-- `ln·ξ²` is integrable on `(0,∞)`. -/
theorem integrableOn_log_xi_sq : IntegrableOn (fun v : ℝ => Real.log v * xi v ^ 2) (Set.Ioi 0) := by
  have h := integrableOn_log_xi.mul_bdd (g := xi) (c := 2 ^ (1 / 4 : ℝ))
    continuous_xi.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  · exact IntegrableOn.congr_fun h (fun v _ => by ring) measurableSet_Ioi
  · rw [Real.norm_eq_abs, abs_of_pos (xi_pos v)]
    unfold xi
    have : Real.exp (-π * v ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [pi_pos, sq_nonneg v])
    calc 2 ^ (1 / 4 : ℝ) * Real.exp (-π * v ^ 2) ≤ 2 ^ (1 / 4 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring

/-- `ln|u|·ξ(u)²` is integrable on `ℝ`. -/
theorem integrable_log_xi_sq : Integrable (fun u : ℝ => Real.log |u| * xi u ^ 2) := by
  refine integrable_of_even (fun u => by simp [xi_neg]) ?_
  refine integrableOn_log_xi_sq.congr_fun (fun v hv => ?_) measurableSet_Ioi
  have hv' : (0 : ℝ) < v := hv
  simp [abs_of_pos hv']

/-- `ξ²` is integrable. -/
theorem integrable_xi_sq : Integrable (fun u : ℝ => xi u ^ 2) := by
  have h : Integrable (fun u : ℝ => (2 ^ (1 / 4 : ℝ)) ^ 2 * Real.exp (-(2 * π) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  show (2 ^ (1 / 4 : ℝ)) ^ 2 * Real.exp (-(2 * π) * u ^ 2) = (xi u) ^ 2
  unfold xi
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast; ring

/-- `ln|u|`-moment of `f²`: `∫ ln|u| f(u)² du`. -/
noncomputable def lnMoment (f : ℝ → ℝ) : ℝ := ∫ u, Real.log |u| * f u ^ 2

/-- `|𝓕f|` for real `f`, the Fourier amplitude (`e^{−2πiuw}` convention, Planck's `h = 1`). -/
noncomputable def fhat (f : ℝ → ℝ) (w : ℝ) : ℝ := ‖𝓕 (fun u => ((f u : ℝ) : ℂ)) w‖

/-- **Heisenberg's logarithmic uncertainty functional** `⟨ln|x|⟩ + ⟨ln|p|⟩` (unnormalised:
`∫ ln|u| f² + ∫ ln|w| (𝓕f)²`). -/
noncomputable def heis (f : ℝ → ℝ) : ℝ := lnMoment f + lnMoment (fhat f)

/-- `r(u)² = ξ(e^{−u})² e^{−u}`. -/
theorem r_sq_eq (u : ℝ) : r u ^ 2 = xi (Real.exp (-u)) ^ 2 * Real.exp (-u) := by
  simp only [r]
  rw [mul_pow, ← Real.exp_nat_mul]
  have : ((2 : ℕ) : ℝ) * (-(1 / 2) * u) = -u := by push_cast; ring
  rw [this]; ring

/-- `∫_ℝ ln|u| ξ² = −2 ∫ u r²`. -/
theorem lnMoment_xi_eq : lnMoment xi = -2 * ∫ u, u * r u ^ 2 := by
  unfold lnMoment
  have h := integral_comp_abs (f := fun v : ℝ => Real.log v * xi v ^ 2)
  have h2 : ∫ v : ℝ, Real.log |v| * xi v ^ 2 = ∫ v : ℝ, Real.log |v| * xi |v| ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    show Real.log |v| * xi v ^ 2 = Real.log |v| * xi |v| ^ 2
    rcases abs_choice v with h | h <;> rw [h]
    rw [xi_neg]
  rw [h2, h]
  have h3 := integral_Ioi_eq_exp_neg (fun v : ℝ => Real.log v * xi v ^ 2)
  rw [h3]
  have : ∀ u : ℝ, Real.log (Real.exp (-u)) * xi (Real.exp (-u)) ^ 2 * Real.exp (-u) = -(u * r u ^ 2) := by
    intro u; rw [Real.log_exp, r_sq_eq]; ring
  simp_rw [this]
  rw [integral_neg]; ring

/-- `𝓕ξ = ξ` (the Gaussian ground state is self-dual: `h = 1`). -/
theorem fourier_xiC (w : ℝ) : 𝓕 xiC w = xiC w := by
  have e : ∀ v : ℝ, xiC v = ((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * gaussC 1 v := by
    intro v; simp [xiC, gaussC, xi]
  have h1 := congrFun (fourier_gaussC (c := 1) one_pos) w
  simp only [inv_one, Complex.ofReal_one, one_smul] at h1
  rw [Real.fourier_real_eq_integral_exp_smul] at h1 ⊢
  simp_rw [e, smul_eq_mul, mul_left_comm _ ((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ), integral_const_mul]
  simp only [smul_eq_mul] at h1
  rw [h1]

/-- `|𝓕ξ| = ξ`. -/
theorem fhat_xi : fhat xi = xi := by
  funext w
  unfold fhat
  have : (fun u => ((xi u : ℝ) : ℂ)) = xiC := rfl
  rw [this, fourier_xiC]
  simp [xiC, abs_of_pos (xi_pos w)]

/-- **Item (3): the operator identity for the Gaussian ground state.**
`∫ ln|u| ξ(u)² du + ∫ ln|w| (𝓕ξ)(w)² dw = (1/π) ∫_ℝ archKernel(t) ‖𝓜ξ(½+it)‖² dt`:
the quadratic form of Heisenberg's `ln|x| + ln|p|` on `ξ` is the quadratic form of the Mellin multiplier
`archKernel`. Constants: `∫ ‖𝓜ξ‖² = π` (`integral_specM_sq`), `‖ξ‖₂ = 1`, so the right side is
`archKernel` averaged against the probability density `‖𝓜ξ‖²/π`. -/
theorem heis_xi : heis xi = (1 / π) * ∫ t : ℝ, archKernel t * ‖specM t‖ ^ 2 := by
  unfold heis
  rw [fhat_xi, lnMoment_xi_eq, integral_mul_r_sq_spectral]
  have hπ : π ≠ 0 := pi_pos.ne'
  field_simp
  ring

/-- **Item (4), abstract form: Beckner's constant from a spectral representation.** If a functional equals
`(1/π) ∫ archKernel · m` against a nonnegative density `m` with `∫ m = π N` (the Mellin–Plancherel
normalisation, `N = ‖f‖₂²`), then it is at least `archKernel 0 · N = (ψ(¼) − log π) N`. -/
theorem ge_archKernel_zero_of_spectral {H N : ℝ} {m : ℝ → ℝ} (hm0 : ∀ t, 0 ≤ m t) (hm : Integrable m)
    (hkm : Integrable (fun t => archKernel t * m t)) (hmN : ∫ t, m t = π * N)
    (hH : H = (1 / π) * ∫ t, archKernel t * m t) : archKernel 0 * N ≤ H := by
  have h1 : ∫ t, archKernel 0 * m t ≤ ∫ t, archKernel t * m t :=
    integral_mono (hm.const_mul _) hkm (fun t => mul_le_mul_of_nonneg_right (archKernel_zero_le t) (hm0 t))
  rw [integral_const_mul, hmN] at h1
  rw [hH]
  have hπ : 0 < π := pi_pos
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hπ]
  linarith

/-- **Heisenberg's logarithmic uncertainty principle with the Weil constant, for `ξ`:**
`∫ ln|u| ξ² + ∫ ln|w| (𝓕ξ)² ≥ ψ(¼) − log π` (with `‖ξ‖₂ = 1`). -/
theorem archKernel_zero_le_heis_xi : archKernel 0 ≤ heis xi := by
  have h := ge_archKernel_zero_of_spectral (H := heis xi) (N := 1) (m := fun t => ‖specM t‖ ^ 2)
    (fun t => sq_nonneg _) integrable_specM_sq integrable_arch_specM (by rw [integral_specM_sq]; ring) heis_xi
  simpa using h

/-! ### Item (4b): the dilation flow moves `⟨ln|x|⟩` and `⟨ln|p|⟩` by `∓x`, and fixes their sum -/

/-- Scaling of the Fourier transform: `𝓕(f(c·))(w) = c⁻¹ 𝓕f(c⁻¹ w)`, `c > 0`. -/
theorem fourier_comp_mul_left {c : ℝ} (hc : 0 < c) (f : ℝ → ℂ) (w : ℝ) :
    𝓕 (fun u => f (c * u)) w = (c⁻¹ : ℝ) • 𝓕 f (c⁻¹ * w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  set g : ℝ → ℂ := fun y => Complex.exp (((-2 * π * y * (c⁻¹ * w) : ℝ) : ℂ) * Complex.I) • f y with hg
  have h1 : ∀ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • f (c * v) = g (c * v) := by
    intro v
    simp only [hg]
    congr 4
    field_simp
  simp_rw [h1]
  rw [Measure.integral_comp_mul_left g c, abs_of_pos (inv_pos.2 hc)]

/-- `fhat` of a constant multiple. -/
theorem fhat_const_mul (a : ℝ) (f : ℝ → ℝ) (w : ℝ) : fhat (fun u => a * f u) w = |a| * fhat f w := by
  unfold fhat
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have : ∀ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((a * f v : ℝ) : ℂ) =
      (a : ℂ) • (Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((f v : ℝ) : ℂ)) := by
    intro v; simp only [smul_eq_mul]; push_cast; ring
  simp_rw [this]
  rw [integral_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- `fhat` of a dilate: `|𝓕(f(c·))|(w) = c⁻¹ |𝓕f|(c⁻¹ w)`. -/
theorem fhat_comp_mul_left {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) (w : ℝ) :
    fhat (fun u => f (c * u)) w = c⁻¹ * fhat f (c⁻¹ * w) := by
  unfold fhat
  have := fourier_comp_mul_left hc (fun u => ((f u : ℝ) : ℂ)) w
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]

/-- **The Fourier side of the dilation flow:** `|𝓕(U_x f)| = U_{−x} |𝓕f|` (position and momentum are
dilated oppositely). -/
theorem fhat_dilate (x : ℝ) (f : ℝ → ℝ) : fhat (dilate x f) = dilate (-x) (fhat f) := by
  funext w
  have h1 : dilate x f = fun u => Real.exp (x / 2) * f (Real.exp x * u) := rfl
  rw [h1, fhat_const_mul, fhat_comp_mul_left (Real.exp_pos x), abs_of_pos (Real.exp_pos _)]
  simp only [dilate]
  rw [Real.exp_neg x]
  have : Real.exp (-x / 2) = Real.exp (x / 2) * (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg x, ← Real.exp_add]; congr 1; ring
  rw [this]; ring

/-- `∫ (f(c·))² = c⁻¹ ∫ f²`. -/
theorem integral_sq_comp_mul_left {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    ∫ u, f (c * u) ^ 2 = c⁻¹ * ∫ u, f u ^ 2 := by
  have := Measure.integral_comp_mul_left (fun y : ℝ => f y ^ 2) c
  rw [abs_of_pos (inv_pos.2 hc), smul_eq_mul] at this
  exact this

/-- **Scaling of the `ln|u|`-moment:** `∫ ln|u| f(cu)² = c⁻¹ (∫ ln|u| f² − log c ∫ f²)`. -/
theorem lnMoment_comp_mul_left {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ} (h2 : Integrable (fun u => f u ^ 2))
    (hl : Integrable (fun u => Real.log |u| * f u ^ 2)) :
    lnMoment (fun u => f (c * u)) = c⁻¹ * (lnMoment f - Real.log c * ∫ u, f u ^ 2) := by
  unfold lnMoment
  set g : ℝ → ℝ := fun v => Real.log |v / c| * f v ^ 2 with hg
  have h1 : ∀ u : ℝ, Real.log |u| * f (c * u) ^ 2 = g (c * u) := by
    intro u
    simp only [hg]
    rw [show c * u / c = u by field_simp]
  simp_rw [h1]
  rw [Measure.integral_comp_mul_left g c, abs_of_pos (inv_pos.2 hc), smul_eq_mul]
  congr 1
  have h3 : ∫ v, g v = ∫ v, (Real.log |v| * f v ^ 2 - Real.log c * f v ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with v hv
    have hv0 : v ≠ 0 := hv
    simp only [hg]
    rw [abs_div, abs_of_pos hc, Real.log_div (abs_ne_zero.2 hv0) hc.ne']
    ring
  rw [h3, integral_sub hl (h2.const_mul _), integral_const_mul]

/-- The `ln|u|`-moment of a dilate: `⟨ln|x|⟩_{U_x f} = ⟨ln|x|⟩_f − x ‖f‖²`. -/
theorem lnMoment_dilate (x : ℝ) {f : ℝ → ℝ} (h2 : Integrable (fun u => f u ^ 2))
    (hl : Integrable (fun u => Real.log |u| * f u ^ 2)) :
    lnMoment (dilate x f) = lnMoment f - x * ∫ u, f u ^ 2 := by
  have h1 : lnMoment (dilate x f) = Real.exp x * lnMoment (fun u => f (Real.exp x * u)) := by
    unfold lnMoment dilate
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    show Real.log |u| * (Real.exp (x / 2) * f (Real.exp x * u)) ^ 2 =
      Real.exp x * (Real.log |u| * f (Real.exp x * u) ^ 2)
    rw [mul_pow, ← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (x / 2) = x := by push_cast; ring
    rw [this]; ring
  rw [h1, lnMoment_comp_mul_left (Real.exp_pos x) h2 hl, Real.log_exp, ← mul_assoc,
    mul_inv_cancel₀ (Real.exp_pos x).ne', one_mul]

/-- `‖U_x f‖₂² = ‖f‖₂²`. -/
theorem integral_sq_dilate (x : ℝ) (f : ℝ → ℝ) : ∫ u, dilate x f u ^ 2 = ∫ u, f u ^ 2 := by
  have h1 : ∀ u, dilate x f u ^ 2 = Real.exp x * f (Real.exp x * u) ^ 2 := by
    intro u
    simp only [dilate]
    rw [mul_pow, ← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (x / 2) = x := by push_cast; ring
    rw [this]
  simp_rw [h1]
  rw [integral_const_mul, integral_sq_comp_mul_left (Real.exp_pos x), ← mul_assoc,
    mul_inv_cancel₀ (Real.exp_pos x).ne', one_mul]

/-- **Dilation invariance of Heisenberg's logarithmic functional.** `ln|u|` shifts by `−x` and `ln|w|` by `+x`
under `U_x`, so the sum `∫ ln|u| f² + ∫ ln|w| (𝓕f)²` is invariant, given Plancherel `‖𝓕f‖₂ = ‖f‖₂` and the
integrability of the four integrands. -/
theorem heis_dilate (x : ℝ) {f : ℝ → ℝ} (h2 : Integrable (fun u => f u ^ 2))
    (hl : Integrable (fun u => Real.log |u| * f u ^ 2))
    (h2' : Integrable (fun u => fhat f u ^ 2))
    (hl' : Integrable (fun u => Real.log |u| * fhat f u ^ 2))
    (hP : ∫ u, fhat f u ^ 2 = ∫ u, f u ^ 2) : heis (dilate x f) = heis f := by
  unfold heis
  rw [fhat_dilate, lnMoment_dilate x h2 hl, lnMoment_dilate (-x) h2' hl', hP]
  ring

/-- **Dilation invariance for the whole family `U_x ξ`** (all normalised centred Gaussians
`2^{1/4} e^{x/2} e^{−π e^{2x} u²}`): `heis (U_x ξ) = heis ξ`. -/
theorem heis_dilate_xi (x : ℝ) : heis (dilate x xi) = heis xi := by
  refine heis_dilate x integrable_xi_sq integrable_log_xi_sq ?_ ?_ ?_ <;> rw [fhat_xi]
  · exact integrable_xi_sq
  · exact integrable_log_xi_sq

/-! ### The Mellin side commutes with the Berry–Keating flow -/

/-- The Mellin transform diagonalises the dilation flow: `𝓜(U_x f)(s) = e^{x(½ − s)} 𝓜f(s)`
(copied from `BerryKeating.lean`). -/
theorem mellin_dilate (x : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    mellin (fun u => ((dilate x f u : ℝ) : ℂ)) s =
      Complex.exp (x * (1 / 2 - s)) * mellin (fun u => ((f u : ℝ) : ℂ)) s := by
  have h1 : (fun u => ((dilate x f u : ℝ) : ℂ)) =
      fun u => ((exp (x / 2) : ℝ) : ℂ) • (fun t => ((f t : ℝ) : ℂ)) (exp x * u) := by
    funext u; simp [dilate]
  have hc : ((exp x : ℝ) : ℂ) ^ (-s) = Complex.exp (x * -s) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (exp_pos x).ne'),
      ← Complex.ofReal_log (exp_pos x).le, Real.log_exp]
  rw [h1, mellin_const_smul, mellin_comp_mul_left (fun t => ((f t : ℝ) : ℂ)) s (exp_pos x), hc, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- On the critical line the Mellin multiplier of the flow has modulus one. -/
theorem norm_mellin_dilate_critical (x : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    ‖mellin (fun u => ((dilate x f u : ℝ) : ℂ)) (1 / 2 + (t : ℂ) * Complex.I)‖ =
      ‖mellin (fun u => ((f u : ℝ) : ℂ)) (1 / 2 + (t : ℂ) * Complex.I)‖ := by
  rw [mellin_dilate, norm_mul, Complex.norm_exp]
  simp

/-- The Mellin quadratic form of the multiplier `archKernel` on a real function `f`:
`Q(f) = (1/π) ∫ archKernel(t) ‖𝓜f(½+it)‖² dt`. -/
noncomputable def specQuad (f : ℝ → ℝ) : ℝ :=
  (1 / π) * ∫ t : ℝ, archKernel t * ‖mellin (fun u => ((f u : ℝ) : ℂ)) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2

/-- **The multiplier `archKernel` commutes with the Berry–Keating dilation flow**: `Q(U_x f) = Q(f)` for every
real `f` and every `x` (both operators are multiplications in the Mellin variable). -/
theorem specQuad_dilate (x : ℝ) (f : ℝ → ℝ) : specQuad (dilate x f) = specQuad f := by
  unfold specQuad
  simp_rw [norm_mellin_dilate_critical]

/-- **Item (3) on the whole family `U_x ξ`:** for every width `x`,
`∫ ln|u| (U_xξ)² + ∫ ln|w| (𝓕U_xξ)² = (1/π) ∫ archKernel(t) ‖𝓜(U_xξ)(½+it)‖² dt`. -/
theorem heis_dilate_xi_eq_specQuad (x : ℝ) : heis (dilate x xi) = specQuad (dilate x xi) := by
  rw [heis_dilate_xi, specQuad_dilate, heis_xi]
  rfl

/-- **Item (4) on the whole family:** every normalised centred Gaussian satisfies
`∫ ln|u| g² + ∫ ln|w| (𝓕g)² ≥ ψ(¼) − log π` (with `‖g‖₂ = 1`; here `ψ(¼) = Re ψ(¼)`). -/
theorem archKernel_zero_le_heis_dilate_xi (x : ℝ) : archKernel 0 ≤ heis (dilate x xi) := by
  rw [heis_dilate_xi]; exact archKernel_zero_le_heis_xi

end RH.Plans.BerryKeating.Heisenberg

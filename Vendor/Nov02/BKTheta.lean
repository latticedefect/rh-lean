-- VENDORED from intake/raw/plans_2026-11-02/berrykeating/BKTheta.lean@72a9cb8d (whole file; commit 72a9cb8d, the periodized ground state in the critical strip via the theta kernel): the module laid out at Gate A as Plans.Nov02.BKTheta, minus the
-- declarations frozen in ['Def_RH_BerryKeating_Theta'], namespaces {'RH.Plans.BerryKeating': 'RH.BerryKeating', 'RH.Plans.LaxMilgram': 'RH.LaxMilgram', 'RH.Plans.LPMargin': 'RH.LPMargin'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit30. Do not edit; regenerate.
import Mathlib
import Vendor.Nov01.Throat
import Definitions.Def_RH_BerryKeating_Theta

/-!
# Berry–Keating into the critical strip, via Mathlib's theta kernel (2026-11-02)
Tom: "put a sonnet on 1, 2, and 3 please".

`BerryKeating.lean` proves `∑ₙ 𝓜(ξ(n·))(s) = 2^{1/4}/2 · Λ(s)` for `Re s > 1` by summing Mellin transforms termwise.
This file continues it into the critical strip by linking the periodized ground state
`P(u) = ∑_{n ≥ 1} ξ(n u)` to Mathlib's own construction of `Λ` (the even Hurwitz kernel `evenKernel 0`, the
`WeakFEPair` `hurwitzEvenFEPair 0`). Mathlib only, pure trio:

* `hasSum_xi_periodized_vendored`, `periodized_eq_vendored`: for `u > 0`, `P(u) = 2^{1/4}(ϑ(u²) − 1)/2` with `ϑ = evenKernel 0`, i.e.
  `ϑ(t) = ∑_{n ∈ ℤ} e^{−π n² t}`;
* `hasMellin_rpow_neg_Ici`, `hasMellin_corr`, `f_modif_eq`, `hasMellin_strip_vendored`: for ANY `WeakFEPair ℂ` and `0 < Re s < k`,
  the Mellin transform of `f − f₀ − ε x^{-k} g₀` (both constants subtracted) converges and equals `Λ(s)`;
* `hasMellin_thetaReg_vendored`: the case of `hurwitzEvenFEPair 0`: `𝓜(ϑ − 1 − t^{-1/2})(s) = Λ_FE(s)` for `0 < Re s < 1/2`;
* `hasMellin_periodizedReg_vendored`, `completedRiemannZeta_eq_mellin_periodizedReg_vendored`: for `0 < Re s < 1`, with
  `P_reg(u) = P(u) − 2^{1/4}/(2u)` (subtract the pole of `P` at `0`), `𝓜P_reg(s)` converges and
  `Λ(s) = (2/2^{1/4}) · 𝓜P_reg(s)`;
* `riemannZeta_eq_zero_iff_mellin_periodizedReg_vendored`: for `0 < Re s < 1`, `ζ(s) = 0 ↔ 𝓜P_reg(s) = 0`
  (Connes' spectral realisation of the zeros in its simplest form: the zeros in the strip are the Mellin spectrum of
  the regularised periodized ground state);
* `hasMellin_periodized_vendored`: for `Re s > 1`, the integral form `𝓜P(s) = 2^{1/4}/2 · Λ(s)` (convergent), matching
  `tsum_mellin_xi_periodized_vendored`.

Not here: a formulation on all of `ℂ` through `Λ₀` (the cut-off regularisation, which also covers the poles); the
Berry–Keating boundary condition itself, which would turn "the regularised Mellin spectrum" into the spectrum of `H`.
-/

namespace RH.BerryKeating.Theta

open Real MeasureTheory RH.Thesis.Throat HurwitzZeta

/-- Positive-integer dilates of the ground state sum to `2^{1/4}(ϑ(u²) − 1)/2`. -/
theorem hasSum_xi_periodized_vendored {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℕ => xi (((n : ℝ) + 1) * u))
      (2 ^ (1 / 4 : ℝ) * ((evenKernel 0 (u ^ 2) - 1) / 2)) := by
  have ht : 0 < u ^ 2 := by positivity
  have h := hasSum_nat_cosKernel₀ 0 ht
  have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := by simp
  rw [h0, ← evenKernel_eq_cosKernel_of_zero] at h
  have h2 := (h.div_const 2).mul_left (2 ^ (1 / 4 : ℝ))
  refine h2.congr_fun fun n => ?_
  simp only [xi]
  rw [mul_pow]
  simp
  ring_nf

/-- Mellin transform of `x ↦ x^{-k}` on `[1, ∞)`: `1/(k − s)` for `Re s < k`. -/
theorem hasMellin_rpow_neg_Ici {k : ℝ} {s : ℂ} (hs : s.re < k) :
    HasMellin ((Set.Ici (1 : ℝ)).indicator (fun x : ℝ => ((x ^ (-k) : ℝ) : ℂ))) s
      (1 / ((k : ℂ) - s)) := by
  have hs' : 0 < (-s).re + (k : ℂ).re := by simp; linarith
  have hG := hasMellin_cpow_Ioc (k : ℂ) hs'
  have hF : (Set.Ici (1 : ℝ)).indicator (fun x : ℝ => ((x ^ (-k) : ℝ) : ℂ)) =
      fun t => (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (k : ℂ)) (t ^ (-1 : ℝ)) := by
    funext t
    rw [Real.rpow_neg_one]
    by_cases ht : 1 ≤ t
    · have ht0 : 0 < t := by linarith
      have h1 : t⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr ht0, inv_le_one_of_one_le₀ ht⟩
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr ht), Set.indicator_of_mem h1,
        ← Complex.ofReal_cpow (inv_nonneg.mpr ht0.le), Real.inv_rpow ht0.le, Real.rpow_neg ht0.le]
    · have h1 : t⁻¹ ∉ Set.Ioc (0 : ℝ) 1 := by
        rintro ⟨h2, h3⟩
        have : 0 < t := inv_pos.mp h2
        have := (inv_le_one₀ this).mp h3
        exact ht this
      rw [Set.indicator_of_notMem (by simpa using ht), Set.indicator_of_notMem h1]
  refine ⟨?_, ?_⟩
  · rw [hF, MellinConvergent.comp_rpow (by norm_num : (-1 : ℝ) ≠ 0)]
    have e : s / ((-1 : ℝ) : ℂ) = -s := by push_cast; ring
    rw [e]; exact hG.1
  · have : mellin ((Set.Ici (1 : ℝ)).indicator (fun x : ℝ => ((x ^ (-k) : ℝ) : ℂ))) s =
        mellin (fun t => (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (k : ℂ)) t⁻¹) s := by
      rw [hF]; simp_rw [Real.rpow_neg_one]
    rw [this, mellin_comp_inv, hG.2]
    congr 1; ring

/-- The correction term separating `f_modif` from `f − f₀ − ε x^{-k} g₀`:
`ε g₀ x^{-k}` on `[1, ∞)` and `f₀` on `(0, 1]`. -/
noncomputable def corr (P : WeakFEPair ℂ) (x : ℝ) : ℂ :=
  (Set.Ici (1 : ℝ)).indicator (fun x : ℝ => (P.ε * P.g₀) * ((x ^ (-P.k) : ℝ) : ℂ)) x +
    (Set.Ioc (0 : ℝ) 1).indicator (fun _ => P.f₀) x

/-- Mellin transform of the correction term: `ε g₀/(k − s) + f₀/s` for `0 < Re s < k`. -/
theorem hasMellin_corr (P : WeakFEPair ℂ) {s : ℂ} (h0 : 0 < s.re) (hk : s.re < P.k) :
    HasMellin (corr P) s ((P.ε * P.g₀) * (1 / ((P.k : ℂ) - s)) + P.f₀ * (1 / s)) := by
  have hF := hasMellin_rpow_neg_Ici hk
  have hI := hasMellin_one_Ioc h0
  have e : corr P = fun x => (P.ε * P.g₀) * (Set.Ici (1 : ℝ)).indicator (fun x : ℝ => ((x ^ (-P.k) : ℝ) : ℂ)) x +
      P.f₀ * (Set.Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) x := by
    funext x
    simp only [corr, Set.indicator_apply]
    split_ifs <;> simp
  rw [e]
  have h1 := hasMellin_const_smul hF.1 (P.ε * P.g₀)
  have h2 := hasMellin_const_smul hI.1 P.f₀
  have h3 := hasMellin_add h1.1 h2.1
  simp only [smul_eq_mul] at h1 h2 h3
  refine ⟨h3.1, ?_⟩
  rw [h3.2, h1.2, h2.2, hF.2, hI.2]

/-- `f_modif` is `f − f₀ − ε x^{-k} g₀` plus the correction, off the single point `x = 1`. -/
theorem f_modif_eq (P : WeakFEPair ℂ) {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    P.f_modif x = (P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀) + corr P x := by
  rcases lt_or_gt_of_ne hx1 with h | h
  · have h1 : x ∉ Set.Ici (1 : ℝ) := by simpa using h
    have h2 : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx, h.le⟩
    simp only [WeakFEPair.f_modif, corr, Pi.add_apply]
    rw [Set.indicator_of_notMem (by simpa using h.le), Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hx, h⟩),
      Set.indicator_of_notMem h1, Set.indicator_of_mem h2, smul_eq_mul]
    ring
  · have h1 : x ∈ Set.Ici (1 : ℝ) := h.le
    have h2 : x ∉ Set.Ioc (0 : ℝ) 1 := by simpa using fun _ => h
    simp only [WeakFEPair.f_modif, corr, Pi.add_apply]
    rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h), Set.indicator_of_notMem (Set.notMem_Ioo_of_ge h.le),
      Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    ring

/-- **Strip form of the weak FE-pair Mellin transform.** For `0 < Re s < k` the transform of
`f − f₀ − ε x^{-k} g₀` (subtract BOTH constant terms) converges and equals `Λ(s)`. -/
theorem hasMellin_strip_vendored (P : WeakFEPair ℂ) {s : ℂ} (h0 : 0 < s.re) (hk : s.re < P.k) :
    HasMellin (fun x => P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀) s (P.Λ s) := by
  have hm : MellinConvergent P.f_modif s := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  have hc := hasMellin_corr P h0 hk
  have hsub := hasMellin_sub hm hc.1
  have hae : (fun x => P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x => P.f_modif x - corr P x := by
    have hne : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), x ≠ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      have : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({1} : Set ℝ) :=
        compl_mem_ae_iff.mpr (Set.subsingleton_singleton.measure_zero _)
      exact this.mono fun x hx _ => hx
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with x hx1 hx0
    rw [f_modif_eq P hx0 hx1]; ring
  have hae2 : (fun x : ℝ => (x : ℂ) ^ (s - 1) •
        (P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀)) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x : ℝ => (x : ℂ) ^ (s - 1) • (P.f_modif x - corr P x) :=
    hae.mono fun x hx => congrArg _ hx
  refine ⟨?_, ?_⟩
  · exact (hsub.1.congr hae2.symm)
  · have e1 : mellin (fun x => P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀) s =
        mellin (fun x => P.f_modif x - corr P x) s := integral_congr_ae hae2
    rw [e1, hsub.2, hc.2]
    show P.Λ₀ s - _ = P.Λ s
    simp only [WeakFEPair.Λ, smul_eq_mul]
    ring




/-- **(a)** For `u > 0`, `P(u) = 2^{1/4} (ϑ(u²) − 1)/2` where `ϑ(t) = ∑_{n ∈ ℤ} e^{−π n² t}` is Mathlib's even
theta kernel `evenKernel 0 t`. -/
theorem periodized_eq_vendored {u : ℝ} (hu : 0 < u) :
    periodized u = 2 ^ (1 / 4 : ℝ) * ((HurwitzZeta.evenKernel 0 (u ^ 2) - 1) / 2) :=
  (hasSum_xi_periodized_vendored hu).tsum_eq







/-- Mellin transforms only see the values on `(0, ∞)`. -/
lemma mellin_congr_pos {f g : ℝ → ℂ} (h : ∀ t, 0 < t → f t = g t) (s : ℂ) :
    mellin f s = mellin g s :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [h t ht]

/-- Convergence of a Mellin transform only depends on the values on `(0, ∞)`. -/
lemma mellinConvergent_congr_pos {f g : ℝ → ℂ} (h : ∀ t, 0 < t → f t = g t) {s : ℂ}
    (hf : MellinConvergent f s) : MellinConvergent g s :=
  hf.congr_fun (fun t ht => by simp only [h t ht]) measurableSet_Ioi




/-- Strip form of the theta Mellin transform: for `0 < Re s < 1/2`, `Λ`-half of `ϑ − 1 − t^{-1/2}`. -/
theorem hasMellin_thetaReg_vendored {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1 / 2) :
    HasMellin thetaReg s ((hurwitzEvenFEPair 0).Λ s) := by
  have := hasMellin_strip_vendored (hurwitzEvenFEPair 0) h0 (by simpa [hurwitzEvenFEPair] using h1)
  convert this using 2
  simp [thetaReg, hurwitzEvenFEPair]

/-- `P_reg(u) = 2^{1/4}/2 · (ϑ − 1 − t^{-1/2})(u²)` for `u > 0`. -/
lemma periodizedReg_eq {u : ℝ} (hu : 0 < u) :
    ((periodizedReg u : ℝ) : ℂ) = ((2 ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ) * thetaReg (u ^ (2 : ℝ)) := by
  have h1 : (u ^ 2) ^ (-(1 / 2 : ℝ)) = u⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    norm_num [Real.rpow_neg_one]
  rw [thetaReg, Real.rpow_two, h1, periodizedReg, poleTerm, periodized_eq_vendored hu]
  push_cast
  ring

/-- **(b), strip form.** For `0 < Re s < 1` the regularised periodized ground state
`P(u) − 2^{1/4}/(2u)` has a convergent Mellin transform, equal to `2^{1/4}/2 · Λ(s)`. -/
theorem hasMellin_periodizedReg_vendored {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    HasMellin (fun u => ((periodizedReg u : ℝ) : ℂ)) s
      (((2 ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ) * completedRiemannZeta s) := by
  have hs0 : 0 < (s / 2).re := by simpa using h0
  have hs1 : (s / 2).re < 1 / 2 := by simp; linarith
  have hT := hasMellin_thetaReg_vendored hs0 hs1
  have hC : MellinConvergent (fun u : ℝ => thetaReg (u ^ (2 : ℝ))) s := by
    rw [MellinConvergent.comp_rpow (by norm_num : (2 : ℝ) ≠ 0)]
    have e : s / ((2 : ℝ) : ℂ) = s / 2 := by push_cast; rfl
    rw [e]; exact hT.1
  have hM : mellin (fun u : ℝ => thetaReg (u ^ (2 : ℝ))) s =
      (1 / 2 : ℂ) * (hurwitzEvenFEPair 0).Λ (s / 2) := by
    rw [mellin_comp_rpow]
    have e : s / ((2 : ℝ) : ℂ) = s / 2 := by push_cast; rfl
    rw [e, hT.2]
    simp
  have hcs : completedRiemannZeta s = (hurwitzEvenFEPair 0).Λ (s / 2) / 2 := rfl
  refine ⟨?_, ?_⟩
  · refine mellinConvergent_congr_pos (f := fun u => ((2 ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ) *
      thetaReg (u ^ (2 : ℝ))) (fun u hu => (periodizedReg_eq hu).symm) ?_
    have := hC.const_smul (((2 ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ))
    simpa [smul_eq_mul] using this
  · rw [mellin_congr_pos (g := fun u => ((2 ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ) * thetaReg (u ^ (2 : ℝ)))
      (fun u hu => periodizedReg_eq hu)]
    have := mellin_const_smul (fun u : ℝ => thetaReg (u ^ (2 : ℝ))) s (((2 ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ))
    simp only [smul_eq_mul] at this
    rw [this, hM, hcs]
    ring

/-- **(b), strip form, solved for `Λ`.** For `0 < Re s < 1`,
`Λ(s) = (2/2^{1/4}) · 𝓜(P(u) − 2^{1/4}/(2u))(s)`. -/
theorem completedRiemannZeta_eq_mellin_periodizedReg_vendored {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    completedRiemannZeta s =
      ((2 / 2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * mellin (fun u => ((periodizedReg u : ℝ) : ℂ)) s := by
  rw [(hasMellin_periodizedReg_vendored h0 h1).2, ← mul_assoc]
  have hne : (2 ^ (1 / 4 : ℝ) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have : ((2 / 2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((2 ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have : (2 / 2 ^ (1 / 4 : ℝ) : ℝ) * (2 ^ (1 / 4 : ℝ) / 2) = 1 := by field_simp
    rw [this]; simp
  rw [this, one_mul]

/-- **Connes' spectral realisation, simplest form.** For `0 < Re s < 1`: `ζ(s) = 0` exactly when the regularised
Mellin spectrum `𝓜(P(u) − 2^{1/4}/(2u))` of the periodized ground state vanishes at `s`. -/
theorem riemannZeta_eq_zero_iff_mellin_periodizedReg_vendored {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta s = 0 ↔ mellin (fun u => ((periodizedReg u : ℝ) : ℂ)) s = 0 := by
  have hs : s ≠ 0 := by rintro rfl; simp at h0
  have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h0
  rw [riemannZeta_def_of_ne_zero hs, div_eq_zero_iff, completedRiemannZeta_eq_mellin_periodizedReg_vendored h0 h1,
    mul_eq_zero]
  simp [hG]

/-- Beyond the strip, `Re s > 1`: the plain Mellin transform of `P` is `2^{1/4}/2 · Λ(s)` (the integral form of
`tsum_mellin_xi_periodized_vendored`). -/
theorem hasMellin_periodized_vendored {s : ℂ} (h1 : 1 < s.re) :
    HasMellin (fun u => ((periodized u : ℝ) : ℂ)) s
      (((2 ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ) * completedRiemannZeta s) := by
  have hs1 : (hurwitzEvenFEPair 0).k < (s / 2).re := by simp [hurwitzEvenFEPair]; linarith
  have hT := (hurwitzEvenFEPair 0).hasMellin hs1
  set T : ℝ → ℂ := fun t => (hurwitzEvenFEPair 0).f t - (hurwitzEvenFEPair 0).f₀ with hTdef
  have hC : MellinConvergent (fun u : ℝ => T (u ^ (2 : ℝ))) s := by
    rw [MellinConvergent.comp_rpow (by norm_num : (2 : ℝ) ≠ 0)]
    have e : s / ((2 : ℝ) : ℂ) = s / 2 := by push_cast; rfl
    rw [e]; exact hT.1
  have hM : mellin (fun u : ℝ => T (u ^ (2 : ℝ))) s = (1 / 2 : ℂ) * (hurwitzEvenFEPair 0).Λ (s / 2) := by
    rw [mellin_comp_rpow]
    have e : s / ((2 : ℝ) : ℂ) = s / 2 := by push_cast; rfl
    rw [e, hT.2]
    simp
  have hcs : completedRiemannZeta s = (hurwitzEvenFEPair 0).Λ (s / 2) / 2 := rfl
  have key : ∀ u : ℝ, 0 < u → ((periodized u : ℝ) : ℂ) = ((2 ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ) * T (u ^ (2 : ℝ)) := by
    intro u hu
    rw [periodized_eq_vendored hu, hTdef, Real.rpow_two]
    simp [hurwitzEvenFEPair]
    ring
  refine ⟨?_, ?_⟩
  · refine mellinConvergent_congr_pos (f := fun u => ((2 ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ) * T (u ^ (2 : ℝ)))
      (fun u hu => (key u hu).symm) ?_
    have := hC.const_smul (((2 ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ))
    simpa [smul_eq_mul] using this
  · rw [mellin_congr_pos (g := fun u => ((2 ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ) * T (u ^ (2 : ℝ))) key]
    have := mellin_const_smul (fun u : ℝ => T (u ^ (2 : ℝ))) s (((2 ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ))
    simp only [smul_eq_mul] at this
    rw [this, hM, hcs]
    ring

end RH.BerryKeating.Theta

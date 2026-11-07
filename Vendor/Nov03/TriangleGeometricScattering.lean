-- VENDORED from intake/raw/plans_2026-11-03/triangle_geometric/Scattering.lean@106088ac (whole file; commit 106088ac, canonical Part S: cont_density_split, the Gamma-part and zeta-part of the continuous-spectrum density): the module laid out at Gate A as Plans.Nov03.TriangleGeometricScattering, minus the
-- declarations frozen in ['Def_RH_Triangle_TriangleGeometricScattering'], namespaces {'RH.Plans.RHCurves': 'RH.RHCurves', 'RH.Plans.Horn': 'RH.Horn', 'RH.Plans.HornWick': 'RH.HornWick', 'RH.Plans.SheetSwap': 'RH.SheetSwap', 'RH.Plans.StepanovChase': 'RH.StepanovChase', 'RH.Plans.Screw': 'RH.Screw', 'RH.Plans.Companion': 'RH.Companion', 'RH.Plans.TriangleFamily': 'RH.TriangleFamily', 'RH.Plans.TriangleGeometric': 'RH.TriangleGeometric'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit41. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Triangle_TriangleGeometricScattering

open Complex
open scoped ComplexConjugate Real

namespace RH.TriangleGeometric.Scattering







lemma Lam_eq_mul_vendored {s : ℂ} (hs : 0 < s.re) : Lam s = Gammaℝ s * riemannZeta s := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  rw [Lam, riemannZeta_def_of_ne_zero h0]
  field_simp

lemma Lam_ne_zero_vendored {s : ℂ} (hs : 1 ≤ s.re) : Lam s ≠ 0 := by
  have hs' : 0 < s.re := by linarith
  rw [Lam_eq_mul_vendored hs']
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs') (riemannZeta_ne_zero_of_one_le_re hs)

lemma differentiableAt_Lam_vendored {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : DifferentiableAt ℂ Lam s :=
  differentiableAt_completedZeta h0 h1

lemma Lam_one_sub_vendored (s : ℂ) : Lam (1 - s) = Lam s := completedRiemannZeta_one_sub s


lemma logDeriv_Lam_one_sub_vendored {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    logDeriv Lam (1 - s) = - logDeriv Lam s := by
  have hf : DifferentiableAt ℂ Lam (1 - s) :=
    differentiableAt_Lam_vendored (sub_ne_zero.mpr (Ne.symm h1)) (by intro h; apply h0; linear_combination -h)
  have hc := logDeriv_comp (f := Lam) (g := fun s : ℂ => 1 - s) (x := s) hf (by fun_prop)
  have hfun : (Lam ∘ fun s : ℂ => 1 - s) = Lam := funext fun t => Lam_one_sub_vendored t
  rw [hfun] at hc
  rw [hc]
  simp

lemma Lam_conj_vendored {s : ℂ} (hs : 0 < s.re) : Lam (conj s) = conj (Lam s) := by
  have hs' : 0 < (conj s).re := by simpa using hs
  rw [Lam_eq_mul_vendored hs, Lam_eq_mul_vendored hs', map_mul, riemannZeta_conj]
  congr 1
  simp only [Gammaℝ_def, map_mul, ← Complex.Gamma_conj]
  have e1 : (-conj s / 2) = conj (-s / 2) := by simp [map_div₀, map_ofNat]
  have e2 : conj s / 2 = conj (s / 2) := by simp [map_div₀, map_ofNat]
  rw [e1, e2]
  congr 1
  rw [Complex.cpow_conj _ _ (by simp [Complex.arg_ofReal_of_nonneg Real.pi_pos.le, Real.pi_pos.ne])]
  simp

lemma logDeriv_Lam_conj_vendored {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    logDeriv Lam (conj s) = conj (logDeriv Lam s) := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have hd : HasDerivAt Lam (deriv Lam s) s := (differentiableAt_Lam_vendored h0 h1).hasDerivAt
  have hd2 : HasDerivAt (conj ∘ Lam ∘ conj) (conj (deriv Lam s)) (conj s) := hd.conj_conj
  have hev : Lam =ᶠ[nhds (conj s)] (conj ∘ Lam ∘ conj) := by
    have hopen : {z : ℂ | 0 < z.re} ∈ nhds (conj s) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hs)
    filter_upwards [hopen] with z hz
    have := Lam_conj_vendored (s := conj z) (by simpa using hz)
    rw [conj_conj] at this
    simpa [Function.comp] using this
  have hd3 : HasDerivAt Lam (conj (deriv Lam s)) (conj s) := hd2.congr_of_eventuallyEq hev
  rw [logDeriv_apply, logDeriv_apply, hd3.deriv, Lam_conj_vendored hs, map_div₀]


/-! ### Target 1 : `φ'/φ(1/2 + ir) = -2 [Λ'/Λ(1 - 2ir) + Λ'/Λ(1 + 2ir)]` -/

lemma re_one_add_vendored (r : ℝ) : (1 + 2 * (r : ℂ) * I).re = 1 := by simp
lemma re_one_sub_vendored (r : ℝ) : (1 - 2 * (r : ℂ) * I).re = 1 := by simp

lemma ne_zero_one_add_vendored {r : ℝ} (_hr : r ≠ 0) : (1 + 2 * (r : ℂ) * I) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma ne_one_one_add_vendored {r : ℝ} (hr : r ≠ 0) : (1 + 2 * (r : ℂ) * I) ≠ 1 := by
  intro h; have := congrArg Complex.im h; simp at this; exact hr this

lemma ne_zero_one_sub_vendored {r : ℝ} (_hr : r ≠ 0) : (1 - 2 * (r : ℂ) * I) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma ne_one_one_sub_vendored {r : ℝ} (hr : r ≠ 0) : (1 - 2 * (r : ℂ) * I) ≠ 1 := by
  intro h; have := congrArg Complex.im h; simp at this; exact hr this

lemma ne_zero_two_mul_vendored {r : ℝ} (hr : r ≠ 0) : (2 * (r : ℂ) * I) ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; exact hr this

lemma ne_one_two_mul_vendored {r : ℝ} (_hr : r ≠ 0) : (2 * (r : ℂ) * I) ≠ 1 := by
  intro h; have := congrArg Complex.re h; simp at this

/-- `φ'/φ(1/2 + ir) = -2 [Λ'/Λ(1 - 2ir) + Λ'/Λ(1 + 2ir)]`, from `Λ(1 - s) = Λ(s)`. -/
theorem logDeriv_phi_half_vendored {r : ℝ} (hr : r ≠ 0) :
    logDeriv phi (1 / 2 + r * I) =
      -2 * (logDeriv Lam (1 - 2 * r * I) + logDeriv Lam (1 + 2 * r * I)) := by
  have e1 : 2 * (1 / 2 + (r : ℂ) * I) - 1 = 2 * r * I := by ring
  have e2 : 2 * (1 / 2 + (r : ℂ) * I) = 1 + 2 * r * I := by ring
  have hL1 : Lam (2 * r * I) ≠ 0 := by
    have : (2 * (r : ℂ) * I) = 1 - (1 - 2 * r * I) := by ring
    rw [this, Lam_one_sub_vendored]
    exact Lam_ne_zero_vendored (by simp)
  have hL2 : Lam (1 + 2 * r * I) ≠ 0 := Lam_ne_zero_vendored (by simp)
  have hd1 : DifferentiableAt ℂ Lam (2 * r * I) :=
    differentiableAt_Lam_vendored (ne_zero_two_mul_vendored hr) (ne_one_two_mul_vendored hr)
  have hd2 : DifferentiableAt ℂ Lam (1 + 2 * r * I) :=
    differentiableAt_Lam_vendored (ne_zero_one_add_vendored hr) (ne_one_one_add_vendored hr)
  have hphi : phi = fun s => (fun s => Lam (2 * s - 1)) s / (fun s => Lam (2 * s)) s := rfl
  rw [hphi, logDeriv_div (1 / 2 + (r : ℂ) * I)]
  · have c1 := logDeriv_comp (f := Lam) (g := fun s : ℂ => 2 * s - 1) (x := 1 / 2 + (r : ℂ) * I)
      (by rw [e1]; exact hd1) (by fun_prop)
    have c2 := logDeriv_comp (f := Lam) (g := fun s : ℂ => 2 * s) (x := 1 / 2 + (r : ℂ) * I)
      (by rw [e2]; exact hd2) (by fun_prop)
    have f1 : (fun s : ℂ => Lam (2 * s - 1)) = Lam ∘ fun s : ℂ => 2 * s - 1 := rfl
    have f2 : (fun s : ℂ => Lam (2 * s)) = Lam ∘ fun s : ℂ => 2 * s := rfl
    rw [f1, f2, c1, c2]
    have d1 : deriv (fun s : ℂ => 2 * s - 1) (1 / 2 + (r : ℂ) * I) = 2 := by simp
    have d2 : deriv (fun s : ℂ => 2 * s) (1 / 2 + (r : ℂ) * I) = 2 := by simp
    simp only [d1, d2]
    have h3 : logDeriv Lam (2 * r * I) = - logDeriv Lam (1 - 2 * r * I) := by
      have := logDeriv_Lam_one_sub_vendored (ne_zero_one_sub_vendored hr) (ne_one_one_sub_vendored hr)
      have e : (1 - (1 - 2 * (r : ℂ) * I)) = 2 * r * I := by ring
      rwa [e] at this
    rw [e1, e2, h3]; ring
  · show Lam (2 * (1 / 2 + (r : ℂ) * I) - 1) ≠ 0
    rw [e1]; exact hL1
  · show Lam (2 * (1 / 2 + (r : ℂ) * I)) ≠ 0
    rw [e2]; exact hL2
  · rw [show (fun s : ℂ => Lam (2 * s - 1)) = Lam ∘ fun s : ℂ => 2 * s - 1 from rfl]
    exact DifferentiableAt.comp _ (by rw [e1]; exact hd1) (by fun_prop)
  · rw [show (fun s : ℂ => Lam (2 * s)) = Lam ∘ fun s : ℂ => 2 * s from rfl]
    exact DifferentiableAt.comp _ (by rw [e2]; exact hd2) (by fun_prop)


/-- `φ'/φ(1/2 + ir)` is real, and equals `-4 Re Λ'/Λ(1 + 2ir)`. -/
theorem logDeriv_phi_half_eq_re_vendored {r : ℝ} (hr : r ≠ 0) :
    logDeriv phi (1 / 2 + r * I) = -4 * ((logDeriv Lam (1 + 2 * r * I)).re : ℂ) := by
  rw [logDeriv_phi_half_vendored hr]
  have hc : (1 - 2 * (r : ℂ) * I) = conj (1 + 2 * (r : ℂ) * I) := by simp [map_ofNat]; ring
  rw [hc, logDeriv_Lam_conj_vendored (by simp) (ne_one_one_add_vendored hr)]
  have : conj (logDeriv Lam (1 + 2 * (r : ℂ) * I)) + logDeriv Lam (1 + 2 * (r : ℂ) * I)
      = 2 * ((logDeriv Lam (1 + 2 * (r : ℂ) * I)).re : ℂ) := by
    apply Complex.ext <;> (simp; try ring)
  rw [this]; ring

theorem re_logDeriv_phi_half_vendored {r : ℝ} (hr : r ≠ 0) :
    (logDeriv phi (1 / 2 + r * I)).re = -4 * (logDeriv Lam (1 + 2 * r * I)).re := by
  rw [logDeriv_phi_half_eq_re_vendored hr]; simp

/-! ### Target 2 : `Λ'/Λ(s) = -½ log π + ½ ψ(s/2) + ζ'/ζ(s)` -/

lemma logDeriv_Gammaℝ_vendored {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = -(1 / 2) * (Real.log π : ℂ) + (1 / 2) * Complex.digamma (s / 2) := by
  have hfun : Gammaℝ = fun z : ℂ => (π : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) := rfl
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hs2 : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hG : DifferentiableAt ℂ Complex.Gamma (s / 2) := Complex.differentiableAt_Gamma _ hs2
  have hGne : Complex.Gamma (s / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero hs2
  have hP : HasDerivAt (fun z : ℂ => (π : ℂ) ^ (-z / 2)) ((π : ℂ) ^ (-s / 2) * Complex.log π * (-1 / 2)) s := by
    have h1 : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) s := by
      simpa using ((hasDerivAt_id s).neg).div_const 2
    exact h1.const_cpow (Or.inl hpi)
  have hPne : (π : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [hpi]
  rw [hfun, logDeriv_mul s hPne hGne hP.differentiableAt]
  · rw [logDeriv_apply, hP.deriv]
    have hc := logDeriv_comp (f := Complex.Gamma) (g := fun z : ℂ => z / 2) (x := s) hG (by fun_prop)
    have hc' : logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s = Complex.digamma (s / 2) * (1 / 2) := by
      have := hc; simpa [Function.comp_def, Complex.digamma_def] using this
    rw [hc']
    have : Complex.log (π : ℂ) = (Real.log π : ℂ) := by
      rw [← Complex.ofReal_log Real.pi_pos.le]
    rw [this]
    field_simp
  · exact hG.comp s (by fun_prop)


lemma differentiableAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hs2 : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hG : DifferentiableAt ℂ Complex.Gamma (s / 2) := Complex.differentiableAt_Gamma _ hs2
  have h1 : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) s := by
    simpa using ((hasDerivAt_id s).neg).div_const 2
  have hP := h1.const_cpow (c := (π : ℂ)) (Or.inl hpi)
  exact hP.differentiableAt.mul (hG.comp s (by fun_prop))

/-- `Λ'/Λ(s) = Γℝ'/Γℝ(s) + ζ'/ζ(s)` for `Re s ≥ 1`, `s ≠ 1`. -/
theorem logDeriv_Lam_eq_vendored {s : ℂ} (hs : 1 ≤ s.re) (h1 : s ≠ 1) :
    logDeriv Lam s = logDeriv Gammaℝ s + logDeriv riemannZeta s := by
  have hs0 : 0 < s.re := by linarith
  have hev : Lam =ᶠ[nhds s] fun z => Gammaℝ z * riemannZeta z := by
    have hopen : {z : ℂ | 0 < z.re} ∈ nhds s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs0
    filter_upwards [hopen] with z hz
    exact Lam_eq_mul_vendored hz
  have hG := differentiableAt_Gammaℝ hs0
  have hZ := differentiableAt_riemannZeta h1
  have hGne := Gammaℝ_ne_zero_of_re_pos hs0
  have hZne := riemannZeta_ne_zero_of_one_le_re hs
  rw [← logDeriv_mul s hGne hZne hG hZ]
  rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]

/-- **Target 2.** For `Re s ≥ 1`, `s ≠ 1`:
`Λ'/Λ(s) = -½ log π + ½ ψ(s/2) + ζ'/ζ(s)`. -/
theorem logDeriv_Lam_digamma_vendored {s : ℂ} (hs : 1 ≤ s.re) (h1 : s ≠ 1) :
    logDeriv Lam s = -(1 / 2) * (Real.log π : ℂ) + (1 / 2) * Complex.digamma (s / 2)
      + logDeriv riemannZeta s := by
  rw [logDeriv_Lam_eq_vendored hs h1, logDeriv_Gammaℝ_vendored (by linarith)]


/-! ### Target 3 : the Γ-part and the ζ-part of the continuous-spectrum density -/

/-- `Re φ'/φ(1/2 + ir) = 2 log π - 2 Re ψ(1/2 + ir) - 4 Re ζ'/ζ(1 + 2ir)`. -/
theorem re_logDeriv_phi_half_split_vendored {r : ℝ} (hr : r ≠ 0) :
    (logDeriv phi (1 / 2 + r * I)).re =
      2 * Real.log π - 2 * (Complex.digamma (1 / 2 + r * I)).re
        - 4 * (logDeriv riemannZeta (1 + 2 * r * I)).re := by
  rw [re_logDeriv_phi_half_vendored hr,
    logDeriv_Lam_digamma_vendored (by simp) (ne_one_one_add_vendored hr)]
  have e : (1 + 2 * (r : ℂ) * I) / 2 = 1 / 2 + r * I := by ring
  rw [e]
  simp
  ring

/-- **Target 3.** The continuous-spectrum density of `PSL₂(ℤ)` splits into a Γ-part and a ζ-part:
`-(1/4π) Re φ'/φ(1/2 + ir) = (1/2π)[Re ψ(1/2 + ir) - log π] + (1/π) Re ζ'/ζ(1 + 2ir)`. -/
theorem cont_density_split_vendored {r : ℝ} (hr : r ≠ 0) :
    -(1 / (4 * π)) * (logDeriv phi (1 / 2 + r * I)).re =
      (1 / (2 * π)) * ((Complex.digamma (1 / 2 + r * I)).re - Real.log π)
        + (1 / π) * (logDeriv riemannZeta (1 + 2 * r * I)).re := by
  rw [re_logDeriv_phi_half_split_vendored hr]
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

end RH.TriangleGeometric.Scattering

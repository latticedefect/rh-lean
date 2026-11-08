import Mathlib
import Theorems.Thm_RH_NaturalOfMeasure_cosTransform_heckeW
import Theorems.Thm_RH_WalkAngle_tree_on_line
import Theorems.Thm_RH_NaturalHodge_poleMoment_heckeW
import Theorems.Thm_RH_TriangleGeometric_Scattering_logDeriv_phi_half_eq_re
import Theorems.Thm_RH_TriangleGeometric_Scattering_differentiableAt_Lam
import Theorems.Thm_RH_TriangleGeometric_Scattering_Lam_ne_zero
import Theorems.Thm_RH_TriangleGeometric_Scattering_ne_zero_two_mul
import Theorems.Thm_RH_TriangleGeometric_Scattering_ne_one_two_mul
import Theorems.Thm_RH_TriangleGeometric_Scattering_ne_zero_one_add
import Theorems.Thm_RH_Paths_Scattering_norm_phi_critical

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

section MaassSelberg

open RH.TriangleGeometric.Scattering
open scoped ComplexConjugate

/-- **The Maass–Selberg kernel of `PSL₂(ℤ)` at height `T`**, with `φ(s) = Λ(2s−1)/Λ(2s)`:
`(T^{s+t̄−1} − φ(s) φ̄(t) T^{1−s−t̄})/(s + t̄ − 1) + (φ̄(t) T^{s−t̄} − φ(s) T^{t̄−s})/(s − t̄)`, the inner product of the
truncated Eisenstein series `Λ^T E(·, s)` and `Λ^T E(·, t)`. -/
noncomputable def msKernel (T : ℝ) (s t : ℂ) : ℂ :=
  ((T : ℂ) ^ (s + conj t - 1) - phi s * conj (phi t) * (T : ℂ) ^ (1 - s - conj t)) / (s + conj t - 1)
    + (conj (phi t) * (T : ℂ) ^ (s - conj t) - phi s * (T : ℂ) ^ (conj t - s)) / (s - conj t)

/-- **The Maass–Selberg realisation at height `T`**: a complex inner product space and `U` (the truncated Eisenstein series
`s ↦ Λ^T E(·, s)`) whose Gram kernel is the Maass–Selberg kernel on `Re s > ½`, `Im s > 0`. The classical Maass–Selberg
relation for `PSL₂(ℤ)`; a named analytic input here. -/
def MaassSelbergRealisation (T : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (U : ℂ → E),
    ∀ s t : ℂ, 1 / 2 < s.re → 0 < s.im → 1 / 2 < t.re → 0 < t.im → inner ℂ (U t) (U s) = msKernel T s t

/-- On the region, the diagonal of the Maass–Selberg kernel has nonnegative real part: it is `‖Λ^T E(·, s)‖²`. -/
theorem msKernel_self_re_nonneg {T : ℝ} (h : MaassSelbergRealisation T) {s : ℂ} (hs : 1 / 2 < s.re) (hs' : 0 < s.im) :
    0 ≤ (msKernel T s s).re := by
  obtain ⟨E, _, _, U, hU⟩ := h
  rw [← hU s s hs hs' hs hs']
  exact inner_self_nonneg (𝕜 := ℂ) (x := U s)

/-- The diagonal of the Maass–Selberg kernel at `s = σ + ir`:
`(T^{2σ−1} − |φ(s)|² T^{1−2σ})/(2σ − 1) + (φ̄(s) T^{2ir} − φ(s) T^{−2ir})/(2ir)`. -/
lemma msKernel_diag (T σ r : ℝ) (hT : 0 < T) :
    msKernel T ((σ : ℂ) + r * I) ((σ : ℂ) + r * I) =
      (((T ^ (2 * σ - 1) - Complex.normSq (phi ((σ : ℂ) + r * I)) * T ^ (1 - 2 * σ)) / (2 * σ - 1) : ℝ) : ℂ)
      + (conj (phi ((σ : ℂ) + r * I)) * (T : ℂ) ^ (2 * r * I)
          - phi ((σ : ℂ) + r * I) * (T : ℂ) ^ (-(2 * r * I))) / (2 * r * I) := by
  have hc : conj ((σ : ℂ) + r * I) = (σ : ℂ) - r * I := by simp [Complex.conj_ofReal]; ring
  have e1 : (σ : ℂ) + r * I + conj ((σ : ℂ) + r * I) - 1 = ((2 * σ - 1 : ℝ) : ℂ) := by rw [hc]; push_cast; ring
  have e2 : 1 - ((σ : ℂ) + r * I) - conj ((σ : ℂ) + r * I) = ((1 - 2 * σ : ℝ) : ℂ) := by rw [hc]; push_cast; ring
  have e3 : (σ : ℂ) + r * I - conj ((σ : ℂ) + r * I) = 2 * r * I := by rw [hc]; ring
  have e4 : conj ((σ : ℂ) + r * I) - ((σ : ℂ) + r * I) = -(2 * r * I) := by rw [hc]; ring
  unfold msKernel
  rw [e1, e2, e3, e4, ← Complex.ofReal_cpow hT.le, ← Complex.ofReal_cpow hT.le, Complex.mul_conj]
  push_cast
  ring

/-- `φ` is differentiable at every point `½ + ir`, `r ≠ 0`, of the critical line. -/
lemma phi_differentiableAt_line {r : ℝ} (hr : r ≠ 0) : DifferentiableAt ℂ phi ((1 / 2 : ℂ) + r * I) := by
  have h1 : 2 * ((1 / 2 : ℂ) + r * I) - 1 = 2 * r * I := by ring
  have h2 : 2 * ((1 / 2 : ℂ) + r * I) = 1 + 2 * r * I := by ring
  have hd1 : DifferentiableAt ℂ (fun s : ℂ => Lam (2 * s - 1)) ((1 / 2 : ℂ) + r * I) := by
    have := differentiableAt_Lam (s := 2 * ((1 / 2 : ℂ) + r * I) - 1)
      (by rw [h1]; exact ne_zero_two_mul hr) (by rw [h1]; exact ne_one_two_mul hr)
    exact DifferentiableAt.comp ((1 / 2 : ℂ) + r * I) this
      (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => 2 * s - 1) ((1 / 2 : ℂ) + r * I))
  have hd2 : DifferentiableAt ℂ (fun s : ℂ => Lam (2 * s)) ((1 / 2 : ℂ) + r * I) := by
    have hne1 : (1 + 2 * (r : ℂ) * I) ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      exact hr this
    have := differentiableAt_Lam (s := 2 * ((1 / 2 : ℂ) + r * I))
      (by rw [h2]; exact ne_zero_one_add hr) (by rw [h2]; exact hne1)
    exact DifferentiableAt.comp ((1 / 2 : ℂ) + r * I) this
      (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => 2 * s) ((1 / 2 : ℂ) + r * I))
  have hden : Lam (2 * ((1 / 2 : ℂ) + r * I)) ≠ 0 := Lam_ne_zero (by rw [h2]; simp)
  exact hd1.div hd2 hden

/-- On the critical line `|φ(½ + ir)| = 1`. -/
lemma normSq_phi_line (r : ℝ) : Complex.normSq (phi ((1 / 2 : ℂ) + r * I)) = 1 := by
  have h := RH.Paths.Scattering.norm_phi_critical r
  have heq : phi ((1 / 2 : ℂ) + r * I) = RH.Paths.Scattering.phi (1 / 2 + r * I) := rfl
  rw [heq, Complex.normSq_eq_norm_sq, h, one_pow]

open Filter Topology in
/-- **The Maass–Selberg realisation on the critical line.** If the truncated Eisenstein series of `PSL₂(ℤ)` at height
`T > 0` have the Maass–Selberg Gram kernel, then at every `½ + ir`, `r > 0`,
`0 ≤ 2 log T + 4 Re Λ'/Λ(1 + 2ir) + Re[(φ̄ T^{2ir} − φ T^{−2ir})/(2ir)]`, `φ = φ(½ + ir)`: the limit `σ → ½⁺` of
`‖Λ^T E(·, σ + ir)‖²`. The weight `4 Re Λ'/Λ(1 + 2ir) = −φ'/φ(½ + ir)` is `Λ` on the line `Re s = 1`. -/
theorem ms_line_nonneg {T : ℝ} (hT : 0 < T) (hMS : MaassSelbergRealisation T) {r : ℝ} (hr : 0 < r) :
    0 ≤ 2 * Real.log T + 4 * (logDeriv Lam (1 + 2 * r * I)).re
      + ((conj (phi ((1 / 2 : ℂ) + r * I)) * (T : ℂ) ^ (2 * r * I)
          - phi ((1 / 2 : ℂ) + r * I) * (T : ℂ) ^ (-(2 * r * I))) / (2 * r * I)).re := by
  set φ0 := phi ((1 / 2 : ℂ) + r * I) with hφ0
  set φ1 := deriv phi ((1 / 2 : ℂ) + r * I) with hφ1
  have hhalf : (((1 / 2 : ℝ)) : ℂ) + r * I = (1 / 2 : ℂ) + r * I := by push_cast; ring
  set g : ℝ → ℂ := fun σ => phi ((σ : ℂ) + r * I) with hgdef
  have hg0 : g (1 / 2) = φ0 := by rw [hφ0]; simp only [hgdef, hhalf]
  have hg : HasDerivAt g φ1 (1 / 2) := by
    have h0 : HasDerivAt phi φ1 (((1 / 2 : ℝ) : ℂ) + r * I) := by
      rw [hhalf]; exact (phi_differentiableAt_line hr.ne').hasDerivAt
    exact (HasDerivAt.comp_add_const (((1 / 2 : ℝ)) : ℂ) (r * I) h0).comp_ofReal
  set D := inner ℝ φ0 φ1 with hD
  set f : ℝ → ℝ := fun σ => T ^ (2 * σ - 1) - ‖g σ‖ ^ 2 * T ^ (1 - 2 * σ) with hfdef
  have hnorm0 : ‖φ0‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq]; exact normSq_phi_line r
  have hf0 : f (1 / 2) = 0 := by
    simp only [hfdef, hg0, hnorm0]; norm_num
  have hfd : HasDerivAt f (4 * Real.log T - 2 * D) (1 / 2) := by
    have ha := (((hasDerivAt_id' (x := (1 / 2 : ℝ))).const_mul 2).sub_const 1).const_rpow hT
    have hb := (((hasDerivAt_id' (x := (1 / 2 : ℝ))).const_mul 2).const_sub 1).const_rpow hT
    have hn : HasDerivAt (fun σ => ‖g σ‖ ^ 2) (2 * inner ℝ (g (1 / 2)) φ1) (1 / 2) := hg.norm_sq
    have h2 := ha.sub (hn.mul hb)
    have hval : Real.log T * (2 * 1) * T ^ (2 * (1 / 2 : ℝ) - 1) -
        (2 * inner ℝ (g (1 / 2)) φ1 * T ^ (1 - 2 * (1 / 2 : ℝ)) +
          ‖g (1 / 2)‖ ^ 2 * (Real.log T * -(2 * 1) * T ^ (1 - 2 * (1 / 2 : ℝ)))) = 4 * Real.log T - 2 * D := by
      rw [hg0, hnorm0, hD]
      norm_num
      ring
    rw [hval] at h2
    exact h2
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hfd).mono_left
    (nhdsWithin_mono _ (fun x (hx : x ∈ Set.Ioi (1 / 2 : ℝ)) => Set.mem_compl_singleton_iff.mpr (ne_of_gt hx)))
  have hlim1 : Tendsto (fun σ => f σ / (2 * σ - 1)) (𝓝[>] (1 / 2)) (𝓝 ((4 * Real.log T - 2 * D) / 2)) := by
    refine (hslope.div_const 2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have h1 : σ - 1 / 2 ≠ 0 := by have : (1 / 2 : ℝ) < σ := hσ; linarith
    have h2 : 2 * σ - 1 ≠ 0 := by have : (1 / 2 : ℝ) < σ := hσ; linarith
    rw [slope_def_field, hf0]
    field_simp
    ring
  set osc : ℝ → ℂ := fun σ => (conj (g σ) * (T : ℂ) ^ (2 * r * I) - g σ * (T : ℂ) ^ (-(2 * r * I))) / (2 * r * I)
    with hoscdef
  have hosc : Tendsto (fun σ => (osc σ).re) (𝓝[>] (1 / 2)) (𝓝 (osc (1 / 2)).re) := by
    have hc : ContinuousAt g (1 / 2) := hg.continuousAt
    have hcc : ContinuousAt (fun σ => (osc σ).re) (1 / 2) := by
      have h1 : ContinuousAt (fun σ => conj (g σ)) (1 / 2) := Complex.continuous_conj.continuousAt.comp hc
      exact Complex.continuous_re.continuousAt.comp
        (((h1.mul continuousAt_const).sub (hc.mul continuousAt_const)).div_const _)
    exact hcc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := hlim1.add hosc
  have hev : ∀ᶠ σ in 𝓝[>] (1 / 2), 0 ≤ f σ / (2 * σ - 1) + (osc σ).re := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ' : (1 / 2 : ℝ) < σ := hσ
    have h := msKernel_self_re_nonneg hMS (s := (σ : ℂ) + r * I) (by simpa using hσ') (by simpa using hr)
    rw [msKernel_diag T σ r hT, Complex.add_re, Complex.ofReal_re] at h
    simpa only [hfdef, hoscdef, hgdef, Complex.normSq_eq_norm_sq] using h
  have hL := ge_of_tendsto hlim hev
  -- identify the limit
  have hφ0ne : φ0 ≠ 0 := by
    intro h0
    have := normSq_phi_line r
    rw [← hφ0, h0, map_zero] at this
    exact zero_ne_one this
  have hlog : logDeriv phi ((1 / 2 : ℂ) + r * I) = -4 * ((logDeriv Lam (1 + 2 * r * I)).re : ℂ) :=
    logDeriv_phi_half_eq_re hr.ne'
  rw [logDeriv_apply] at hlog
  have hDval : D = -4 * (logDeriv Lam (1 + 2 * r * I)).re := by
    have hns : Complex.normSq φ0 = 1 := normSq_phi_line r
    have hprod : φ1 * conj φ0 = φ1 / φ0 := by
      rw [div_eq_mul_inv, Complex.inv_def, hns]
      simp
    rw [hD, Complex.inner, hprod, ← hφ1, ← hφ0] at *
    rw [hlog]
    simp
  have hosc0 : osc (1 / 2) = (conj φ0 * (T : ℂ) ^ (2 * r * I) - φ0 * (T : ℂ) ^ (-(2 * r * I))) / (2 * r * I) := by
    simp only [hoscdef, hg0]
  rw [hosc0, hDval] at hL
  linarith

end MaassSelberg

end RH.EisensteinRung

-- VENDORED from intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean@3fa75e06 (whole file; commit 3fa75e06, xi as a Lee-Yang limit of Ising partition functions): the module laid out at Gate A as Plans.Nov01.Ruelle.LeeYangFamily, minus the
-- declarations frozen in ['Def_RH_LeeYangDoors_LeeYangFamily'], namespaces {'ClassicalRH.LeeYang': 'RH.Ruelle', 'ClassicalRH.BrandtData': 'RH.Ruelle.BrandtData', 'RHClose.PrimonFerromagnet': 'RH.Ruelle.PrimonFerromagnet'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit35. Do not edit; regenerate.
import Vendor.Nov01.Ruelle.Brandt167
import Vendor.Nov01.Ruelle.RealZeroDoor
import Theorems.Thm_RH_Hurwitz_hurwitz_ne_zero
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import Definitions.Def_RH_LeeYangDoors_LeeYangFamily
import Definitions.Def_RH_LeeYangDoors_RealZeroDoor
import Theorems.Thm_RH_Ruelle_Brandt167_isingWeight_compl
import Theorems.Thm_RH_Ruelle_NSpinFull_ruelle_core

/-!
# LeeYangFamily — a family of real-rooted entire functions from `ruelle_core`, plugged into the real-zero door

New glue (this folder, 2026-11-01).  Stands on:
* `RH.Ruelle.NSpinFull.ruelle_core` (ported in this folder, pure trio),
* `RH.Ruelle.Brandt167.isingWeight_compl` (ported, this folder),
* `RH.ConnectLeeYang.rh_of_realRooted_approximants`, `xiLine`
  (`intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean`, compiled read-only),
* the sealed `RH.Hurwitz.hurwitz_ne_zero` (`Theorems/Thm_RH_Hurwitz_hurwitz_ne_zero.lean`).

`isingZ_inv_vendored` and `isingZ_ne_zero_of_norm_gt_one_vendored` are copied verbatim from the thesis
`RHClose/LeeYangDoor.lean` lines 66-134 (their only dependencies are `ruelle_core` and
`Brandt167.isingWeight_compl`; the rest of that file imports `RiemannHypothesis.LeeYangBridge` and is not ported).

Contents.
* `wZ`: the *centered weighted Lee-Yang approximant* `c * e^{-i sigma Omega t / 2} * isingZ n J beta (e^{i sigma w_i t})`;
  `wZ_eq_sum_vendored`: it is the Fourier transform of a finite positive atomic measure (weights `exp(-2 beta cut(S))`);
  `wZ_differentiable_vendored`; `wZ_zeros_real_vendored` (**every zero is real**, from `ruelle_core` for `Im t > 0` and from the inversion
  identity for `Im t < 0`).
* `rh_of_leeYang_ising_approximants_vendored`: the real-zero door fed by this family; the only hypothesis left is the convergence
  to `xiLine`.
* `realRooted_limit_realZeros_vendored` and `leeYang_limit_realZeros_vendored`: Newman's closure property (a nonzero locally uniform limit
  of real-rooted entire functions is real-rooted) through the sealed Hurwitz theorem.
-/

open Complex Filter Topology RH.Ruelle.NSpinFull RH.Ruelle.Proof RH.ConnectLeeYang

namespace RH.ConnectRuelle

noncomputable section

/-! ## The inversion identity (thesis `RHClose/LeeYangDoor.lean`, verbatim) -/

theorem isingZ_inv_vendored (n : ℕ) (J : Fin n → Fin n → ℝ) (hJsymm : ∀ i j, J i j = J j i) (β : ℝ)
    (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) :
    isingZ n J β z = (∏ i, z i) * isingZ n J β (fun i => (z i)⁻¹) := by
  have key : ∀ S : Finset (Fin n),
      (∏ i, z i) * (∏ i ∈ S, (z i)⁻¹) = ∏ i ∈ Finset.univ \ S, z i := by
    intro S
    rw [Finset.prod_inv_distrib]
    have hSne : (∏ i ∈ S, z i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hz i)
    have hsplit : (∏ i, z i) = (∏ i ∈ S, z i) * ∏ i ∈ Finset.univ \ S, z i := by
      rw [← Finset.compl_eq_univ_sdiff]
      exact (Finset.prod_mul_prod_compl S z).symm
    rw [hsplit, mul_comm (∏ i ∈ S, z i) (∏ i ∈ Finset.univ \ S, z i), mul_assoc,
      mul_inv_cancel₀ hSne, mul_one]
  unfold isingZ
  rw [Finset.mul_sum]
  have hstep1 : (Finset.univ : Finset (Finset (Fin n))).sum
      (fun S => (∏ i, z i) *
        ((S.prod fun i => (z i)⁻¹) *
          (↑(Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j))) : ℂ)))
      = (Finset.univ : Finset (Finset (Fin n))).sum
      (fun S => (∏ i ∈ Finset.univ \ S, z i) *
        (↑(Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j))) : ℂ)) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← mul_assoc, key S]
  rw [hstep1]
  have hreindex : (Finset.univ : Finset (Finset (Fin n))).sum
      (fun S => (∏ i ∈ Finset.univ \ S, z i) *
        (↑(Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j))) : ℂ))
    = (Finset.univ : Finset (Finset (Fin n))).sum
      (fun T => (∏ i ∈ T, z i) *
        (↑(Real.exp (-2 * β *
            ((Finset.univ \ T).sum fun i => (Finset.univ \ (Finset.univ \ T)).sum fun j => J i j)))
          : ℂ)) := by
    apply Finset.sum_nbij' (fun S => Finset.univ \ S) (fun T => Finset.univ \ T)
    · intro S _; exact Finset.mem_univ _
    · intro T _; exact Finset.mem_univ _
    · intro S _; ext x; simp
    · intro T _; ext x; simp
    · intro S _
      have hSS : Finset.univ \ (Finset.univ \ S) = S := by ext x; simp
      rw [hSS]
  rw [hreindex]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 2
  have hwc := RH.Ruelle.Brandt167.isingWeight_compl n J hJsymm β T
  unfold RH.Ruelle.Brandt167.isingWeight at hwc
  exact hwc.symm

/-- The multivariate partition function is nonvanishing when every fugacity has norm `> 1`
(from `ruelle_core` through `isingZ_inv_vendored`). -/
theorem isingZ_ne_zero_of_norm_gt_one_vendored (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJnn : ∀ i j, 0 ≤ J i j) (hJsymm : ∀ i j, J i j = J j i)
    (z : Fin n → ℂ) (hz : ∀ i, 1 < ‖z i‖) :
    isingZ n J β z ≠ 0 := by
  have hzne : ∀ i, z i ≠ 0 := fun i => norm_pos_iff.mp (zero_lt_one.trans (hz i))
  rw [isingZ_inv_vendored n J hJsymm β z hzne]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hzne i)) ?_
  refine ruelle_core n J β hβ hJnn hJsymm (fun i => (z i)⁻¹) fun i => ?_
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ (hz i)

/-! ## The centered weighted Lee-Yang approximant -/







theorem norm_wFug_vendored {n : ℕ} (σ : ℝ) (ω : Fin n → ℝ) (t : ℂ) (i : Fin n) :
    ‖wFug σ ω t i‖ = Real.exp (-(σ * ω i * t.im)) := by
  unfold wFug
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- **Every zero of the centered Lee-Yang approximant is real.**  `Im t > 0`: every fugacity has norm `< 1`
(`ruelle_core`).  `Im t < 0`: every fugacity has norm `> 1` (inversion identity + `ruelle_core`). -/
theorem wZ_zeros_real_vendored (n : ℕ) (J : Fin n → Fin n → ℝ) (β σ : ℝ) (ω : Fin n → ℝ) (c : ℂ)
    (hβ : 0 < β) (hJnn : ∀ i j, 0 ≤ J i j) (hJsymm : ∀ i j, J i j = J j i)
    (hσ : 0 < σ) (hω : ∀ i, 0 < ω i) (hc : c ≠ 0) (t : ℂ)
    (h : wZ n J β σ ω c t = 0) : t.im = 0 := by
  have hZ : isingZ n J β (wFug σ ω t) = 0 := by
    unfold wZ at h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 (mul_ne_zero hc (Complex.exp_ne_zero _))
    · exact h1
  by_contra him
  rcases lt_or_gt_of_ne him with hlt | hgt
  · refine isingZ_ne_zero_of_norm_gt_one_vendored n J β hβ hJnn hJsymm _ (fun i => ?_) hZ
    rw [norm_wFug_vendored, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith [mul_pos hσ (hω i)])
  · refine ruelle_core n J β hβ hJnn hJsymm _ (fun i => ?_) hZ
    rw [norm_wFug_vendored, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith [mul_pos hσ (hω i)])

theorem wZ_differentiable_vendored (n : ℕ) (J : Fin n → Fin n → ℝ) (β σ : ℝ) (ω : Fin n → ℝ) (c : ℂ) :
    Differentiable ℂ (wZ n J β σ ω c) := by
  unfold wZ isingZ wFug
  fun_prop

/-- **Fourier form.**  `wZ` is a finite exponential sum with the *positive* weights `exp(-2 beta cut(S))`:
the Fourier transform of a finite positive atomic measure on the points `sigma (w(S) - Omega/2)`. -/
theorem wZ_eq_sum_vendored (n : ℕ) (J : Fin n → Fin n → ℝ) (β σ : ℝ) (ω : Fin n → ℝ) (c t : ℂ) :
    wZ n J β σ ω c t =
      c * ∑ S : Finset (Fin n),
        (Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) : ℂ) *
          Complex.exp (I * ((σ * (∑ i ∈ S, ω i - (∑ i, ω i) / 2) : ℝ) : ℂ) * t) := by
  unfold wZ isingZ wFug
  rw [mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  have hA : ∑ x ∈ S, I * ((σ * ω x : ℝ) : ℂ) * t = I * (σ : ℂ) * (∑ x ∈ S, (ω x : ℂ)) * t := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast; ring
  rw [← Complex.exp_sum]
  have hexp : cexp (∑ x ∈ S, I * ((σ * ω x : ℝ) : ℂ) * t) *
      cexp (-(I * ((σ * ∑ i, ω i : ℝ) : ℂ) * t / 2)) =
      cexp (I * ((σ * (∑ i ∈ S, ω i - (∑ i, ω i) / 2) : ℝ) : ℂ) * t) := by
    rw [← Complex.exp_add]
    congr 1
    rw [hA]
    push_cast
    ring
  rw [← hexp]
  ring

/-! ## The real-zero door fed by this family -/

/-- **Lee-Yang approximants into the real-zero door.**  Every `wZ (n k) (J k) ...` is entire with only real zeros
(`ruelle_core`), so the sealed Hurwitz door (`rh_of_realRooted_approximants`) leaves exactly one hypothesis:
`hconv`, the locally uniform convergence to `xiLine`. -/
theorem rh_of_leeYang_ising_approximants_vendored
    (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β σ : ℕ → ℝ) (ω : ∀ k, Fin (n k) → ℝ)
    (c : ℕ → ℂ)
    (hβ : ∀ k, 0 < β k) (hJnn : ∀ k i j, 0 ≤ J k i j) (hJsymm : ∀ k i j, J k i j = J k j i)
    (hσ : ∀ k, 0 < σ k) (hω : ∀ k i, 0 < ω k i) (hc : ∀ k, c k ≠ 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => wZ (n k) (J k) (β k) (σ k) (ω k) (c k) t) xiLine atTop) :
    _root_.RiemannHypothesis :=
  rh_of_realRooted_approximants _ (fun k => wZ_differentiable_vendored _ _ _ _ _ _)
    (fun k t ht => wZ_zeros_real_vendored _ _ _ _ _ _ (hβ k) (hJnn k) (hJsymm k) (hσ k) (hω k) (hc k) t ht)
    hconv




theorem rh_of_xiIsLeeYangLimit_vendored (h : XiIsLeeYangLimit) : _root_.RiemannHypothesis := by
  obtain ⟨n, J, β, σ, ω, c, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact rh_of_leeYang_ising_approximants_vendored n J β σ ω c h1 h2 h3 h4 h5 h6 h7

/-- The diagonal (one-variable, all `ω_i = 1`) case: `c * e^{-i sigma n t / 2} * Z(e^{i sigma t})`. -/
theorem rh_of_leeYang_ising_diagonal_vendored
    (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β σ : ℕ → ℝ) (c : ℕ → ℂ)
    (hβ : ∀ k, 0 < β k) (hJnn : ∀ k i j, 0 ≤ J k i j) (hJsymm : ∀ k i j, J k i j = J k j i)
    (hσ : ∀ k, 0 < σ k) (hc : ∀ k, c k ≠ 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => wZ (n k) (J k) (β k) (σ k) (fun _ => 1) (c k) t) xiLine atTop) :
    _root_.RiemannHypothesis :=
  rh_of_leeYang_ising_approximants_vendored n J β σ (fun _ _ => 1) c hβ hJnn hJsymm hσ
    (fun _ _ => one_pos) hc hconv

/-! ## Newman's closure property, through the sealed Hurwitz theorem -/

theorem exists_ne_zero_of_isOpen_vendored {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hne : ∃ w, F w ≠ 0)
    {U : Set ℂ} (hU : IsOpen U) (hU0 : U.Nonempty) : ∃ z ∈ U, F z ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨z₀, hz₀⟩ := hU0
  have hev : F =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hU.mem_nhds hz₀] with z hz using hcon z hz
  have hz := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (U := Set.univ) (fun z _ => hF.analyticAt z) isPreconnected_univ (Set.mem_univ z₀) hev
  obtain ⟨w, hw⟩ := hne
  exact hw (hz (Set.mem_univ w))

/-- **Newman's closure (the limit half of the Lee-Yang bridge).**  A locally uniform limit `F` of entire functions
`G k` with only real zeros has only real zeros, unless `F ≡ 0`.  (Sealed Hurwitz on each open half plane.) -/
theorem realRooted_limit_realZeros_vendored {G : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hGd : ∀ k, Differentiable ℂ (G k)) (hGreal : ∀ k z, G k z = 0 → z.im = 0)
    (hconv : TendstoLocallyUniformly G F atTop) (hne : ∃ w, F w ≠ 0) :
    ∀ z, F z = 0 → z.im = 0 := by
  have hFd : Differentiable ℂ F := by
    have h := (hconv.tendstoLocallyUniformlyOn (s := Set.univ)).differentiableOn
      (Filter.Eventually.of_forall fun k => (hGd k).differentiableOn) isOpen_univ
    exact differentiableOn_univ.mp h
  have half : ∀ U : Set ℂ, IsOpen U → IsPreconnected U → U.Nonempty → (∀ z ∈ U, z.im ≠ 0) →
      ∀ z ∈ U, F z ≠ 0 := by
    intro U hU hUc hU0 hU1
    obtain ⟨z₁, hz₁, hFz₁⟩ := exists_ne_zero_of_isOpen_vendored hFd hne hU hU0
    exact RH.Hurwitz.hurwitz_ne_zero hU hUc (fun k => (hGd k).differentiableOn)
      (fun k z hz hG => hU1 z hz (hGreal k z hG)) (hconv.tendstoLocallyUniformlyOn) hz₁ hFz₁
  intro z hz
  by_contra him
  rcases lt_or_gt_of_ne him with hlt | hgt
  · refine half {w : ℂ | w.im < 0} (isOpen_lt Complex.continuous_im continuous_const)
      (convex_halfSpace_im_lt 0).isPreconnected ⟨-I, by simp⟩ (fun w hw => hw.ne) z hlt hz
  · refine half {w : ℂ | 0 < w.im} (isOpen_lt continuous_const Complex.continuous_im)
      (convex_halfSpace_im_gt 0).isPreconnected ⟨I, by simp⟩ (fun w hw => hw.ne') z hgt hz

/-- **Lee-Yang limits have real zeros** (Newman, finite-volume to limit): a nonzero locally uniform limit of centered
ferromagnetic Ising partition functions has only real zeros. -/
theorem leeYang_limit_realZeros_vendored
    (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β σ : ℕ → ℝ) (ω : ∀ k, Fin (n k) → ℝ)
    (c : ℕ → ℂ)
    (hβ : ∀ k, 0 < β k) (hJnn : ∀ k i j, 0 ≤ J k i j) (hJsymm : ∀ k i j, J k i j = J k j i)
    (hσ : ∀ k, 0 < σ k) (hω : ∀ k i, 0 < ω k i) (hc : ∀ k, c k ≠ 0) {F : ℂ → ℂ}
    (hconv : TendstoLocallyUniformly
      (fun k t => wZ (n k) (J k) (β k) (σ k) (ω k) (c k) t) F atTop) (hne : ∃ w, F w ≠ 0) :
    ∀ z, F z = 0 → z.im = 0 :=
  realRooted_limit_realZeros_vendored (fun k => wZ_differentiable_vendored _ _ _ _ _ _)
    (fun k t ht => wZ_zeros_real_vendored _ _ _ _ _ _ (hβ k) (hJnn k) (hJsymm k) (hσ k) (hω k) (hc k) t ht)
    hconv hne

end

end RH.ConnectRuelle

-- MOVED from intake/raw/plans_2026-10-29/closing_shot/S13_D_right.lean@b75b7a677 (whole file, raw).
import Definitions.Def_RH_Shot_Xi
import Definitions.Def_RH_Shot_TestH
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing

open Complex RH.ArgumentPrinciple ComplexConjugate

namespace RH.ShotScratch
open RH.Shot

lemma xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi; rw [completedRiemannZeta₀_one_sub]; ring

lemma Gammaℝ_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Gamma_conj]
  congr 1
  · rw [show -(conj s) / 2 = conj (-s / 2) by simp [map_div₀, map_ofNat]]
    rw [cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne)]
    simp
  · simp [map_div₀, map_ofNat]

lemma xi_eq_of_re_pos (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s := by
  unfold xi
  rw [completedRiemannZeta_eq]
  field_simp [sub_ne_zero.mpr h1, sub_ne_zero.mpr (Ne.symm h1)]
  ring

lemma xi_conj (s : ℂ) : xi (conj s) = conj (xi s) := by
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ conj (xi (conj z))) Set.univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ ↦ (differentiableAt_conj_conj_iff.mpr (xi_differentiable _)).differentiableWithinAt)
      isOpen_univ
  have hxi_an : AnalyticOnNhd ℂ xi Set.univ :=
    xi_differentiable.differentiableOn.analyticOnNhd isOpen_univ
  have hgz (z : ℂ) (hz : 1 < z.re) : conj (xi (conj z)) = xi z := by
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz; linarith
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
    have hcz0 : conj z ≠ 0 := by simpa using hz0
    have hcz1 : conj z ≠ 1 := fun h => hz1 (by simpa using congrArg conj h)
    have hzre : 0 < z.re := by linarith
    have hczre : 0 < (conj z).re := by simpa using hzre
    rw [xi_eq_of_re_pos _ hcz0 hcz1, xi_eq_of_re_pos _ hz0 hz1]
    have hΛ : ∀ u : ℂ, 0 < u.re → completedRiemannZeta u = Gammaℝ u * riemannZeta u := by
      intro u hu
      have hu0 : u ≠ 0 := fun h => by rw [h] at hu; simp at hu
      rw [riemannZeta_def_of_ne_zero hu0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hu)]
    rw [hΛ _ hczre, hΛ _ hzre, Gammaℝ_conj, riemannZeta_conj]
    simp [map_mul, map_sub, map_one]
  have heq : Set.EqOn (fun z ↦ conj (xi (conj z))) xi Set.univ :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq hxi_an isPreconnected_univ
      (Set.mem_univ (2 : ℂ))
      (Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)) hgz)
  simpa using congrArg conj (heq (Set.mem_univ s))

/-- The zero symmetry `ρ ↦ 1 − conj ρ` of ξ. -/
lemma xi_one_sub_conj (s : ℂ) : xi (1 - conj s) = conj (xi s) := by
  rw [show 1 - conj s = conj (1 - s) by simp, xi_conj, xi_one_sub]

/-- `hsym` of `weil_rect` holds for any rectangle symmetric about `Re s = 1/2`. -/
lemma hsym_of_symm {z w : ℂ} (hzw : z.re + w.re = 1) :
    ∀ ρ ∈ rect z w, xi ρ = 0 → (1 - starRingEnd ℂ ρ) ∈ rect z w ∧ xi (1 - starRingEnd ℂ ρ) = 0 := by
  intro ρ hρ hz
  refine ⟨?_, by rw [xi_one_sub_conj, hz, map_zero]⟩
  simp only [rect, Complex.mem_reProdIm] at hρ ⊢
  obtain ⟨h1, h2⟩ := hρ
  refine ⟨?_, by simpa using h2⟩
  simp only [sub_re, one_re, conj_re]
  rw [Set.mem_uIcc] at h1 ⊢
  rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
  · left; constructor <;> linarith
  · right; constructor <;> linarith


open ArithmeticFunction in
/-- **Right-edge identity** (Re s > 1): `ξ'/ξ = 1/s + 1/(s−1) + Γℝ'/Γℝ − Σ Λ(n) n^{−s}`. -/
theorem logDeriv_xi_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    logDeriv xi s = 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s - LSeries (fun n => (Λ n : ℂ)) s := by
  have hre0 : 0 < s.re := by linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
  have hΛ : ∀ u : ℂ, 0 < u.re → completedRiemannZeta u = Gammaℝ u * riemannZeta u := by
    intro u hu
    have hu0 : u ≠ 0 := fun h => by rw [h] at hu; simp at hu
    rw [riemannZeta_def_of_ne_zero hu0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hu)]
  -- ξ agrees near s with the product s(s−1)·Γℝ·ζ
  have hev : xi =ᶠ[nhds s] fun u => (u * (u - 1)) * (Gammaℝ u * riemannZeta u) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with u hu
    have hu : (1:ℝ) < u.re := hu
    have hu0 : u ≠ 0 := fun h => by rw [h] at hu; simp at hu; linarith
    have hu1 : u ≠ 1 := fun h => by rw [h] at hu; simp at hu
    rw [xi_eq_of_re_pos u hu0 hu1, hΛ u (by linarith)]
  have hld : logDeriv xi s = logDeriv (fun u => (u * (u - 1)) * (Gammaℝ u * riemannZeta u)) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hG0 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre0
  have hζ0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hdG : DifferentiableAt ℂ Gammaℝ s := by
    have h2 : DifferentiableAt ℂ (fun u => ((Gammaℝ u)⁻¹)⁻¹) s :=
      DifferentiableAt.inv (h := fun u => (Gammaℝ u)⁻¹) (differentiable_Gammaℝ_inv s) (inv_ne_zero hG0)
    simpa only [inv_inv] using h2
  have hdζ : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  rw [hld, logDeriv_mul (f := fun u => u * (u - 1)) (g := fun u => Gammaℝ u * riemannZeta u) s
    (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (mul_ne_zero hG0 hζ0) (by fun_prop) (hdG.mul hdζ),
    logDeriv_mul (f := fun u => u) (g := fun u => u - 1) s hs0 (sub_ne_zero.mpr hs1) (by fun_prop) (by fun_prop),
    logDeriv_mul (f := Gammaℝ) (g := riemannZeta) s hG0 hζ0 hdG hdζ, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  simp only [logDeriv_apply]
  rw [deriv_sub_const, deriv_id'']
  ring

/-- **Left-edge reflection**: `ξ'/ξ(1 − s) = −ξ'/ξ(s)` (from `ξ(1 − s) = ξ(s)`). -/
theorem logDeriv_xi_one_sub (s : ℂ) : logDeriv xi (1 - s) = - logDeriv xi s := by
  have hfun : (fun u => xi (1 - u)) = xi := funext xi_one_sub
  have hd : deriv (fun u => xi (1 - u)) s = - deriv xi (1 - s) := by
    have := ((xi_differentiable (1 - s)).hasDerivAt.comp s ((hasDerivAt_id s).const_sub 1))
    have h2 : HasDerivAt (fun u => xi (1 - u)) (deriv xi (1 - s) * -1) s := this
    rw [h2.deriv]; ring
  rw [hfun] at hd
  simp only [logDeriv_apply, xi_one_sub]
  rw [hd, neg_div, neg_neg]

end RH.ShotScratch

#print axioms RH.ShotScratch.logDeriv_xi_of_one_lt_re
#print axioms RH.ShotScratch.logDeriv_xi_one_sub

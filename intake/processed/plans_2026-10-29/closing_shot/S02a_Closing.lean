import Mathlib

open Complex HurwitzZeta MeasureTheory Set Real

lemma evenKernel_zero_eq (t : ℝ) : ((evenKernel 0 t : ℝ) : ℂ) = jacobiTheta (I * t) := by
  have := evenKernel_def 0 t
  simp only [ofReal_zero] at this
  rw [QuotientAddGroup.mk_zero] at this
  rw [this, jacobiTheta_eq_jacobiTheta₂]
  simp

lemma theta_sub_one_le (t : ℝ) (ht : 1 ≤ t) : ‖((evenKernel 0 t : ℝ) : ℂ) - 1‖ ≤ t ^ (-2 : ℝ) := by
  have him : 0 < (I * (t:ℂ)).im := by simp; linarith
  have h := norm_jacobiTheta_sub_one_le him
  rw [evenKernel_zero_eq]
  refine h.trans ?_
  have hi : (I * (t:ℂ)).im = t := by simp
  rw [hi]
  have hpi : (3:ℝ) < π := Real.pi_gt_three
  have e1 : rexp (-π * t) ≤ rexp (-π) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have e2 : 4 ≤ rexp π := by
    have := Real.add_one_le_exp π; linarith
  have e3 : rexp (-π) ≤ 1/4 := by
    rw [Real.exp_neg]; rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; simpa using e2
  have e4 : 0 < rexp (-π * t) := Real.exp_pos _
  have key : 4 * rexp (-π * t) ≤ t ^ (-2:ℝ) := by
    have hq : (π * t) ^ 2 / 2 ≤ rexp (π * t) := by
      have := Real.pow_div_factorial_le_exp (x := π * t) (by positivity) 2
      simpa using this
    have hx : rexp (-π * t) = (rexp (π * t))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    rw [hx, Real.rpow_neg (by linarith), Real.rpow_two]
    have ht0 : 0 < t := by linarith
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h9 : 9 * t ^ 2 ≤ (π * t) ^ 2 := by rw [mul_pow]; gcongr; nlinarith
    nlinarith
  calc 2 / (1 - rexp (-π * t)) * rexp (-π * t) ≤ 4 * rexp (-π * t) := by
        gcongr
        rw [div_le_iff₀ (by linarith)]; linarith
    _ ≤ _ := key

lemma fmodif_bound (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1/2) (t : ℝ) (ht : 0 < t) :
    ‖(t:ℂ) ^ ((u:ℂ) - 1) • (hurwitzEvenFEPair 0).f_modif t‖ ≤ if t ≤ 1 then 1 else t ^ (-2:ℝ) := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  have hre : ((u:ℂ) - 1).re = u - 1 := by simp
  rw [hre]
  rcases lt_trichotomy t 1 with h | rfl | h
  · rw [if_pos h.le]
    have hf : (hurwitzEvenFEPair 0).f_modif t
        = ((t ^ (-(1/2:ℝ)) : ℝ) : ℂ) * (((evenKernel 0 (1/t) : ℝ) : ℂ) - 1) := by
      simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_notMem (notMem_Ioi.mpr h.le),
        indicator_of_mem (mem_Ioo.mpr ⟨ht, h⟩), zero_add]
      simp only [hurwitzEvenFEPair, Function.comp_apply, one_mul, smul_eq_mul, mul_one]
      rw [evenKernel_functional_equation, ← evenKernel_eq_cosKernel_of_zero]
      rw [Real.rpow_neg ht.le, one_div]
      push_cast
      ring
    rw [hf, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 := theta_sub_one_le (1/t) (by rw [le_div_iff₀ ht]; linarith)
    have hp : (1/t) ^ (-2:ℝ) = t ^ (2:ℝ) := by
      rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]; norm_num
    rw [hp] at h1
    calc t ^ (u - 1) * (t ^ (-(1/2:ℝ)) * ‖((evenKernel 0 (1/t) : ℝ) : ℂ) - 1‖)
        ≤ t ^ (u - 1) * (t ^ (-(1/2:ℝ)) * t ^ (2:ℝ)) := by gcongr
      _ = t ^ (u + 1/2) := by
          rw [← Real.rpow_add ht, ← Real.rpow_add ht]; norm_num; ring_nf
      _ ≤ 1 := Real.rpow_le_one ht.le h.le (by linarith)
  · simp [WeakFEPair.f_modif]
  · rw [if_neg (not_le.mpr h)]
    have hf : (hurwitzEvenFEPair 0).f_modif t = ((evenKernel 0 t : ℝ) : ℂ) - 1 := by
      simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr h),
        indicator_of_notMem (notMem_Ioo_of_ge h.le), add_zero]
      simp [hurwitzEvenFEPair]
    rw [hf]
    have h1 := theta_sub_one_le t h.le
    have h2 : t ^ (u - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h.le (by linarith)
    calc t ^ (u - 1) * ‖((evenKernel 0 t : ℝ) : ℂ) - 1‖ ≤ 1 * t ^ (-2:ℝ) := by
          gcongr
      _ = _ := one_mul _

lemma h_integral : IntegrableOn (fun t : ℝ ↦ if t ≤ 1 then (1:ℝ) else t ^ (-2:ℝ)) (Ioi 0) ∧
    ∫ t in Ioi 0, (if t ≤ 1 then (1:ℝ) else t ^ (-2:ℝ)) = 2 := by
  have hU : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have i1 : IntegrableOn (fun t : ℝ ↦ if t ≤ 1 then (1:ℝ) else t ^ (-2:ℝ)) (Ioc 0 1) := by
    refine (integrableOn_const (C := (1:ℝ)) (by simp)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    simp [ht.2]
  have i2 : IntegrableOn (fun t : ℝ ↦ if t ≤ 1 then (1:ℝ) else t ^ (-2:ℝ)) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioi
    simp [not_le.mpr (mem_Ioi.mp ht)]
  refine ⟨hU ▸ i1.union i2, ?_⟩
  rw [hU, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2]
  have e1 : ∫ t in Ioc (0:ℝ) 1, (if t ≤ 1 then (1:ℝ) else t ^ (-2:ℝ)) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (1:ℝ)) (fun t ht ↦ by simp [ht.2])]
    simp
  have e2 : ∫ t in Ioi (1:ℝ), (if t ≤ 1 then (1:ℝ) else t ^ (-2:ℝ)) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ t ^ (-2:ℝ))
      (fun t ht ↦ by simp [not_le.mpr (mem_Ioi.mp ht)])]
    rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    norm_num
  rw [e1, e2]; norm_num

lemma norm_Λ₀_le (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1/2) :
    ‖(hurwitzEvenFEPair 0).Λ₀ u‖ ≤ 2 := by
  rw [WeakFEPair.Λ₀, mellin]
  rw [← h_integral.2]
  refine norm_integral_le_of_norm_le h_integral.1 ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_)
  exact fmodif_bound u hu0 hu1 t ht

theorem riemannZeta_re_neg_im_zero_of_real (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    (riemannZeta (σ : ℂ)).re < 0 ∧ (riemannZeta (σ : ℂ)).im = 0 := by
  have hΛ₀ : ‖completedRiemannZeta₀ σ‖ ≤ 1 := by
    rw [completedRiemannZeta₀, completedHurwitzZetaEven₀]
    have : (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_div]
    have := norm_Λ₀_le (σ / 2) (by linarith) (by linarith)
    simp only [RCLike.norm_ofNat]
    linarith
  have hre0 : (completedRiemannZeta₀ σ).re ≤ 1 := (re_le_norm _).trans hΛ₀
  have hΛ : (completedRiemannZeta σ).re < 0 := by
    rw [completedRiemannZeta_eq]
    have e1 : (1 / (σ:ℂ)).re = 1 / σ := by
      rw [show (1 / (σ:ℂ)) = ((1/σ : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    have e2 : (1 / (1 - (σ:ℂ))).re = 1 / (1 - σ) := by
      rw [show (1 / (1 - (σ:ℂ))) = ((1/(1-σ) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    rw [sub_re, sub_re, e1, e2]
    have : 1 < 1 / σ := by rw [lt_div_iff₀ h0]; linarith
    have : 0 < 1 / (1 - σ) := by apply div_pos one_pos; linarith
    linarith
  have hG : Gammaℝ (σ:ℂ) = ((π ^ (-σ/2) * Real.Gamma (σ/2) : ℝ) : ℂ) := by
    rw [Gammaℝ_def, ofReal_mul, ofReal_cpow pi_pos.le, ← Complex.Gamma_ofReal]
    push_cast; ring_nf
  have hGpos : 0 < π ^ (-σ/2) * Real.Gamma (σ/2) :=
    mul_pos (rpow_pos_of_pos pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
  have hσ0 : (σ:ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
  constructor
  · rw [riemannZeta_def_of_ne_zero hσ0, hG, div_ofReal_re]
    exact div_neg_of_neg_of_pos hΛ hGpos
  · have := riemannZeta_conj (σ:ℂ)
    rw [conj_ofReal] at this
    exact conj_eq_iff_im.mp this.symm

theorem riemannZeta_ne_zero_of_real (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  intro h
  have := (riemannZeta_re_neg_im_zero_of_real σ h0 h1).1
  rw [h, zero_re] at this
  exact lt_irrefl _ this


namespace RH.Shot

theorem mul_one_sub_im_eq_zero_iff (s : ℂ) : (s * (1 - s)).im = 0 ↔ s.re = 1 / 2 ∨ s.im = 0 := by
  have : (s * (1 - s)).im = s.im * (1 - 2 * s.re) := by
    simp [Complex.mul_im, Complex.sub_re, Complex.sub_im]; ring
  rw [this, mul_eq_zero]
  constructor
  · rintro (h | h)
    · right; exact h
    · left; linarith
  · rintro (h | h)
    · right; rw [h]; norm_num
    · left; exact h

theorem zeta_ne_zero_of_selfAdjoint_of_noRealZero
    (hsa : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → (s * (1 - s)).im = 0)
    (hreal : ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → riemannZeta (σ : ℂ) ≠ 0)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  intro hz
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  push Not at h1
  rcases (mul_one_sub_im_eq_zero_iff s).1 (hsa s hz hs) with h | h
  · linarith
  · apply hreal s.re hs h1
    have : s = (s.re : ℂ) := by apply Complex.ext <;> simp [h]
    rw [← this]; exact hz

/-- **The shot.** The root's open leaf from one input: every zero of `ζ` right of the line has a real
self-adjoint eigenvalue `ρ(1 − ρ)`. The exceptional (real) zeros are excluded unconditionally. -/
theorem zeta_ne_zero_of_selfAdjoint
    (hsa : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → (s * (1 - s)).im = 0)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_selfAdjoint_of_noRealZero hsa
    (fun σ h0 h1 => riemannZeta_ne_zero_of_real σ (by linarith) h1) s hs

end RH.Shot

#print axioms riemannZeta_ne_zero_of_real
#print axioms RH.Shot.zeta_ne_zero_of_selfAdjoint

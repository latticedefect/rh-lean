# The closing shot: self-adjointness is the one input (2026-10-29)

Tom: "I want you to take a shot in lean what is your best guess what is going on here to close RH and just try it",
"and see if it compiles vs. these pencils". The best guess: wherever RH is proved (Ramanujan graphs, curves over finite
fields) it is (1) a self-adjoint operator whose eigenvalue for a zero ρ is ρ(1 − ρ) (real ⇒ ρ on the line or the real
axis) plus (2) no exceptional real zero. For ζ, (2) is proved here unconditionally; (1) is Hilbert–Pólya, the open core.

## 1. The statements (eight, all Theorem tier, all proved in scratch at the pin)

| node | statement |
|---|---|
| `RH_Shot_riemannZeta_re_neg_im_zero_of_real` | 0 < σ < 1 ⟹ Re ζ(σ) < 0 ∧ Im ζ(σ) = 0 |
| `RH_Shot_riemannZeta_ne_zero_of_real` | 0 < σ < 1 ⟹ ζ(σ) ≠ 0 (no exceptional real zero) |
| `RH_Shot_mul_one_sub_im_eq_zero_iff` | Im(s(1 − s)) = 0 ⟺ Re s = 1/2 ∨ Im s = 0 |
| `RH_Shot_zeta_ne_zero_of_selfAdjoint_of_noRealZero` | hsa ∧ (no real zero in (1/2, 1)) ⟹ ζ ≠ 0 on Re s > 1/2 |
| `RH_Shot_zeta_ne_zero_of_selfAdjoint` | **hsa ⟹ ζ ≠ 0 on Re s > 1/2** (the root leaf's statement; the one input) |
| `RH_Shot_heckePoly_eq_zero_iff` | heckePoly a p s = 0 ⟺ p^s + p^(1−s) = a (the pencil is the walk) |
| `RH_Shot_heckePoly_zero_re_eq_half` | a² < 4p ⟹ every zero of the local factor has Re s = 1/2 |
| `RH_Shot_photon_outside_band` | 4p ≤ (p + 1)² (the photon is the exceptional case) |

hsa := `∀ s, riemannZeta s = 0 → 1/2 < s.re → (s * (1 − s)).im = 0`: every zero of ζ right of the line has a real
self-adjoint eigenvalue ρ(1 − ρ). It is RH-strength (it is equivalent to the leaf given the theorems above). Not wired
into the root: wiring `zeta_ne_zero_of_selfAdjoint` into the leaf would make hsa the DAG's open leaf; Tom's decision.

What the pencil compile shows: at each prime the pencil (sealed `RH.PhotonRenorm.heckePoly`, = the Wilson pencil at
p = 2 by `pencil_eq_heckePoly`), the walk and the self-adjoint mechanism are one argument and give local RH for every
cusp form given Ramanujan; ζ's own local factors are the photon (a = p + 1), always outside the band, at the
exceptional real point. So the self-adjointness that closes ζ has to act on the global zeros, not on local factors.

## 2. The proofs (scratch, compiled with `lake env lean` at the pin; proposed source for Gate B)

`#print axioms`: `riemannZeta_ne_zero_of_real`, `RH.Shot.zeta_ne_zero_of_selfAdjoint`, `RH.Shot.heckePoly_eq_zero_iff`,
`RH.Shot.heckePoly_zero_re_eq_half`, `RH.Shot.photon_outside_band`: `[propext, Classical.choice, Quot.sound]`.
The real-zero proof (Opus agent, route via the completed zeta: ‖Λ₀(σ)‖ ≤ 1 from the theta-kernel bounds, Λ(σ) ≤
1 − 1/σ − 1/(1 − σ) < 0, Γℝ(σ) > 0, Im = 0 by `riemannZeta_conj`) was read end to end and recompiled by the
orchestrator. In the scratch file its two theorems sit at top level; the statements put them in `RH.Shot`.

### 2a. Closing.lean (the real-zero proof and the closing argument)

```lean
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
```

### 2b. Pencil.lean (against the sealed heckePoly)

```lean
import Mathlib
import Definitions.Def_RH_PhotonRenorm_HeckePoly

open Real

namespace RH.Shot

lemma cpow_re_im (q : ℝ) (hq : 0 < q) (s : ℂ) :
    ((q : ℂ) ^ s).re = q ^ s.re * Real.cos (s.im * Real.log q) ∧
    ((q : ℂ) ^ s).im = q ^ s.re * Real.sin (s.im * Real.log q) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Complex.cpow_def_of_ne_zero hq', ← Complex.ofReal_log hq.le]
  have hre : ((Real.log q : ℂ) * s).re = Real.log q * s.re := by simp
  have him : ((Real.log q : ℂ) * s).im = Real.log q * s.im := by simp
  rw [Complex.exp_re, Complex.exp_im, hre, him, rpow_def_of_pos hq]
  constructor <;> ring_nf

theorem re_eq_half_of_real_of_lt (q : ℝ) (hq : 1 < q) (s : ℂ)
    (hreal : ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).im = 0)
    (hlt : ‖(q : ℂ) ^ s + (q : ℂ) ^ (1 - s)‖ < 2 * √q) : s.re = 1 / 2 := by
  have hq0 : 0 < q := by linarith
  have him : ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).im
      = (q ^ s.re - q ^ (1 - s.re)) * Real.sin (s.im * Real.log q) := by
    rw [Complex.add_im, (cpow_re_im q hq0 s).2, (cpow_re_im q hq0 (1 - s)).2]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    rw [show (0 - s.im) * Real.log q = -(s.im * Real.log q) by ring, Real.sin_neg]; ring
  have himz := hreal
  rw [him, mul_eq_zero, sub_eq_zero] at hreal
  rcases hreal with h | h
  · have := (Real.rpow_right_inj hq0 (ne_of_gt hq)).1 h; linarith
  · exfalso
    have hre : ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).re
        = (q ^ s.re + q ^ (1 - s.re)) * Real.cos (s.im * Real.log q) := by
      rw [Complex.add_re, (cpow_re_im q hq0 s).1, (cpow_re_im q hq0 (1 - s)).1]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
      rw [show (0 - s.im) * Real.log q = -(s.im * Real.log q) by ring, Real.cos_neg]; ring
    have hnorm : ‖(q : ℂ) ^ s + (q : ℂ) ^ (1 - s)‖ = |((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).re| := by
      rw [← Complex.abs_re_eq_norm.mpr himz]
    have hge : 2 * √q ≤ q ^ s.re + q ^ (1 - s.re) := by
      set a := q ^ s.re
      set b := q ^ (1 - s.re)
      have h1 : 0 < a := rpow_pos_of_pos hq0 _
      have h2 : 0 < b := rpow_pos_of_pos hq0 _
      have hprod : a * b = q := by simp only [a, b]; rw [← rpow_add hq0]; simp
      have hsq : √a * √b = √q := by rw [← sqrt_mul h1.le, hprod]
      have := sq_sqrt h1.le; have := sq_sqrt h2.le
      nlinarith [sq_nonneg (√a - √b), hsq]
    have hpos : 0 < q ^ s.re + q ^ (1 - s.re) := by positivity
    have hc : |Real.cos (s.im * Real.log q)| = 1 := by
      have h' := Real.sin_sq_add_cos_sq (s.im * Real.log q); rw [h] at h'
      have := sq_abs (Real.cos (s.im * Real.log q)); nlinarith [abs_nonneg (Real.cos (s.im * Real.log q))]
    rw [hnorm, hre, abs_mul, abs_of_pos hpos, hc, mul_one] at hlt
    linarith

theorem heckePoly_eq_zero_iff (a : ℝ) (p : ℕ) (hp : 0 < p) (s : ℂ) :
    RH.PhotonRenorm.heckePoly a p s = 0 ↔ (p : ℂ) ^ s + (p : ℂ) ^ (1 - s) = a := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hps : (p : ℂ) ^ s ≠ 0 := by simp [hp']
  have hinv : (p : ℂ) ^ (-s) = ((p : ℂ) ^ s)⁻¹ := Complex.cpow_neg _ _
  have h1s : (p : ℂ) ^ (1 - s) = (p : ℂ) * ((p : ℂ) ^ s)⁻¹ := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hp', Complex.cpow_one, Complex.cpow_neg]
  unfold RH.PhotonRenorm.heckePoly
  rw [hinv, h1s]
  constructor
  · intro h
    have := congrArg (· * (p : ℂ) ^ s) h
    simp only [zero_mul] at this
    field_simp at this ⊢
    linear_combination this
  · intro h
    rw [← h]
    field_simp
    ring

theorem heckePoly_zero_re_eq_half (a : ℝ) (p : ℕ) (hp : 1 < p) (ha : a ^ 2 < 4 * p) (s : ℂ)
    (h : RH.PhotonRenorm.heckePoly a p s = 0) : s.re = 1 / 2 := by
  have hp0 : 0 < p := by omega
  have hlam := (heckePoly_eq_zero_iff a p hp0 s).1 h
  have hq : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hcast : ((p : ℝ) : ℂ) = (p : ℂ) := by push_cast; rfl
  apply re_eq_half_of_real_of_lt (p : ℝ) hq s
  · rw [hcast, hlam]; simp
  · rw [hcast, hlam, Complex.norm_real, Real.norm_eq_abs]
    have : |a| < √(4 * p) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) ha
    rwa [Real.sqrt_mul (by norm_num), show √(4:ℝ) = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]] at this

theorem photon_outside_band (p : ℕ) : 4 * (p : ℝ) ≤ ((p : ℝ) + 1) ^ 2 := by
  nlinarith [sq_nonneg ((p:ℝ) - 1)]

end RH.Shot

#print axioms RH.Shot.heckePoly_eq_zero_iff
#print axioms RH.Shot.heckePoly_zero_re_eq_half
#print axioms RH.Shot.photon_outside_band
```

## 3. With an operator (added 2026-10-29 after the read-back; Tom: "we have so much for HSA", "put it in lean it will work")

The read-back flagged that `hsa` as written contains no operator. These three statements put the operator in: the
realness of ρ(1 − ρ) is derived from `IsSelfAdjoint` (Mathlib `LinearMap.IsSymmetric.conj_eigenvalue_eq_self`), and the
last one is stated on the repository's own `RH.HilbertPolya.Tower` (one self-adjoint operator per level). The open input
becomes `hspec`: every zero right of the line is realised as an eigenvalue ρ(1 − ρ) of the operator (of some level).
That is the Hilbert–Pólya statement in its literal form; it is still RH-strength (a zero off the line would have a
non-real ρ(1 − ρ), which no self-adjoint operator has), so what is new is the shape: it is now the input the repository's
self-adjoint machinery (Brandt `Op_isSymmetric`, `exists_cusp_spectral_data`, `HilbertPolya.Tower`) is built to supply.
`#print axioms` of the three: `[propext, Classical.choice, Quot.sound]` (compiled with `lake env lean`).

```lean
open scoped InnerProductSpace

/-- An eigenvalue of a self-adjoint operator is real. -/
theorem eigenvalue_im_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) {μ : ℂ} {v : E} (hv : v ≠ 0) (hAv : A v = μ • v) :
    μ.im = 0 := by
  have hsym : (A : E →ₗ[ℂ] E).IsSymmetric := hA.isSymmetric
  have hev : Module.End.HasEigenvalue (A : E →ₗ[ℂ] E) μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hAv, hv⟩
  have := hsym.conj_eigenvalue_eq_self hev
  exact Complex.conj_eq_iff_im.mp this

/-- **Hilbert–Pólya, with an operator.** If some self-adjoint operator `A` has, for every zero `ρ` of `ζ` right of the
line, an eigenvector with eigenvalue `ρ(1 − ρ)`, then `ζ(s) ≠ 0` for `Re s > 1/2`. -/
theorem zeta_ne_zero_of_hilbertPolya {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (hspec : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → ∃ v : E, v ≠ 0 ∧ A v = (s * (1 - s)) • v)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_selfAdjoint (fun s hz hs' => by
    obtain ⟨v, hv, hAv⟩ := hspec s hz hs'
    exact eigenvalue_im_eq_zero A hA hv hAv) s hs

/-- **The same, on the repository's Brandt tower.** If every zero of `ζ` right of the line is realised as an
eigenvalue `ρ(1 − ρ)` of some level's self-adjoint operator `Tw.A k` (`RH.HilbertPolya.Tower`), then
`ζ(s) ≠ 0` for `Re s > 1/2`. -/
theorem zeta_ne_zero_of_tower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (Tw : RH.HilbertPolya.Tower E)
    (hspec : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re →
      ∃ k : ℕ, ∃ v : E, v ≠ 0 ∧ Tw.A k v = (s * (1 - s)) • v)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_selfAdjoint (fun s hz hs' => by
    obtain ⟨k, v, hv, hAv⟩ := hspec s hz hs'
    exact eigenvalue_im_eq_zero (Tw.A k) (Tw.selfAdjoint k) hv hAv) s hs

end RH.Shot

#print axioms RH.Shot.eigenvalue_im_eq_zero
#print axioms RH.Shot.zeta_ne_zero_of_hilbertPolya
#print axioms RH.Shot.zeta_ne_zero_of_tower
```

## 4. The Euler-product door (added 2026-10-29; Tom: "what do you think should be there in the supply and try it in lean")

The supply should be a family whose zeros sit off the half-plane by construction and which converges to ζ inside
the strip. The repository already has the finite family (unit 7, sealed: the Lee–Yang Euler sites, finite Euler
products zero-free on Re s > 1/2). This statement is the door: locally uniform convergence of the partial Euler
products on Re s > 1/2 gives the leaf. The proof needs no Hurwitz: the limit is holomorphic, equals 1/ζ on Re s > 1
(Mathlib `riemannZeta_eulerProduct`), so g·ζ = 1 on each open half-quadrant (identity theorem; the quadrants avoid
the pole at 1), and the real axis is §2's ζ < 0 on (0, 1). The hypothesis is RH-strength (under RH the Euler product of
1/ζ converges on Re s > 1/2); it is the precise form of H29, "where the pencil carries across primes". `#print axioms`:
`[propext, Classical.choice, Quot.sound]`.

```lean
noncomputable def eulerPartial (N : ℕ) (s : ℂ) : ℂ := ∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))

lemma eulerPartial_differentiable (N : ℕ) : Differentiable ℂ (eulerPartial N) := by
  have he : eulerPartial N = ∏ p ∈ N.primesBelow, (fun s : ℂ => 1 - (p : ℂ) ^ (-s)) := by
    funext s; simp [eulerPartial, Finset.prod_apply]
  rw [he]
  intro s
  apply DifferentiableAt.finset_prod
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := by
    have := (Nat.prime_of_mem_primesBelow hp).pos; exact_mod_cast this.ne'
  exact ((differentiableAt_id.neg).const_cpow (Or.inl hp0)).const_sub 1

lemma eulerPartial_tendsto_inv {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N => eulerPartial N s) atTop (𝓝 (riemannZeta s)⁻¹) := by
  have h := (riemannZeta_eulerProduct hs).inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)
  refine h.congr (fun N => ?_)
  unfold eulerPartial
  rw [Finset.prod_inv_distrib, inv_inv]

/-- On a preconnected open set inside `Re s > 1/2` that avoids `1` and meets `Re s > 1`, the limit `g` of
the partial Euler products satisfies `g · ζ = 1`. -/
lemma mul_zeta_eq_one_on {g : ℂ → ℂ} {V : Set ℂ}
    (hconv : TendstoLocallyUniformlyOn eulerPartial g atTop {s : ℂ | 1 / 2 < s.re})
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hVU : V ⊆ {s : ℂ | 1 / 2 < s.re}) (hV1 : (1 : ℂ) ∉ V)
    {z₀ : ℂ} (hz₀ : z₀ ∈ V) (hz₀re : 1 < z₀.re) : Set.EqOn (fun s => g s * riemannZeta s) 1 V := by
  have hUo : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hg : DifferentiableOn ℂ g {s : ℂ | 1 / 2 < s.re} :=
    hconv.differentiableOn (Eventually.of_forall fun N => (eulerPartial_differentiable N).differentiableOn) hUo
  have hζ : DifferentiableOn ℂ riemannZeta V := fun s hs =>
    (differentiableAt_riemannZeta (fun h => hV1 (h ▸ hs))).differentiableWithinAt
  have hA : AnalyticOnNhd ℂ (fun s => g s * riemannZeta s) V :=
    ((hg.mono hVU).mul hζ).analyticOnNhd hVo
  have hB : AnalyticOnNhd ℂ (1 : ℂ → ℂ) V := analyticOnNhd_const
  refine hA.eqOn_of_preconnected_of_eventuallyEq hB hVc hz₀ ?_
  have hW : IsOpen ({s : ℂ | 1 < s.re} ∩ V) := (isOpen_lt continuous_const Complex.continuous_re).inter hVo
  filter_upwards [hW.mem_nhds ⟨hz₀re, hz₀⟩] with s hs
  have hsU : s ∈ {s : ℂ | 1 / 2 < s.re} := hVU hs.2
  have hlim := hconv.tendsto_at hsU
  have hgs : g s = (riemannZeta s)⁻¹ := tendsto_nhds_unique hlim (eulerPartial_tendsto_inv hs.1)
  simp only [Pi.one_apply, hgs]
  exact inv_mul_cancel₀ (riemannZeta_ne_zero_of_one_lt_re hs.1)

/-- **The Euler-product door.** If the partial Euler products `∏_{p<N}(1 − p^{−s})` converge locally uniformly
on `Re s > 1/2`, then `ζ(s) ≠ 0` for every `Re s > 1/2`. -/
theorem zeta_ne_zero_of_eulerProduct_converges {g : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn eulerPartial g atTop {s : ℂ | 1 / 2 < s.re})
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  rcases lt_trichotomy s.im 0 with him | him | him
  · -- lower quadrant
    have hV := mul_zeta_eq_one_on (V := {s : ℂ | 1 / 2 < s.re ∧ s.im < 0}) hconv
      ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const))
      (Convex.isPreconnected ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_lt _)))
      (fun s hs => hs.1) (fun h => by simp at h) (z₀ := 2 - Complex.I) (by simp <;> norm_num) (by simp)
    have := hV ⟨hs, him⟩
    intro hz; simp [hz] at this
  · -- the real axis
    have hsr : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [him])
    by_cases h1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h1
    · rw [hsr]; exact riemannZeta_ne_zero_of_real s.re (by linarith) (by linarith)
  · -- upper quadrant
    have hV := mul_zeta_eq_one_on (V := {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im}) hconv
      ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_const Complex.continuous_im))
      (Convex.isPreconnected ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_gt _)))
      (fun s hs => hs.1) (fun h => by simp at h) (z₀ := 2 + Complex.I) (by simp <;> norm_num) (by simp)
    have := hV ⟨hs, him⟩
    intro hz; simp [hz] at this

end RH.Shot
```

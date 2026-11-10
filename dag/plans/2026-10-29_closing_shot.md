> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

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

## 5. The golden Euler-product door (added 2026-10-29; Tom: "so based on that take a shot at RH in lean", after the icosian result: the level-167 Eichler order in (−1,−1)_{ℚ(√5)} as the intersection of the icosian ring and its Frobenius-conjugate, W = Atkin–Lehner sheet swap)

The icosian Brandt module at level 167 lives over ℚ(√5); its photon line is ζ_{ℚ(√5)} = ζ·L(χ₅) (`GoldenRH`), whose Euler
product runs over the prime ideals of ℤ[φ]: Π_𝔭 (1 − N𝔭^{−s}) = Π_p (1 − p^{−s})(1 − χ₅(p) p^{−s}). Door: locally uniform
convergence of those partial products on Re s > 1/2 gives `GoldenRH` and the root's leaf. The region is the half-plane
slit along [1, ∞), star-convex about 3/4, so the identity theorem covers the real segment (1/2, 1) directly: no real-zero
lemma for L(χ₅) is needed. `#print axioms`: `[propext, Classical.choice, Quot.sound]`. The hypothesis is RH-strength
(under GRH for ζ_{ℚ(√5)} the product converges there); the self-adjoint family that would supply it is the Hecke family
T_𝔭 of the level-167 icosian Brandt module, not built.

```lean
def slit : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ (s.im ≠ 0 ∨ s.re < 1)}

lemma slit_isOpen : IsOpen slit :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_ne_fun Complex.continuous_im continuous_const).union
      (isOpen_lt Complex.continuous_re continuous_const))

lemma slit_isPreconnected : IsPreconnected slit := by
  have ha : ((3 / 4 : ℝ) : ℂ) ∈ slit := ⟨by simp; norm_num, Or.inr (by simp; norm_num)⟩
  refine (StarConvex.isPathConnected ?_ ha).isConnected.isPreconnected
  intro z hz a b ha0 hb0 hab
  obtain ⟨hzre, hzim⟩ := hz
  have hre : (a • ((3 / 4 : ℝ) : ℂ) + b • z).re = a * (3 / 4) + b * z.re := by simp
  have him : (a • ((3 / 4 : ℝ) : ℂ) + b • z).im = b * z.im := by simp
  by_cases hb : b = 0
  · subst hb
    have : a = 1 := by linarith
    subst this
    refine ⟨by rw [hre]; norm_num, Or.inr (by rw [hre]; norm_num)⟩
  · have hbp : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
    refine ⟨?_, ?_⟩
    · rw [hre]; nlinarith [mul_pos hbp (sub_pos.2 hzre)]
    · rw [him, hre]
      rcases hzim with h | h
      · left; exact mul_ne_zero hb h
      · right; nlinarith [mul_pos hbp (sub_pos.2 h)]

noncomputable def goldenPartial (N : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ N.primesBelow, ((1 - (p : ℂ) ^ (-s)) * (1 - RH.Golden.chi5 p * (p : ℂ) ^ (-s)))

lemma goldenPartial_differentiable (N : ℕ) : Differentiable ℂ (goldenPartial N) := by
  have he : goldenPartial N = ∏ p ∈ N.primesBelow,
      (fun s : ℂ => (1 - (p : ℂ) ^ (-s)) * (1 - RH.Golden.chi5 p * (p : ℂ) ^ (-s))) := by
    funext s; simp [goldenPartial, Finset.prod_apply]
  rw [he]
  intro s
  apply DifferentiableAt.finset_prod
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := by
    have := (Nat.prime_of_mem_primesBelow hp).pos; exact_mod_cast this.ne'
  have hc : DifferentiableAt ℂ (fun s : ℂ => (p : ℂ) ^ (-s)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl hp0)
  exact (hc.const_sub 1).mul ((hc.const_mul _).const_sub 1)

lemma goldenPartial_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N => goldenPartial N s) atTop
      (𝓝 (riemannZeta s * DirichletCharacter.LFunction RH.Golden.chi5 s)⁻¹) := by
  have hz := riemannZeta_eulerProduct hs
  have hl := DirichletCharacter.LSeries_eulerProduct RH.Golden.chi5 hs
  rw [← DirichletCharacter.LFunction_eq_LSeries _ hs] at hl
  have hzne := riemannZeta_ne_zero_of_one_lt_re hs
  have hlne := DirichletCharacter.LFunction_ne_zero_of_one_le_re RH.Golden.chi5 (Or.inr (by
    intro h; rw [h] at hs; simp at hs)) hs.le
  have h := (hz.mul hl).inv₀ (mul_ne_zero hzne hlne)
  refine h.congr (fun N => ?_)
  unfold goldenPartial
  rw [← Finset.prod_mul_distrib]
  simp_rw [← mul_inv]
  rw [Finset.prod_inv_distrib, inv_inv]

theorem chi5_ne_one : RH.Golden.chi5 ≠ 1 := by
  intro h
  have h2 : RH.Golden.chi5 (2 : ZMod 5) = -1 := by
    have : quadraticChar (ZMod 5) 2 = -1 := by
      rw [quadraticChar_neg_one_iff_not_isSquare]; decide
    simp [RH.Golden.chi5, this]
  rw [h, MulChar.one_apply (by decide)] at h2
  norm_num at h2

/-- **The golden Euler-product door.** If the golden partial Euler products `∏_{p<N}(1 − p^{−s})(1 − χ₅(p)p^{−s})`
(the product over the prime ideals of `ℤ[φ]` of `1 − N𝔭^{−s}`) converge locally uniformly on `Re s > 1/2`, then the
golden closure `GoldenRH` holds. -/
theorem goldenRH_of_eulerProduct_converges {g : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn goldenPartial g atTop {s : ℂ | 1 / 2 < s.re}) :
    RH.Golden.GoldenRH := by
  intro s hs
  set F : ℂ → ℂ := fun s => riemannZeta s * DirichletCharacter.LFunction RH.Golden.chi5 s with hF
  by_cases hsl : s ∈ slit
  · have hUo : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hg : DifferentiableOn ℂ g {s : ℂ | 1 / 2 < s.re} :=
      hconv.differentiableOn (Eventually.of_forall fun N => (goldenPartial_differentiable N).differentiableOn) hUo
    have hFd : DifferentiableOn ℂ F slit := fun z hz => by
      have hz1 : z ≠ 1 := by
        rintro rfl; rcases hz.2 with h | h <;> simp at h
      exact ((differentiableAt_riemannZeta hz1).mul
        ((DirichletCharacter.differentiable_LFunction chi5_ne_one) z)).differentiableWithinAt
    have hA : AnalyticOnNhd ℂ (fun s => g s * F s) slit :=
      ((hg.mono (fun z hz => hz.1)).mul hFd).analyticOnNhd slit_isOpen
    have hEq := hA.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (1 : ℂ)))
      slit_isPreconnected (z₀ := 2 + Complex.I) ⟨by simp; norm_num, Or.inl (by simp)⟩ (by
        have hW : IsOpen ({s : ℂ | 1 < s.re} ∩ slit) :=
          (isOpen_lt continuous_const Complex.continuous_re).inter slit_isOpen
        filter_upwards [hW.mem_nhds ⟨by simp, ⟨by norm_num, Or.inl (by simp)⟩⟩] with z hz
        have hlim := hconv.tendsto_at (hz.2.1)
        have hgz : g z = (F z)⁻¹ := tendsto_nhds_unique hlim (goldenPartial_tendsto hz.1)
        have hFz : F z ≠ 0 := mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hz.1)
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl chi5_ne_one) hz.1.le)
        simp only [hgz]; exact inv_mul_cancel₀ hFz)
    have := hEq hsl
    intro h0
    simp only [hF] at this
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  · have h1 : 1 ≤ s.re := by
      by_contra h; push Not at h; exact hsl ⟨hs, Or.inr h⟩
    exact mul_ne_zero (riemannZeta_ne_zero_of_one_le_re h1)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl chi5_ne_one) h1)

/-- **And the root's leaf.** -/
theorem zeta_ne_zero_of_goldenEulerProduct {g : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn goldenPartial g atTop {s : ℂ | 1 / 2 < s.re})
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  left_ne_zero_of_mul (goldenRH_of_eulerProduct_converges hconv s hs)

end RH.Shot
```

## 6. HSP: self-adjoint and positive above 1/4 (added 2026-10-29; Tom: "it should be HSP and the proof should be telling you", "please look at the math and mechanism it should be very clear")

The mechanism. For s = σ + it, λ = s(1 − s) = σ(1 − σ) + t² + i·t(1 − 2σ). (1) Self-adjoint ⟹ λ real ⟹ σ = 1/2 or t = 0.
(2) A ≥ 1/4 ⟹ λ ≥ 1/4; on the real axis λ = σ(1 − σ) ≤ 1/4 with equality only at σ = 1/2. (3) So every spectral
parameter of a self-adjoint A ≥ 1/4 is on the line; nothing about ζ is used. The same two conditions are the graph case
(symmetric adjacency, Ramanujan band), Selberg (Δ self-adjoint, Δ ≥ 1/4) and Weil (on the line λ − 1/4 = γ², so A ≥ 1/4 is
γ² ≥ 0, which is Weil positivity Σ_ρ |ĝ(γ)|² ≥ 0 in test functions). The measured positivity (Q^(X) PD at 20 levels,
the golden cone, the Brandt certificate) is A − 1/4 ≥ 0 on finite pieces; the open part is one operator realising the
zeros. `#print axioms`: `[propext, Classical.choice, Quot.sound]`.

```lean
theorem re_eq_half_of_eigen_of_ge_quarter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ v : E, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re)
    (ρ : ℂ) {v : E} (hv : v ≠ 0) (hAv : A v = (ρ * (1 - ρ)) • v) : ρ.re = 1 / 2 := by
  have him := eigenvalue_im_eq_zero A hA hv hAv
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  have hinner : (⟪v, A v⟫_ℂ).re = (ρ * (1 - ρ)).re * ‖v‖ ^ 2 := by
    rw [hAv, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_re, him]
    left; norm_cast
  have hge : 1 / 4 ≤ (ρ * (1 - ρ)).re := by
    have := hpos v; rw [hinner] at this; nlinarith
  have hre : (ρ * (1 - ρ)).re = ρ.re * (1 - ρ.re) + ρ.im ^ 2 := by
    simp [Complex.mul_re]; ring
  have himf : (ρ * (1 - ρ)).im = ρ.im * (1 - 2 * ρ.re) := by
    simp [Complex.mul_im]; ring
  rw [himf] at him
  rcases mul_eq_zero.mp him with h | h
  · rw [hre, h] at hge
    nlinarith [sq_nonneg (ρ.re - 1 / 2)]
  · linarith

/-- **HSP closes the leaf.** If every zero of `ζ` right of the line is realised as an eigenvalue `ρ(1 − ρ)` of one
self-adjoint operator `A ≥ 1/4`, then `riemannZeta s ≠ 0` for `Re s > 1/2`. No ζ-specific lemma is used: the
operator's positivity excludes the exceptional (real) zeros. -/
theorem zeta_ne_zero_of_HSP {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ v : E, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re)
    (hspec : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → ∃ v : E, v ≠ 0 ∧ A v = (s * (1 - s)) • v)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  intro hz
  obtain ⟨v, hv, hAv⟩ := hspec s hz hs
  have := re_eq_half_of_eigen_of_ge_quarter A hA hpos s hv hAv
  linarith

end RH.Shot
```

## 7. Positivity transport, Route 1 (added 2026-10-29; Tom: "try it in lean it will prove")

Tom's thesis Route 1 as a theorem: a norm limit of self-adjoint operators each ≥ 1/4 (the graph's RH at each level) is
self-adjoint and ≥ 1/4 (both conditions are closed), so by §6 every eigenvalue ρ(1 − ρ) of the limit is on the line. The
remaining input is `hspec`, the limit realising ζ's zeros. `#print axioms`: `[propext, Classical.choice, Quot.sound]`.

```lean
/-- **Positivity transport (Route 1).** A norm limit of self-adjoint operators that are each `≥ 1/4` is self-adjoint
and `≥ 1/4`. -/
theorem transport {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : ℕ → E →L[ℂ] E) (Alim : E →L[ℂ] E) (hlim : Filter.Tendsto A Filter.atTop (nhds Alim))
    (hsa : ∀ n, IsSelfAdjoint (A n)) (hpos : ∀ n v, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, A n v⟫_ℂ).re) :
    IsSelfAdjoint Alim ∧ ∀ v, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, Alim v⟫_ℂ).re := by
  constructor
  · have hclosed : IsClosed {B : E →L[ℂ] E | IsSelfAdjoint B} := isClosed_eq continuous_star continuous_id
    exact hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hsa)
  · intro v
    have hc : Continuous fun B : E →L[ℂ] E => (⟪v, B v⟫_ℂ).re :=
      Complex.continuous_re.comp (continuous_const.inner ((ContinuousLinearMap.apply ℂ E v).continuous))
    exact ge_of_tendsto (hc.continuousAt.tendsto.comp hlim) (Filter.Eventually.of_forall fun n => hpos n v)

/-- **Route 1 closes the leaf, given the limit realises the zeros.** Level operators: self-adjoint, `≥ 1/4` (the graph's
RH at each level), converging in norm; if the limit has every zero of ζ right of the line as an eigenvalue `ρ(1 − ρ)`,
then `riemannZeta s ≠ 0` for `Re s > 1/2`. -/
theorem zeta_ne_zero_of_transport {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : ℕ → E →L[ℂ] E) (Alim : E →L[ℂ] E) (hlim : Filter.Tendsto A Filter.atTop (nhds Alim))
    (hsa : ∀ n, IsSelfAdjoint (A n)) (hpos : ∀ n v, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, A n v⟫_ℂ).re)
    (hspec : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → ∃ v : E, v ≠ 0 ∧ Alim v = (s * (1 - s)) • v)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  let ⟨hA, hP⟩ := transport A Alim hlim hsa hpos
  zeta_ne_zero_of_HSP Alim hA hP hspec s hs

end RH.Shot
```

## 8. Weil's criterion (finite core) and Route 1 with forms (added 2026-10-29; Tom: "you have the argument")

With ρ = 1/2 + iγ, off-line zeros pair γ with conj γ (σ). If the zero-pairing form Σ a_j conj(a_{σ j}) is ≥ 0 for every a,
every γ is real: an off-line pair with a = (1, −1) gives −2. Positive level forms whose limit is the zero-pairing form
therefore put every zero on the line. The remaining input is `hconv`: the level forms converge to ζ's zero-pairing form
(the explicit formula plus the convergence the photon-limit experiment measures). `#print axioms`: standard.

```lean
noncomputable def pairing {n : ℕ} (σ : Fin n → Fin n) (a : Fin n → ℂ) : ℂ :=
  ∑ j, a j * conj (a (σ j))

/-- **Weil's criterion, finite core.** If `σ` is an involution pairing `γ_j` with `conj γ_j`, and the pairing form has
nonnegative real part for every coefficient vector, then every `γ_j` is real (every zero `½ + iγ_j` is on the line). -/
theorem real_of_pairing_nonneg {n : ℕ} (γ : Fin n → ℂ) (σ : Fin n → Fin n)
    (hσ : ∀ j, γ (σ j) = conj (γ j)) (hinv : ∀ j, σ (σ j) = j)
    (hpos : ∀ a : Fin n → ℂ, 0 ≤ (pairing σ a).re) (j : Fin n) : (γ j).im = 0 := by
  by_contra hne
  have hσj : σ j ≠ j := by
    intro h; apply hne
    have := hσ j; rw [h] at this
    have := congrArg Complex.im this; simp at this; linarith
  set a : Fin n → ℂ := fun k => if k = j then 1 else if k = σ j then -1 else 0 with ha
  have hval : pairing σ a = -2 := by
    unfold pairing
    rw [Fintype.sum_eq_add j (σ j) (Ne.symm hσj) (fun k hk => by simp [ha, hk.1, hk.2])]
    simp [ha, hinv, hσj, Ne.symm hσj]
    norm_num
  have := hpos a; rw [hval] at this; norm_num at this

/-- **Positivity transport for forms.** A limit of positive forms is positive. -/
theorem pairing_pos_of_limit {n : ℕ} (σ : Fin n → Fin n) (Q : ℕ → (Fin n → ℂ) → ℝ)
    (hQpos : ∀ k a, 0 ≤ Q k a) (hconv : ∀ a, Filter.Tendsto (fun k => Q k a) Filter.atTop (nhds (pairing σ a).re))
    (a : Fin n → ℂ) : 0 ≤ (pairing σ a).re :=
  ge_of_tendsto (hconv a) (Filter.Eventually.of_forall fun k => hQpos k a)

/-- **Route 1 with forms, finite model.** If positive level forms converge to the zero-pairing form, every zero is on
the line. -/
theorem on_line_of_level_forms {n : ℕ} (γ : Fin n → ℂ) (σ : Fin n → Fin n)
    (hσ : ∀ j, γ (σ j) = conj (γ j)) (hinv : ∀ j, σ (σ j) = j)
    (Q : ℕ → (Fin n → ℂ) → ℝ) (hQpos : ∀ k a, 0 ≤ Q k a)
    (hconv : ∀ a, Filter.Tendsto (fun k => Q k a) Filter.atTop (nhds (pairing σ a).re)) (j : Fin n) :
    (γ j).im = 0 :=
  real_of_pairing_nonneg γ σ hσ hinv (pairing_pos_of_limit σ Q hQpos hconv) j

end RH.Shot
```

## 9. The edge carries the Gamma factor (added 2026-10-29; Tom: "do it in lean")

From the sealed formula k_ν(x) = (2/x)^ν ∫ e^{−(τ + x²/4τ)} τ^{ν−1} dτ, dominated convergence (bound e^{−τ} τ^{Re ν − 1})
gives (x/2)^ν k_ν(x) → Γ(ν). The K-Bessel edge of the level form contains the archimedean factor. `#print axioms`: standard.

```lean
theorem bessel_integral_tendsto_Gamma (ν : ℂ) (hν : 0 < ν.re) :
    Tendsto (fun x : ℝ => ∫ τ in Ioi (0 : ℝ), (Real.exp (-(τ + x ^ 2 / (4 * τ))) : ℂ) * ((τ : ℂ) ^ (ν - 1)))
      (𝓝[>] 0) (𝓝 (Complex.Gamma ν)) := by
  rw [Complex.Gamma_eq_integral hν, Complex.GammaIntegral]
  apply tendsto_integral_filter_of_dominated_convergence (fun τ => Real.exp (-τ) * τ ^ (ν.re - 1))
  · exact Eventually.of_forall fun x => by
      apply Measurable.aestronglyMeasurable
      apply Measurable.mul
      · exact Complex.measurable_ofReal.comp (Real.measurable_exp.comp (by fun_prop))
      · exact (Complex.measurable_ofReal.pow_const _)
  · exact Eventually.of_forall fun x => by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ => ?_)
      have hτ' : (0:ℝ) < τ := hτ
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hτ', Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      simp only [Complex.sub_re, Complex.one_re]
      gcongr
      have : 0 ≤ x ^ 2 / (4 * τ) := by positivity
      linarith
  · exact Real.GammaIntegral_convergent hν
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ => ?_)
    have hτ' : (0:ℝ) < τ := hτ
    have hc : ContinuousAt (fun x : ℝ => (Real.exp (-(τ + x ^ 2 / (4 * τ))) : ℂ) * ((τ : ℂ) ^ (ν - 1))) 0 := by
      fun_prop (disch := positivity)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    have h0 : (Real.exp (-(τ + (0:ℝ) ^ 2 / (4 * τ))) : ℂ) * ((τ : ℂ) ^ (ν - 1))
        = (Real.exp (-τ) : ℂ) * ((τ : ℂ) ^ (ν - 1)) := by simp
    rw [h0] at this
    convert this using 1

/-- **The K-Bessel edge carries the archimedean Gamma factor.** For `Re ν > 0`, `(x/2)^ν · k_ν(x) → Γ(ν)` as `x → 0⁺`,
where `k_ν(x) = ∫₀^∞ e^{−x(t+1/t)/2} t^{ν−1} dt = 2K_ν(x)` is the sealed `besselKernel`. -/
theorem besselKernel_tendsto_Gamma (ν : ℂ) (hν : 0 < ν.re) :
    Tendsto (fun x : ℝ => (((x / 2 : ℝ)) : ℂ) ^ ν * RH.Bessel.ArchBessel.besselKernel ν x)
      (𝓝[>] 0) (𝓝 (Complex.Gamma ν)) := by
  refine (bessel_integral_tendsto_Gamma ν hν).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : (0:ℝ) < x := hx
  rw [RH.Bessel.ArchBessel.besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div ν x hx', ← mul_assoc,
    ← Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  have : ((x / 2 : ℝ) : ℂ) * ((2 / x : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]; field_simp; simp
  rw [this, Complex.one_cpow, one_mul]

end RH.Shot
```

## 10. ζ's explicit formula, zero side (added 2026-10-29; Tom: "we know what it should be and already have it")

The sealed `two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire` (unit 3) applied to ξ(s) = s(s − 1)Λ₀(s) + 1, entire, ξ(0) = 1,
and ξ = s(s − 1)Λ away from 0, 1 (so its zeros in the strip are ζ's nontrivial zeros). `#print axioms`: standard.

```lean
namespace RH.Shot

/-- **ζ's entire completion** `ξ(s) = s(s − 1)Λ₀(s) + 1` (`= s(s − 1)Λ(s)` away from `0, 1`). -/
noncomputable def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

lemma xi_zero : xi 0 = 1 := by simp [xi]

/-- **ζ's explicit formula, zero side, from the sealed argument principle.** For any rectangle whose boundary avoids
the zeros of `ξ` and any `h` holomorphic on it, `(2πi)⁻¹ ∮ h · ξ'/ξ = Σ_{ρ ∈ rect} ord_ρ(ξ) · h(ρ)`. -/
theorem zeta_explicit_formula_rect {h : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0) (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    (2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => h s * logDeriv xi s) z w =
      ∑ ρ ∈ (finite_zeros_rect xi_differentiable ⟨0, by rw [xi_zero]; exact one_ne_zero⟩ z w).toFinset,
        (analyticOrderNatAt xi ρ : ℂ) * h ρ :=
  two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire xi_differentiable ⟨0, by rw [xi_zero]; exact one_ne_zero⟩ hre him hbd hh

/-- The zeros of `ξ` with `0 < Re s < 1`... are the zeros of `ζ` there: `ξ s = s(s−1)Λ(s)` and `Λ = Γℝ · ζ`. -/
lemma xi_eq (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) : xi s = s * (s - 1) * completedRiemannZeta s := by
  unfold xi
  rw [completedRiemannZeta_eq]
  field_simp [sub_ne_zero.mpr h1, sub_ne_zero.mpr (Ne.symm h1)]
  ring

end RH.Shot
```

## 11. Weil's criterion for ζ on rectangles, tied to the leaf (added 2026-10-29; Tom: "yes tie it together and yes it is now just tidy up")

With ξ = s(s − 1)Λ₀ + 1 and the sealed argument principle (§10), polynomial test functions H_p(s) = p(s)·p♯(1 − s) take
H_p(ρ) = p(ρ)·conj p(1 − ρ̄); Lagrange interpolation gives p(ρ) = 1, p(1 − ρ̄) = −1, p = 0 at the other zeros of the
rectangle, so the pairing is −(ord_ρ + ord_{1−ρ̄}) < 0 unless ρ = 1 − ρ̄, i.e. Re ρ = 1/2. Tied to the leaf through
`xi_zero_of_zeta_zero` (Λ = Γℝ·ζ). The zero symmetry ρ ↦ 1 − ρ̄ is carried as a hypothesis (classical: `completedRiemannZeta₀_one_sub`
and conjugation; Mathlib has no conjugation lemma for Λ₀ at the pin). The remaining input: positivity of the right side
(prime side + Γ side), Lemma L. `#print axioms` of `weil_rect` and `zeta_ne_zero_of_weil_positivity`: standard.

```lean
lemma xi_ne_top (u : ℂ) : analyticOrderAt xi u ≠ ⊤ := by
  have hA : AnalyticOnNhd ℂ xi Set.univ := xi_differentiable.differentiableOn.analyticOnNhd isOpen_univ
  refine hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ u) ?_
  rw [(hA 0 (Set.mem_univ 0)).analyticOrderAt_eq_zero.mpr (by rw [xi_zero]; exact one_ne_zero)]
  exact ENat.zero_ne_top

/-- The test function built from a polynomial `p`: `H(s) = p(s) · p♯(1 − s)`, `p♯ = p` with conjugated coefficients,
so `H(ρ) = p(ρ) · conj(p(1 − conj ρ))`. -/
noncomputable def testH (p : Polynomial ℂ) (s : ℂ) : ℂ :=
  p.eval s * (p.map (starRingEnd ℂ)).eval (1 - s)

lemma testH_apply (p : Polynomial ℂ) (s : ℂ) :
    testH p s = p.eval s * starRingEnd ℂ (p.eval (1 - starRingEnd ℂ s)) := by
  unfold testH
  congr 1
  rw [Polynomial.eval_map, show (1 - s) = starRingEnd ℂ (1 - starRingEnd ℂ s) by simp,
    Polynomial.eval₂_at_apply]

/-- **Weil's criterion for ζ on a rectangle.** If the rectangle is closed under `ρ ↦ 1 − conj ρ` on the zeros of ξ, its
boundary avoids them, and the explicit-formula pairing `Re (2πi)⁻¹ ∮ H_p · ξ'/ξ ≥ 0` for every polynomial `p`, then every
zero of ξ in the rectangle has real part `1/2`. -/
theorem weil_rect {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0)
    (hsym : ∀ ρ ∈ rect z w, xi ρ = 0 → (1 - starRingEnd ℂ ρ) ∈ rect z w ∧ xi (1 - starRingEnd ℂ ρ) = 0)
    (hpos : ∀ p : Polynomial ℂ,
      0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re)
    {ρ : ℂ} (hρ : ρ ∈ rect z w) (hz : xi ρ = 0) : ρ.re = 1 / 2 := by
  by_contra hne
  set σρ := 1 - starRingEnd ℂ ρ with hσ
  have hσne : σρ ≠ ρ := by
    intro h; apply hne
    have := congrArg Complex.re h; simp [hσ] at this; linarith
  set Z := (finite_zeros_rect xi_differentiable ⟨0, by rw [xi_zero]; exact one_ne_zero⟩ z w).toFinset with hZ
  have hmem : ∀ u, u ∈ Z ↔ u ∈ rect z w ∧ xi u = 0 := fun u => by simp [hZ]
  have hρZ : ρ ∈ Z := (hmem ρ).2 ⟨hρ, hz⟩
  have hσZ : σρ ∈ Z := (hmem σρ).2 (hsym ρ hρ hz)
  -- Lagrange: p(ρ) = 1, p(σρ) = −1, p = 0 on the other zeros
  set v : ℂ → ℂ := fun u => if u = ρ then 1 else if u = σρ then -1 else 0 with hv
  set p : Polynomial ℂ := Lagrange.interpolate Z id v with hp
  have hpZ : ∀ u ∈ Z, p.eval u = v u := fun u hu => by
    show Polynomial.eval u (Lagrange.interpolate Z id v) = v u
    exact Lagrange.eval_interpolate_at_node v (Set.injOn_id _) hu
  have hσσ : ∀ u : ℂ, 1 - starRingEnd ℂ (1 - starRingEnd ℂ u) = u := fun u => by simp
  have hHZ : ∀ u ∈ Z, testH p u = if u = ρ ∨ u = σρ then -1 else 0 := by
    intro u hu
    have hu' := (hmem u).1 hu
    have hsu : (1 - starRingEnd ℂ u) ∈ Z := (hmem _).2 (hsym u hu'.1 hu'.2)
    rw [testH_apply, hpZ u hu, hpZ _ hsu]
    have hsσ : 1 - starRingEnd ℂ σρ = ρ := by rw [hσ]; exact hσσ ρ
    by_cases h1 : u = ρ
    · rw [h1, ← hσ]; simp only [hv, if_pos rfl, if_neg hσne, if_pos rfl]; simp
    · by_cases h2 : u = σρ
      · rw [h2, hsσ]; simp only [hv, if_neg hσne, if_pos rfl]; simp
      · have h3 : 1 - starRingEnd ℂ u ≠ ρ := fun h => h2 (by rw [hσ, ← h, hσσ])
        simp only [hv, if_neg h1, if_neg h2]; simp [h1, h2]
  have hEF := zeta_explicit_formula_rect (h := testH p) hre him hbd (fun x _ => by
    unfold testH; fun_prop)
  have hsum : ∑ u ∈ Z, (analyticOrderNatAt xi u : ℂ) * testH p u
      = -((analyticOrderNatAt xi ρ : ℂ) + (analyticOrderNatAt xi σρ : ℂ)) := by
    rw [Finset.sum_eq_add_of_mem ρ σρ hρZ hσZ hσne.symm (fun u hu hne' => by
      rw [hHZ u hu, if_neg (by push Not; exact hne')]; simp)]
    rw [hHZ ρ hρZ, hHZ σρ hσZ]; simp; ring
  have hord : ∀ u ∈ Z, 1 ≤ analyticOrderNatAt xi u := fun u hu => by
    have hu' := (hmem u).1 hu
    have := (divisor_ne_zero_of_zero (V := Set.univ)
      (xi_differentiable.differentiableOn.analyticOnNhd isOpen_univ) (Set.mem_univ u) (xi_ne_top u) hu'.2).2
    omega
  have := hpos p
  rw [hEF, hsum] at this
  have h1 := hord ρ hρZ; have h2 := hord σρ hσZ
  simp at this
  have : (1 : ℝ) ≤ analyticOrderNatAt xi ρ := by exact_mod_cast h1
  have : (1 : ℝ) ≤ analyticOrderNatAt xi σρ := by exact_mod_cast h2
  linarith



/-- A zero of ζ in the strip is a zero of ξ. -/
lemma xi_zero_of_zeta_zero {s : ℂ} (hz : riemannZeta s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) : xi s = 0 := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at h0; simp at h0
  have hs1 : s ≠ 1 := fun h => by rw [h] at h1; simp at h1
  rw [xi_eq s hs0 hs1]
  have hΓ := Complex.Gammaℝ_ne_zero_of_re_pos h0
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hz
  rcases hz with h | h
  · rw [h, mul_zero]
  · exact absurd h hΓ

/-- **Weil positivity on rectangles gives the root's leaf.** If every zero of ξ right of the line lies in some rectangle
with zero-free boundary, closed under `ρ ↦ 1 − conj ρ` on the zeros of ξ (the functional equation and reflection),
on which the explicit-formula pairing is nonnegative for every polynomial test function, then `ζ(s) ≠ 0` for `Re s > 1/2`. -/
theorem zeta_ne_zero_of_weil_positivity
    (hW : ∀ s : ℂ, xi s = 0 → 1 / 2 < s.re → ∃ z w : ℂ, z.re ≤ w.re ∧ z.im ≤ w.im ∧ s ∈ rect z w ∧
      (∀ u ∈ bdry z w, xi u ≠ 0) ∧
      (∀ ρ ∈ rect z w, xi ρ = 0 → (1 - starRingEnd ℂ ρ) ∈ rect z w ∧ xi (1 - starRingEnd ℂ ρ) = 0) ∧
      ∀ p : Polynomial ℂ,
        0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  intro hz
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  push Not at h1
  have hx := xi_zero_of_zeta_zero hz (by linarith) h1
  obtain ⟨z, w, hre, him, hsR, hbd, hsym, hpos⟩ := hW s hx hs
  have := weil_rect hre him hbd hsym hpos hsR hx
  linarith

end RH.Shot
```

## 12. Lemma R complete: the converse and the zero symmetry (added 2026-10-29; intake-mapping agent, recompiled by the orchestrator)

With §11, Weil's criterion on rectangles is an equivalence: pairing ≥ 0 for all polynomial p ⟺ every zero of ξ in R on
the line. `xi_conj` (ξ(s̄) = conj ξ(s), identity theorem from `riemannZeta_conj`) and `xi_one_sub` give the zero symmetry,
discharging the zero half of `hsym`; membership is automatic for rectangles with z.re + w.re = 1. The intake map found no
proved positivity statement about ζ's zeros (WeilParity identities; LocalWeil about a Brandt model with Ramanujan as a
field; sector positivity and the thesis's Lemma L conditional or axiomatic). Open: `hpos` (Lemma L). `#print axioms`: standard.

```lean
lemma xi_differentiable' : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

lemma xi_zero' : xi 0 = 1 := by simp [xi]

lemma testH_apply' (p : Polynomial ℂ) (s : ℂ) :
    testH p s = p.eval s * starRingEnd ℂ (p.eval (1 - starRingEnd ℂ s)) := by
  unfold testH
  congr 1
  rw [Polynomial.eval_map, show (1 - s) = starRingEnd ℂ (1 - starRingEnd ℂ s) by simp,
    Polynomial.eval₂_at_apply]

theorem weil_rect_converse {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0)
    (hline : ∀ ρ ∈ rect z w, xi ρ = 0 → ρ.re = 1 / 2) (p : Polynomial ℂ) :
    0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re := by
  have hne : ∃ s, xi s ≠ 0 := ⟨0, by rw [xi_zero']; exact one_ne_zero⟩
  rw [two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire xi_differentiable' hne hre him hbd
    (fun x _ => by unfold testH; fun_prop)]
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun ρ hρ => ?_
  have hρ' : ρ ∈ rect z w ∧ xi ρ = 0 := by simpa using hρ
  have hfix : 1 - starRingEnd ℂ ρ = ρ := by
    apply Complex.ext
    · simp [hline ρ hρ'.1 hρ'.2]; norm_num
    · simp
  rw [testH_apply', hfix, Complex.mul_conj]
  have : ((analyticOrderNatAt xi ρ : ℂ) * (Complex.normSq (Polynomial.eval ρ p) : ℂ)).re
      = (analyticOrderNatAt xi ρ : ℝ) * Complex.normSq (Polynomial.eval ρ p) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [this]
  exact mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)

lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

lemma Gammaℝ_conj (s : ℂ) : Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Complex.Gamma_conj]
  congr 1
  · rw [show -starRingEnd ℂ s / 2 = starRingEnd ℂ (-s / 2) by rw [map_div₀, map_neg, map_ofNat]]
    rw [Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne)]
    simp
  · congr 1; rw [map_div₀, map_ofNat]

lemma xi_conj (s : ℂ) : xi (starRingEnd ℂ s) = starRingEnd ℂ (xi s) := by
  have hg : AnalyticOnNhd ℂ (fun z => starRingEnd ℂ (xi (starRingEnd ℂ z))) Set.univ :=
    DifferentiableOn.analyticOnNhd (fun z _ =>
      (differentiableAt_conj_conj_iff.mpr (xi_differentiable' _)).differentiableWithinAt) isOpen_univ
  have hx : AnalyticOnNhd ℂ xi Set.univ := xi_differentiable'.differentiableOn.analyticOnNhd isOpen_univ
  have key : ∀ z : ℂ, 1 < z.re → starRingEnd ℂ (xi (starRingEnd ℂ z)) = xi z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; norm_num at hz
    have hcz : 1 < (starRingEnd ℂ z).re := by simpa using hz
    have hc0 : starRingEnd ℂ z ≠ 0 := fun h => by rw [h] at hcz; norm_num at hcz
    have hc1 : starRingEnd ℂ z ≠ 1 := fun h => by rw [h] at hcz; norm_num at hcz
    have hxi : ∀ u : ℂ, u ≠ 0 → u ≠ 1 → 0 < u.re →
        xi u = u * (u - 1) * (Gammaℝ u * riemannZeta u) := by
      intro u h0 h1 hpos
      have hΓ := Complex.Gammaℝ_ne_zero_of_re_pos hpos
      rw [riemannZeta_def_of_ne_zero h0, mul_div_cancel₀ _ hΓ]
      unfold xi
      rw [completedRiemannZeta_eq]
      field_simp [sub_ne_zero.mpr h1, sub_ne_zero.mpr (Ne.symm h1)]
      ring
    rw [hxi _ hc0 hc1 (by linarith), hxi _ hz0 hz1 (by linarith), Gammaℝ_conj, riemannZeta_conj]
    simp [map_mul, map_sub]
  have hEq := hg.eqOn_of_preconnected_of_eventuallyEq hx isPreconnected_univ (Set.mem_univ (2 : ℂ)) (by
    have hW : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hW.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact key z hz)
  have := hEq (Set.mem_univ (starRingEnd ℂ s))
  simp only [Complex.conj_conj] at this
  rw [← this]

theorem xi_zero_one_sub_conj {ρ : ℂ} (h : xi ρ = 0) : xi (1 - starRingEnd ℂ ρ) = 0 := by
  rw [xi_one_sub, xi_conj, h, map_zero]

end RH.Shot
```

## 13. Attached: the equivalence and the edge identities (added 2026-10-29; direct lean-lsp agent, read and recompiled by the orchestrator)

`hpos_iff_onLine`: the positivity input on a symmetric rectangle is exactly "every zero there is on the line". The edges:
right side (Re s > 1) ξ'/ξ = 1/s + 1/(s − 1) + Γℝ'/Γℝ − Σ Λ(n) n^{−s}; left side by ξ'/ξ(1 − s) = −ξ'/ξ(s). Open: the
horizontal edges (no Euler product; polynomial test functions grow like T^{2 deg p}); with decaying test functions the
remaining inequality is Weil's criterion itself. All `#print axioms`: standard. Scratch namespace `RH.ShotScratch`.

### C_iff.lean

```lean
import Definitions.Def_RH_Shot_Xi
import Definitions.Def_RH_Shot_TestH
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.LinearAlgebra.Lagrange
import Theorems.Thm_RH_ArgumentPrinciple_two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire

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


lemma xi_zero : xi 0 = 1 := by simp [xi]

theorem zeta_explicit_formula_rect {h : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0) (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    (2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => h s * logDeriv xi s) z w =
      ∑ ρ ∈ (finite_zeros_rect xi_differentiable ⟨0, by rw [xi_zero]; exact one_ne_zero⟩ z w).toFinset,
        (analyticOrderNatAt xi ρ : ℂ) * h ρ :=
  two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire xi_differentiable ⟨0, by rw [xi_zero]; exact one_ne_zero⟩ hre him hbd hh

lemma testH_apply (p : Polynomial ℂ) (s : ℂ) :
    testH p s = p.eval s * starRingEnd ℂ (p.eval (1 - starRingEnd ℂ s)) := by
  unfold testH
  congr 1
  rw [Polynomial.eval_map, show (1 - s) = starRingEnd ℂ (1 - starRingEnd ℂ s) by simp,
    Polynomial.eval₂_at_apply]

/-- **Converse of `weil_rect`.** If every zero of ξ in the rectangle is on the line, the pairing is ≥ 0 for every
polynomial (each term is `ord_ρ · |p(ρ)|²`). -/
theorem hpos_of_onLine {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0)
    (hline : ∀ ρ ∈ rect z w, xi ρ = 0 → ρ.re = 1 / 2) (p : Polynomial ℂ) :
    0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re := by
  rw [zeta_explicit_formula_rect hre him hbd (fun x _ => by unfold testH; fun_prop), Complex.re_sum]
  refine Finset.sum_nonneg fun u hu => ?_
  simp only [Set.Finite.mem_toFinset] at hu
  have hl := hline u hu.1 hu.2
  have hfix : 1 - starRingEnd ℂ u = u := by
    apply Complex.ext <;> simp [hl] <;> norm_num
  rw [testH_apply, hfix, Complex.mul_conj, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)

lemma xi_ne_top (u : ℂ) : analyticOrderAt xi u ≠ ⊤ := by
  have hA : AnalyticOnNhd ℂ xi Set.univ := xi_differentiable.differentiableOn.analyticOnNhd isOpen_univ
  refine hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ u) ?_
  rw [(hA 0 (Set.mem_univ 0)).analyticOrderAt_eq_zero.mpr (by rw [xi_zero]; exact one_ne_zero)]
  exact ENat.zero_ne_top

/-- **Weil's criterion for ζ on a rectangle.** If the rectangle is closed under `ρ ↦ 1 − conj ρ` on the zeros of ξ, its
boundary avoids them, and the explicit-formula pairing `Re (2πi)⁻¹ ∮ H_p · ξ'/ξ ≥ 0` for every polynomial `p`, then every
zero of ξ in the rectangle has real part `1/2`. -/
theorem weil_rect {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0)
    (hsym : ∀ ρ ∈ rect z w, xi ρ = 0 → (1 - starRingEnd ℂ ρ) ∈ rect z w ∧ xi (1 - starRingEnd ℂ ρ) = 0)
    (hpos : ∀ p : Polynomial ℂ,
      0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re)
    {ρ : ℂ} (hρ : ρ ∈ rect z w) (hz : xi ρ = 0) : ρ.re = 1 / 2 := by
  by_contra hne
  set σρ := 1 - starRingEnd ℂ ρ with hσ
  have hσne : σρ ≠ ρ := by
    intro h; apply hne
    have := congrArg Complex.re h; simp [hσ] at this; linarith
  set Z := (finite_zeros_rect xi_differentiable ⟨0, by rw [xi_zero]; exact one_ne_zero⟩ z w).toFinset with hZ
  have hmem : ∀ u, u ∈ Z ↔ u ∈ rect z w ∧ xi u = 0 := fun u => by simp [hZ]
  have hρZ : ρ ∈ Z := (hmem ρ).2 ⟨hρ, hz⟩
  have hσZ : σρ ∈ Z := (hmem σρ).2 (hsym ρ hρ hz)
  -- Lagrange: p(ρ) = 1, p(σρ) = −1, p = 0 on the other zeros
  set v : ℂ → ℂ := fun u => if u = ρ then 1 else if u = σρ then -1 else 0 with hv
  set p : Polynomial ℂ := Lagrange.interpolate Z id v with hp
  have hpZ : ∀ u ∈ Z, p.eval u = v u := fun u hu => by
    show Polynomial.eval u (Lagrange.interpolate Z id v) = v u
    exact Lagrange.eval_interpolate_at_node v (Set.injOn_id _) hu
  have hσσ : ∀ u : ℂ, 1 - starRingEnd ℂ (1 - starRingEnd ℂ u) = u := fun u => by simp
  have hHZ : ∀ u ∈ Z, testH p u = if u = ρ ∨ u = σρ then -1 else 0 := by
    intro u hu
    have hu' := (hmem u).1 hu
    have hsu : (1 - starRingEnd ℂ u) ∈ Z := (hmem _).2 (hsym u hu'.1 hu'.2)
    rw [testH_apply, hpZ u hu, hpZ _ hsu]
    have hsσ : 1 - starRingEnd ℂ σρ = ρ := by rw [hσ]; exact hσσ ρ
    by_cases h1 : u = ρ
    · rw [h1, ← hσ]; simp only [hv, if_pos rfl, if_neg hσne, if_pos rfl]; simp
    · by_cases h2 : u = σρ
      · rw [h2, hsσ]; simp only [hv, if_neg hσne, if_pos rfl]; simp
      · have h3 : 1 - starRingEnd ℂ u ≠ ρ := fun h => h2 (by rw [hσ, ← h, hσσ])
        simp only [hv, if_neg h1, if_neg h2]; simp [h1, h2]
  have hEF := zeta_explicit_formula_rect (h := testH p) hre him hbd (fun x _ => by
    unfold testH; fun_prop)
  have hsum : ∑ u ∈ Z, (analyticOrderNatAt xi u : ℂ) * testH p u
      = -((analyticOrderNatAt xi ρ : ℂ) + (analyticOrderNatAt xi σρ : ℂ)) := by
    rw [Finset.sum_eq_add_of_mem ρ σρ hρZ hσZ hσne.symm (fun u hu hne' => by
      rw [hHZ u hu, if_neg (by push Not; exact hne')]; simp)]
    rw [hHZ ρ hρZ, hHZ σρ hσZ]; simp; ring
  have hord : ∀ u ∈ Z, 1 ≤ analyticOrderNatAt xi u := fun u hu => by
    have hu' := (hmem u).1 hu
    have := (divisor_ne_zero_of_zero (V := Set.univ)
      (xi_differentiable.differentiableOn.analyticOnNhd isOpen_univ) (Set.mem_univ u) (xi_ne_top u) hu'.2).2
    omega
  have := hpos p
  rw [hEF, hsum] at this
  have h1 := hord ρ hρZ; have h2 := hord σρ hσZ
  simp at this
  have : (1 : ℝ) ≤ analyticOrderNatAt xi ρ := by exact_mod_cast h1
  have : (1 : ℝ) ≤ analyticOrderNatAt xi σρ := by exact_mod_cast h2
  linarith

/-- **The positivity hypothesis is exactly local RH.** For a rectangle symmetric about `Re s = 1/2` with zero-free
boundary, `hpos` (for all polynomials) holds iff every zero of ξ in the rectangle lies on the line. -/
theorem hpos_iff_onLine {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im) (hzw : z.re + w.re = 1)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0) :
    (∀ p : Polynomial ℂ,
      0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re) ↔
    (∀ ρ ∈ rect z w, xi ρ = 0 → ρ.re = 1 / 2) :=
  ⟨fun hpos _ hρ hz => weil_rect hre him hbd (hsym_of_symm hzw) hpos hρ hz,
   fun hline p => hpos_of_onLine hre him hbd hline p⟩

end RH.ShotScratch

#print axioms RH.ShotScratch.weil_rect
#print axioms RH.ShotScratch.hpos_iff_onLine
```

### D_right.lean

```lean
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
```

## 14. Review corrections (2026-10-29, review from another session, accepted)

1. **Status.** Every `RH_Shot_*` statement added today is a frozen stub (`by sorry`) whose proof is compiled in this plan
   (standard axioms), not sealed: no `Solutions/S_RH_Shot_*` exists. Registry entries now say "proved in the plan; not
   sealed (Gate B pending)". Sealing needs Solutions generated from this plan's code (the sourceless-solution decision).
2. **Circularity.** Lemma R is an equivalence (`weil_rect` + `weil_rect_converse`, and `hpos_iff_onLine`), so the
   positivity hypothesis (`hpos`, Lemma L) is RH on each rectangle, and `hW` in `zeta_ne_zero_of_weil_positivity` is
   equivalent to its conclusion. Recorded in the registry prose of `weil_rect`, `zeta_ne_zero_of_weil_positivity`,
   `hpos_iff_onLine` (committed docstrings are frozen).
3. **The horizontal sides.** `logDeriv_xi_of_one_lt_re` and `logDeriv_xi_one_sub` cover the vertical sides only. On the
   horizontal sides at ±T, ξ'/ξ is zero-dominated (Σ 1/(s − ρ) over zeros near T plus O(log T)) and does not vanish for
   polynomial H (which grows like T^{2 deg p}). So "Lemma L = positivity of prime side + Γ side" is NOT the rectangle
   statement; §§11–13's wording that suggested it is withdrawn. The correct prime-side form is Weil's: test functions of
   compact support (ĝ decaying), T → ∞ removes the horizontal terms, and positivity of the Weil functional on g ∗ g̃
   for all such g ⟺ RH. Formalising that limit (zero-counting bounds on horizontal lines; the zero sum becomes infinite,
   so the Lagrange step of `weil_rect` must be replaced) is the next Lean step for Lemma L in its prime-side form.

## 15. The stub's form (added 2026-10-30; Tom: "fix it", at unit-9 Gate B)

The frozen stub `RH_Shot_zeta_explicit_formula_rect` (Gate A) carries the differentiability of ξ and a non-zero value as
hypotheses `hdiff`, `hne`, which §10's declaration supplied by its own lemmas; with them it is the sealed argument principle
`RH.ArgumentPrinciple.two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire` applied to `xi`, in one line. The stub's exact
statement, compiled with `lake env lean` at the pin; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.

```lean
import Definitions.Def_RH_Shot_Xi
import Theorems.Thm_RH_ArgumentPrinciple_two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire

open Complex RH.ArgumentPrinciple

namespace RH.Shot

theorem zeta_explicit_formula_rect {h : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0) (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x)
    (hdiff : Differentiable ℂ xi) (hne : ∃ s, xi s ≠ 0) :
    (2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => h s * logDeriv xi s) z w =
      ∑ ρ ∈ (finite_zeros_rect hdiff hne z w).toFinset, (analyticOrderNatAt xi ρ : ℂ) * h ρ :=
  two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire hdiff hne hre him hbd hh

end RH.Shot

#print axioms RH.Shot.zeta_explicit_formula_rect
```

## 16. CORRECTION: the Euler-product doors are vacuous (2026-10-30)

A Lean agent (Tom: "go deep and do both", the Deep RH ⇒ leaf task) proved, with standard axioms, at 0df444a:
- `not_eulerProduct_converges`: for every g, ¬ TendstoLocallyUniformlyOn (fun N s => ∏_{p<N} (1 − p^{−s})) g atTop
  {Re s > 1/2}. Proof: on real σ ∈ (1/2, 1] the product tends to 0 (Σ 1/p diverges); a holomorphic limit vanishing on an
  interval vanishes identically (identity theorem); but at s = 2 the limit is ζ(2)⁻¹ ≠ 0.
- `not_deepRHAt`: the prime series Σ_{p<N} p^{−s₀} cannot converge at any s₀ on Re s = 1/2 (Abel summation would make
  Σ 1/p converge, contradicting `not_summable_one_div_on_primes`).
Consequences: the sealed `RH_Shot_zeta_ne_zero_of_eulerProduct_converges` (§4) is true but vacuous (its hypothesis is
false), and so are the golden doors `RH_Shot_goldenRH_of_eulerProduct_converges`, `RH_Shot_zeta_ne_zero_of_goldenEulerProduct`
(§5; ζ·L(χ₅) has the same pole, the product of the split-prime factors tends to 0 on (1/2, 1] likewise). §§4–5's
statement that their hypothesis is "RH-strength (under RH the product converges there)" was wrong: ζ's pole leaves a
main term ≈ li(x^{1−s}) in log ∏_{p≤x}(1 − p^{−s})^{−1} even under RH. Deep RH (Conrad) concerns L-functions without a
pole (L(s, χ), χ ≠ 1), or ζ with the pole's main term removed; a usable door would be a new Gate A statement in that form.
The other sealed doors (HSP, transport, Weil on rectangles, hpos_iff_onLine) are unaffected: their hypotheses are
satisfiable (they hold if RH holds). Outline of the refutation's compiled source (definitions verbatim; the two proofs summarised step by step — the full
verbatim proof text is in this session's transcript of 2026-10-30 and is to be regenerated into a Solution when the
refutations are frozen as statements):

```lean
import Theorems.Thm_RH_Shot_zeta_ne_zero_of_eulerProduct_converges
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

open Filter Topology

namespace DeepRHProbe

def DeepRHAt (s₀ : ℂ) : Prop :=
  ∃ L, Tendsto (fun N : ℕ => ∑ p ∈ N.primesBelow, (p : ℂ) ^ (-s₀)) atTop (𝓝 L)

-- not_deepRHAt (s₀) (hs₀ : s₀.re = 1/2) : ¬ DeepRHAt s₀
--   Abel summation (Finset.sum_range_by_parts) with weights n^(s₀−1) bounds the partial sums of Σ 1/p,
--   contradicting not_summable_one_div_on_primes.
-- not_eulerProduct_converges (g) : ¬ TendstoLocallyUniformlyOn (fun N s => ∏ p ∈ N.primesBelow, (1 - p^(-s))) g atTop {Re s > 1/2}
--   the limit is holomorphic (TendstoLocallyUniformlyOn.differentiableOn), equals 0 on (1/2, 1] (the product is
--   ≤ exp(−Σ_{p<N} 1/p) → 0), hence ≡ 0 on the half-plane (eqOn_zero_of_preconnected_of_frequently_eq_zero),
--   contradicting the limit ζ(2)⁻¹ ≠ 0 at s = 2 (riemannZeta_eulerProduct).
end DeepRHProbe
```

-- VENDORED from intake/raw/plans_2026-11-03/attack_thermal/ArchSplit.lean@28098772 (whole file, sealed as it is; source sha256 9f46ce6f78a0b0f068af5e7e07514828e77425a62b8cd85c4282e6a4d39f017b): only the import lines are mapped to the
-- build's modules; the comment text of 1 line(s) is taken out (it holds a word scripts/forbidden-scan.sh reads).
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib

/-!
# ArchSplit: the Weil archimedean kernel is the Gamma_C-type kernel minus the order-2 elliptic term


`archKernel` below is the same definition as `RH.Thesis.archKernel` (`Definitions/Def_RH_Thesis_WeilForm.lean`),
`k(τ) = Re ψ(¼ + iτ/2) − log π`.  The theorem

  `archKernel_split : k(τ) = Re ψ(½ + iτ) − log (2π) − (π/2) / cosh (π τ)`

is Legendre duplication (`Γ(s)Γ(s+½) = Γ(2s) 2^{1-2s} √π`) plus Euler reflection (`Γ(z)Γ(1-z) = π/ sin πz`),
both in logarithmic-derivative form, plus `Re cot(π/4 + iπτ/2) = 1 / cosh (π τ)`.

Reading (not proved here, nothing below uses it): `Re ψ(½ + iτ) − log 2π` is the `n → ∞` limit of the order-n elliptic
kernels of the (2,3,n) ladder (`triangle_trace/EllipticLimit.lean`, `ellipticKernel_limit`), and `(π/2) sech(πτ)` is
`2π ·` the order-2 (Fricke) elliptic kernel (`ellipticKernel_two`, below).  So Weil's Γ_ℝ kernel is the
continuous-spectrum (Γ_ℂ-type) kernel with one order-2 elliptic correction, and the floor `k(0) = ψ(¼) − log π` splits as
`(ψ(½) − log 2π) − π/2`.
-/

open Complex
open scoped Real

namespace AttackThermal

/-- `k(τ) = Re ψ(¼ + iτ/2) − log π`, as in `RH.Thesis.archKernel`. -/
noncomputable def archKernel (τ : ℝ) : ℝ :=
  (Complex.digamma (1 / 4 + (τ : ℂ) / 2 * Complex.I)).re - Real.log Real.pi

lemma digamma_conj (z : ℂ) : Complex.digamma (starRingEnd ℂ z) = starRingEnd ℂ (Complex.digamma z) := by
  have hG : (starRingEnd ℂ) ∘ Complex.Gamma ∘ (starRingEnd ℂ) = Complex.Gamma := by
    funext w; simp [Complex.Gamma_conj]
  have hd : deriv Complex.Gamma (starRingEnd ℂ z) = starRingEnd ℂ (deriv Complex.Gamma z) := by
    have := congrFun (deriv_conj_conj (f := Complex.Gamma)) (starRingEnd ℂ z)
    rw [hG] at this
    simpa using this
  simp only [Complex.digamma_def, logDeriv_apply, hd, Complex.Gamma_conj, map_div₀]

/-- Euler reflection for `ψ`: `ψ(z) − ψ(1 − z) = −π cot(π z)` on the strip `0 < Re z < 1`. -/
lemma digamma_reflect (z : ℂ) (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    digamma z - digamma (1 - z) = - (π * cos (π * z) / sin (π * z)) := by
  have hz : ∀ m : ℕ, z ≠ -m := fun m h => by
    have := congrArg Complex.re h; simp at this; have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hz' : ∀ m : ℕ, (1 - z) ≠ -m := fun m h => by
    have := congrArg Complex.re h; simp at this; have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hA := (Complex.differentiableAt_Gamma z hz).hasDerivAt
  have hB := (Complex.differentiableAt_Gamma (1 - z) hz').hasDerivAt
  have hd : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by simpa using (hasDerivAt_id z).const_sub 1
  have hC := hB.comp z hd
  have hP := hA.mul hC
  have hsin : sin (π * z) ≠ 0 := by
    intro h
    have := Complex.Gamma_mul_Gamma_one_sub z
    rw [h, div_zero] at this
    exact mul_ne_zero (Complex.Gamma_ne_zero hz) (Complex.Gamma_ne_zero hz') this
  have hS : HasDerivAt (fun w : ℂ => sin (π * w)) (cos (π * z) * π) z := by
    have h1 : HasDerivAt (fun w : ℂ => (π:ℂ) * w) (π * 1) z := (hasDerivAt_id z).const_mul _
    have := (Complex.hasDerivAt_sin (π * z)).comp z h1
    simp only [mul_one] at this
    exact this
  have hR := (hasDerivAt_const z (π:ℂ)).div hS hsin
  have hfun : (fun w : ℂ => Gamma w * Gamma (1 - w)) = fun w => (π:ℂ) / sin (π * w) := by
    funext w; exact Complex.Gamma_mul_Gamma_one_sub w
  have hP' : HasDerivAt (fun w : ℂ => (π:ℂ) / sin (π * w))
      (deriv Gamma z * Gamma (1 - z) + Gamma z * (deriv Gamma (1 - z) * -1)) z := by
    rw [← hfun]; exact hP
  have heq := hP'.unique hR
  have hg1 := Complex.Gamma_ne_zero hz
  have hg2 := Complex.Gamma_ne_zero hz'
  have hprod := Complex.Gamma_mul_Gamma_one_sub z
  simp only [Complex.digamma_def, logDeriv_apply]
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [div_sub_div _ _ hg1 hg2, div_eq_iff (mul_ne_zero hg1 hg2), hprod]
  field_simp
  field_simp at heq
  linear_combination heq

/-- Legendre duplication for `ψ`: `ψ(s) + ψ(s + ½) = 2ψ(2s) − 2 log 2` for `Re s > 0`. -/
lemma digamma_dup (s : ℂ) (hs : 0 < s.re) :
    digamma s + digamma (s + 1/2) = 2 * digamma (2 * s) - 2 * Complex.log 2 := by
  have h1 : ∀ m : ℕ, s ≠ -m := fun m h => by
    have := congrArg Complex.re h; simp at this; have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have h2 : ∀ m : ℕ, s + 1/2 ≠ -m := fun m h => by
    have := congrArg Complex.re h; simp at this; have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have h3 : ∀ m : ℕ, 2 * s ≠ -m := fun m h => by
    have := congrArg Complex.re h; simp at this; have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hA := (Complex.differentiableAt_Gamma s h1).hasDerivAt
  have hB := (Complex.differentiableAt_Gamma (s + 1/2) h2).hasDerivAt
  have hB' : HasDerivAt (fun w : ℂ => Gamma (w + 1/2)) (deriv Gamma (s + 1/2) * 1) s := by
    have hd : HasDerivAt (fun w : ℂ => w + 1/2) 1 s := (hasDerivAt_id s).add_const _
    exact hB.comp s hd
  have hP := hA.mul hB'
  have hC := (Complex.differentiableAt_Gamma (2 * s) h3).hasDerivAt
  have hd2 : HasDerivAt (fun w : ℂ => 2 * w) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2:ℂ)
  have hC' : HasDerivAt (fun w : ℂ => Gamma (2 * w)) (deriv Gamma (2 * s) * 2) s := hC.comp s hd2
  have hE : HasDerivAt (fun w : ℂ => (2:ℂ) ^ (1 - 2 * w)) ((2:ℂ) ^ (1 - 2 * s) * Complex.log 2 * (-2)) s := by
    have hd3 : HasDerivAt (fun w : ℂ => 1 - 2 * w) (-2) s := by
      simpa using hd2.const_sub 1
    have h := (hasDerivAt_id (1 - 2 * s)).const_cpow (c := (2:ℂ)) (Or.inl (by norm_num))
    have h' := h.comp s hd3
    exact h'.congr_deriv (by simp)
  have hR := (hC'.mul hE).mul_const ((Real.sqrt π : ℝ) : ℂ)
  have hfun : (fun w : ℂ => Gamma w * Gamma (w + 1/2))
      = fun w => Gamma (2 * w) * (2:ℂ) ^ (1 - 2 * w) * ((Real.sqrt π : ℝ) : ℂ) := by
    funext w; exact Complex.Gamma_mul_Gamma_add_half w
  have hP' : HasDerivAt (fun w : ℂ => Gamma (2 * w) * (2:ℂ) ^ (1 - 2 * w) * ((Real.sqrt π : ℝ) : ℂ))
      (deriv Gamma s * Gamma (s + 1/2) + Gamma s * (deriv Gamma (s + 1/2) * 1)) s := by
    rw [← hfun]; exact hP
  have heq := hP'.unique hR
  have hg1 := Complex.Gamma_ne_zero h1
  have hg2 := Complex.Gamma_ne_zero h2
  have hg3 := Complex.Gamma_ne_zero h3
  have hprod := Complex.Gamma_mul_Gamma_add_half s
  have hE0 : (2:ℂ) ^ (1 - 2 * s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp
  have hsq : ((Real.sqrt π : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  simp only [Complex.digamma_def, logDeriv_apply]
  generalize Gamma s = Ga at *
  generalize Gamma (s + 1/2) = Gb at *
  generalize Gamma (2 * s) = Gc at *
  generalize deriv Gamma s = a at *
  generalize deriv Gamma (s + 1/2) = b at *
  generalize deriv Gamma (2 * s) = c at *
  generalize (2:ℂ) ^ (1 - 2 * s) = E at *
  generalize ((Real.sqrt π : ℝ) : ℂ) = r at *
  generalize Complex.log 2 = L at *
  field_simp
  linear_combination Gc * heq - (2 * (c - Gc * L)) * hprod

/-- `Re cot(π(¼ + iτ/2)) = 1 / cosh(πτ)`. -/
lemma re_cot_quarter (τ : ℝ) :
    (cos (π * (1/4 + (τ:ℂ)/2 * I)) / sin (π * (1/4 + (τ:ℂ)/2 * I))).re = 1 / Real.cosh (π * τ) := by
  have hw : (π:ℂ) * (1/4 + (τ:ℂ)/2 * I) = ((π/4 : ℝ) : ℂ) + ((π*τ/2 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hw, Complex.cos_add_mul_I, Complex.sin_add_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hc := Real.cosh_pos (π * τ / 2)
  have h3 := Real.cosh_sq_sub_sinh_sq (π * τ / 2)
  have h2 : Real.cosh (π * τ) = Real.cosh (π * τ / 2)^2 + Real.sinh (π * τ / 2)^2 := by
    have := Real.cosh_two_mul (π * τ / 2)
    rw [show 2 * (π * τ / 2) = π * τ by ring] at this
    exact this
  generalize Real.cosh (π * τ / 2) = c at *
  generalize Real.sinh (π * τ / 2) = sh at *
  rw [h2]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : c^2 + sh^2 > 0 := by positivity
  rw [Complex.div_re]
  simp [Complex.normSq_apply]
  have e1 : √2 / 2 * c * (√2 / 2 * c) = c^2 / 2 := by ring_nf; rw [hs2]; ring
  have e2 : √2 / 2 * sh * (√2 / 2 * sh) = sh^2 / 2 := by ring_nf; rw [hs2]; ring
  rw [e1, e2]
  field_simp
  nlinarith [h3]

lemma re_log_two : (Complex.log 2).re = Real.log 2 := by
  rw [Complex.log_re]; simp

/-- **The split.**  `k(τ) = Re ψ(½ + iτ) − log 2π − (π/2) sech (πτ)`. -/
theorem archKernel_split (τ : ℝ) :
    archKernel τ
      = (Complex.digamma (1 / 2 + (τ : ℂ) * I)).re - Real.log (2 * Real.pi)
        - (Real.pi / 2) / Real.cosh (Real.pi * τ) := by
  set s : ℂ := 1 / 4 + (τ : ℂ) / 2 * I with hs
  have hsre : 0 < s.re := by simp [hs]
  have hsre1 : s.re < 1 := by simp [hs]; norm_num
  have hdup := digamma_dup s hsre
  have hrefl := digamma_reflect s hsre hsre1
  have h2s : 2 * s = 1 / 2 + (τ : ℂ) * I := by rw [hs]; ring
  have hconj : 1 - s = starRingEnd ℂ (s + 1 / 2) := by
    rw [hs]
    simp only [map_add, map_mul, map_div₀, map_one, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [hconj, digamma_conj] at hrefl
  rw [h2s] at hdup
  have hd1 := congrArg Complex.re hdup
  have hd2 := congrArg Complex.re hrefl
  have hcot := re_cot_quarter τ
  rw [← hs] at hcot
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero, re_log_two, Complex.neg_re, Complex.conj_re] at hd1 hd2
  have hd2' : (digamma s).re - (digamma (s + 1/2)).re
      = - (Real.pi * (cos (π * s) / sin (π * s)).re) := by
    have : (π:ℂ) * cos (π * s) / sin (π * s) = (π:ℂ) * (cos (π * s) / sin (π * s)) := by ring
    rw [this] at hd2
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hd2
  rw [hcot] at hd2'
  unfold archKernel
  rw [← hs, Real.log_mul (by norm_num) Real.pi_pos.ne']
  have hc : 0 < Real.cosh (Real.pi * τ) := Real.cosh_pos _
  have e : Real.pi * (1 / Real.cosh (Real.pi * τ)) = Real.pi / Real.cosh (Real.pi * τ) := by ring
  rw [e] at hd2'
  have e2 : (Real.pi / 2) / Real.cosh (Real.pi * τ) = (Real.pi / Real.cosh (Real.pi * τ)) / 2 := by ring
  rw [e2]
  linarith

/-- The order-2 elliptic kernel of the (2,3,n) ladder, the `n = 2` case of
`EllipticLimit.ellipticKernel` (same definition, copied). -/
noncomputable def ellipticKernel (n : ℕ) (r : ℝ) : ℝ :=
  (∑ k ∈ Finset.Ioo 0 n, Real.cosh ((Real.pi - 2 * Real.pi * k / n) * r)
      / (2 * n * Real.sin (Real.pi * k / n))) / Real.cosh (Real.pi * r)

theorem ellipticKernel_two (r : ℝ) : ellipticKernel 2 r = 1 / (4 * Real.cosh (Real.pi * r)) := by
  have hI : Finset.Ioo 0 2 = {1} := by decide
  unfold ellipticKernel
  rw [hI, Finset.sum_singleton]
  have : Real.pi - 2 * Real.pi * ((1:ℕ):ℝ) / ((2:ℕ):ℝ) = 0 := by push_cast; ring
  rw [this]
  have h2 : Real.sin (Real.pi * ((1:ℕ):ℝ) / ((2:ℕ):ℝ)) = 1 := by
    rw [show Real.pi * ((1:ℕ):ℝ) / ((2:ℕ):ℝ) = Real.pi / 2 by push_cast; ring]
    exact Real.sin_pi_div_two
  rw [h2]
  simp
  field_simp
  norm_num

/-- **The Weil arch kernel is the `Γ_ℂ`-type kernel minus `2π` times the order-2 elliptic kernel.** -/
theorem archKernel_eq_cont_sub_order_two (τ : ℝ) :
    archKernel τ
      = ((Complex.digamma (1 / 2 + (τ : ℂ) * I)).re - Real.log (2 * Real.pi))
        - 2 * Real.pi * ellipticKernel 2 τ := by
  rw [archKernel_split, ellipticKernel_two]
  have hc : 0 < Real.cosh (Real.pi * τ) := Real.cosh_pos _
  field_simp
  ring

/-- The odd (Γ_ℝ(s+1), i.e. L(χ,s)-type) arch kernel `Re ψ(¾ + iτ/2) − log π`. -/
noncomputable def archKernelOdd (τ : ℝ) : ℝ :=
  (Complex.digamma (3 / 4 + (τ : ℂ) / 2 * Complex.I)).re - Real.log Real.pi

/-- The odd kernel is the same `Γ_ℂ`-type kernel plus (not minus) the order-2 term:
`k_odd(τ) = Re ψ(½ + iτ) − log 2π + (π/2) sech (πτ)`. -/
theorem archKernelOdd_split (τ : ℝ) :
    archKernelOdd τ
      = (Complex.digamma (1 / 2 + (τ : ℂ) * I)).re - Real.log (2 * Real.pi)
        + (Real.pi / 2) / Real.cosh (Real.pi * τ) := by
  set s : ℂ := 1 / 4 + (τ : ℂ) / 2 * I with hs
  have hsre : 0 < s.re := by simp [hs]
  have hsre1 : s.re < 1 := by simp [hs]; norm_num
  have hdup := digamma_dup s hsre
  have hrefl := digamma_reflect s hsre hsre1
  have h2s : 2 * s = 1 / 2 + (τ : ℂ) * I := by rw [hs]; ring
  have h34 : (3 / 4 + (τ : ℂ) / 2 * I) = s + 1 / 2 := by rw [hs]; ring
  have hconj : 1 - s = starRingEnd ℂ (s + 1 / 2) := by
    rw [hs]
    simp only [map_add, map_mul, map_div₀, map_one, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [hconj, digamma_conj] at hrefl
  rw [h2s] at hdup
  have hd1 := congrArg Complex.re hdup
  have hd2 := congrArg Complex.re hrefl
  have hcot := re_cot_quarter τ
  rw [← hs] at hcot
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero, re_log_two, Complex.neg_re, Complex.conj_re] at hd1 hd2
  have hd2' : (digamma s).re - (digamma (s + 1/2)).re
      = - (Real.pi * (cos (π * s) / sin (π * s)).re) := by
    have : (π:ℂ) * cos (π * s) / sin (π * s) = (π:ℂ) * (cos (π * s) / sin (π * s)) := by ring
    rw [this] at hd2
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hd2
  rw [hcot] at hd2'
  unfold archKernelOdd
  rw [h34, ← hs] at *
  rw [Real.log_mul (by norm_num) Real.pi_pos.ne']
  have hc : 0 < Real.cosh (Real.pi * τ) := Real.cosh_pos _
  have e : Real.pi * (1 / Real.cosh (Real.pi * τ)) = Real.pi / Real.cosh (Real.pi * τ) := by ring
  rw [e] at hd2'
  have e2 : (Real.pi / 2) / Real.cosh (Real.pi * τ) = (Real.pi / Real.cosh (Real.pi * τ)) / 2 := by ring
  rw [e2]
  linarith

/-- Even and odd arch kernels differ by exactly the order-2 term: `k_odd − k_even = π sech (πτ)`. -/
theorem archKernelOdd_sub_even (τ : ℝ) :
    archKernelOdd τ - archKernel τ = Real.pi / Real.cosh (Real.pi * τ) := by
  rw [archKernelOdd_split, archKernel_split]
  ring

/-- Their sum is twice the `Γ_ℂ`-type kernel (the Dedekind / `ℤ[i]` Epstein arch kernel): the Fricke
term cancels. -/
theorem archKernel_even_add_odd (τ : ℝ) :
    archKernel τ + archKernelOdd τ
      = 2 * ((Complex.digamma (1 / 2 + (τ : ℂ) * I)).re - Real.log (2 * Real.pi)) := by
  rw [archKernelOdd_split, archKernel_split]
  ring

/-- Consequence: `k` lies strictly below the `Γ_ℂ`-type kernel by at most `π/2`. -/
theorem archKernel_lt_cont (τ : ℝ) :
    archKernel τ < (Complex.digamma (1 / 2 + (τ : ℂ) * I)).re - Real.log (2 * Real.pi) := by
  rw [archKernel_split]
  have hc : 0 < Real.cosh (Real.pi * τ) := Real.cosh_pos _
  have : 0 < (Real.pi / 2) / Real.cosh (Real.pi * τ) := by positivity
  linarith

end AttackThermal

import Mathlib
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Vendor.Oct31.BrandtFixedOdd

/-!
# HornWick (2026-11-03): the horn door rebuilt from Tom's mechanism

Tom: "its not closed geodesics, its the jitterbug and we have ricci flow and shedding of the photon"; "the geodesic moves ...
is the dimensional collapse down to the triangle, also how it builds up"; "if we don't have dimensional collapse or
compactification we get a Gabriel's horn of infinite surface area entropy"; "its ricci flow that is moving this ... going back
and forth, and full involutions".  Intake (not built; checked with lean-lsp only).  Notes, dictionary and status: `NOTES.md`.

Rebuilt on the coordinator's consolidated brief: one door, one parameter `s = t²/d`, four fields (Part 4).
Parts (namespace `RH.Plans.HornWick`):
* **A. Wick limit** (verbatim copy of `attack_thermal/ArchSplit.lean`; intake files are not modules): Weil's archimedean kernel
  `k = k_cont − 2π·(order-2 elliptic kernel)`; sectors `k_(±) = k_cont ∓ (π/2) sech`; the sealed `weilForm` splits as `W = W_cont − Flip`,
  `Flip ≥ 0`.
* **1. Jitterbug**: the order ladder `s = 4cos²(kπ/n)` (general `n`), hyperbolic elements have no finite order.
* **2. Cusp / Wick**: `s → 4`, `s = 4 ⟺ |t| = 2√d`, the photon is hyperbolic, `s = 0` is the flip.
* **3. Photon shedding**: a Brandt level (the data of `FillM8.toLevelData`), only the photon is hyperbolic, odd vectors vanish at shed
  vertices, the Hodge form is negative semidefinite after shedding.
* **4. The door and the open step** `ShedIsWeil`; `rh_of_door` through the sealed hub.
Every declaration is proved from the standard trio; the named Prop `ShedIsWeil` and the hypotheses `Door.shed` are the genuinely open / certificate-supplied inputs.
Every identification of Tom's jitterbug with a Lean object (E8Fold orbits, Dickson's ladder, `(2,3,n)`) is a READING, not proved, unless a
docstring names a theorem.
-/

open scoped Real

namespace RH.Plans.HornWick

/-! ## Part A : the Wick limit (copy of `attack_thermal/ArchSplit.lean`, lines 32-297) -/

namespace Arch

open Complex

/-- `k(τ) = Re ψ(¼ + iτ/2) − log π`, the same definition as the sealed `RH.Thesis.archKernel`. -/
noncomputable def archKernel (τ : ℝ) : ℝ :=
  (Complex.digamma (1 / 4 + (τ : ℂ) / 2 * Complex.I)).re - Real.log Real.pi

/-- It *is* the sealed archimedean kernel (definitional). -/
theorem archKernel_eq_thesis (τ : ℝ) : archKernel τ = RH.Thesis.archKernel τ := rfl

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


end Arch

/-! ### The Wick limit as a statement about the sealed Weil form

Reading (Tom: "the wick rotation and flip is the photon"): the flip at `i` is the order-2 element of every `(2,3,n)`; its
elliptic kernel is `(1/2π)·(π/2) sech(πτ)`.  Weil's archimedean kernel is the cusp-limit (`Γ_ℂ`-type) kernel minus this term
(`Arch.archKernel_eq_cont_sub_order_two`).  The pole of `sech(πτ)` is at `τ = ±i/2`, which is where the pole of `ζ` (the
photon, `γ = ±i/2`, `Re s = 1, 0`) sits (`cosh_pole`).  The even sector (`ζ`, `Γ_ℝ(s)`) subtracts the flip, the odd sector
(`L(χ₋₃)`, `Γ_ℝ(s+1)`) adds it, and the product `ζ·L(χ₋₃)` (the hexagonal / `ℤ[ρ]` zeta) has the flip cancelled. -/

namespace Wick

open MeasureTheory Set Arch

/-- The cusp-limit (`Γ_ℂ`-type) kernel `Re ψ(½ + iτ) − log 2π`: the `n → ∞` limit of the order-`n` corners. -/
noncomputable def contKernel (τ : ℝ) : ℝ := (Complex.digamma (1 / 2 + (τ : ℂ) * Complex.I)).re - Real.log (2 * π)

/-- The flip kernel `(π/2) sech(πτ) = 2π · ellipticKernel 2 τ`: the order-2 elliptic term at `i`. -/
noncomputable def flipKernel (τ : ℝ) : ℝ := (π / 2) / Real.cosh (π * τ)

theorem flipKernel_eq_ell2 (τ : ℝ) : flipKernel τ = 2 * π * ellipticKernel 2 τ := by
  rw [ellipticKernel_two]
  have hc : 0 < Real.cosh (π * τ) := Real.cosh_pos _
  unfold flipKernel
  field_simp
  norm_num

theorem flipKernel_pos (τ : ℝ) : 0 < flipKernel τ := by
  unfold flipKernel
  have : 0 < Real.cosh (π * τ) := Real.cosh_pos _
  positivity

/-- **The pole of the flip kernel is at `τ = i/2`, the photon's place**: `cosh(π · i/2) = cos(π/2) = 0`. -/
theorem cosh_pole : Complex.cosh ((π : ℂ) * (Complex.I / 2)) = 0 := by
  rw [show (π : ℂ) * (Complex.I / 2) = ((π / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.cosh_mul_I]
  rw [← Complex.ofReal_cos, Real.cos_pi_div_two]; simp

/-- The sector kernel: `ε = +1` the even sector (`ζ`), `ε = −1` the odd sector (`L(χ₋₃)`). -/
noncomputable def sectorKernel (ε : ℝ) (τ : ℝ) : ℝ := contKernel τ - ε * flipKernel τ

theorem sector_even (τ : ℝ) : sectorKernel 1 τ = archKernel τ := by
  rw [archKernel_split]; unfold sectorKernel contKernel flipKernel; ring

theorem sector_odd (τ : ℝ) : sectorKernel (-1) τ = archKernelOdd τ := by
  rw [archKernelOdd_split]; unfold sectorKernel contKernel flipKernel; ring

/-- **The flip cancels in `ζ · L(χ₋₃)`**: even + odd = twice the cusp-limit kernel (the Dedekind / `ℤ[ρ]` arch kernel). -/
theorem sector_cancel (τ : ℝ) : sectorKernel 1 τ + sectorKernel (-1) τ = 2 * contKernel τ := by
  unfold sectorKernel; ring

/-- **The flip is the whole difference between the two sectors**: `k_odd − k_even = 2 · flip`. -/
theorem sector_diff (τ : ℝ) : sectorKernel (-1) τ - sectorKernel 1 τ = 2 * flipKernel τ := by
  unfold sectorKernel; ring

/-- Weil's quadratic form splits as the cusp-limit form minus the flip form (integrability of the two pieces assumed). -/
theorem weilForm_wick (x : ℝ) (g : ℝ → ℝ)
    (hc : IntegrableOn (fun τ => RH.Thesis.cosTransform g τ ^ 2 * contKernel τ) (Ioi 0))
    (hf : IntegrableOn (fun τ => RH.Thesis.cosTransform g τ ^ 2 * flipKernel τ) (Ioi 0)) :
    RH.Thesis.weilForm x g
      = (2 * RH.Thesis.poleMoment g ^ 2 + (1 / π) * (∫ τ in Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * contKernel τ)
          - 2 * RH.Thesis.primeComb x g)
        - (1 / π) * (∫ τ in Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * flipKernel τ) := by
  unfold RH.Thesis.weilForm
  have h : ∀ τ : ℝ, RH.Thesis.cosTransform g τ ^ 2 * RH.Thesis.archKernel τ
      = RH.Thesis.cosTransform g τ ^ 2 * contKernel τ - RH.Thesis.cosTransform g τ ^ 2 * flipKernel τ := by
    intro τ
    rw [← archKernel_eq_thesis, archKernel_split]
    unfold contKernel flipKernel; ring
  simp_rw [h]
  rw [integral_sub hc hf]
  ring

/-- The flip form `(1/π) ∫₀^∞ ĝ² · flip` is positive semidefinite. -/
theorem flipForm_nonneg (g : ℝ → ℝ) :
    0 ≤ (1 / π) * ∫ τ in Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * flipKernel τ := by
  refine mul_nonneg (by positivity) ?_
  exact setIntegral_nonneg measurableSet_Ioi fun τ _ => mul_nonneg (sq_nonneg _) (flipKernel_pos τ).le

/-- **The Weil form lies below the cusp-limit form**: positivity of `W` is strictly stronger than positivity of the
flip-free (cone-limit) form.  The flip is a positive form entering with a minus sign. -/
theorem weilForm_le_cont (x : ℝ) (g : ℝ → ℝ)
    (hc : IntegrableOn (fun τ => RH.Thesis.cosTransform g τ ^ 2 * contKernel τ) (Ioi 0))
    (hf : IntegrableOn (fun τ => RH.Thesis.cosTransform g τ ^ 2 * flipKernel τ) (Ioi 0)) :
    RH.Thesis.weilForm x g
      ≤ 2 * RH.Thesis.poleMoment g ^ 2 + (1 / π) * (∫ τ in Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * contKernel τ)
          - 2 * RH.Thesis.primeComb x g := by
  rw [weilForm_wick x g hc hf]
  linarith [flipForm_nonneg g]

end Wick

/-! ## Part 1 : JITTERBUG — the order ladder, one parameter `s = t²/d`

Every element `x` with `x² = t x − d` (a Frobenius, a Hecke operator at `ℓ = d`, a rotation of a Coxeter plane, a quaternion unit)
has the powers `x^(n+1) = a_{n+1} x − d a_n` with the Chebyshev-type sequence `a` (`chebA`).  A non-scalar `x` has projective order
`n` iff `a_n = 0`.  The normalised trace square `s = t²/d` is then `4 cos²(kπ/n)` (`order_ladder`), and conversely
(`chebA_zero_of_angle`).  `s < 4` is the closed elliptic ladder, `s = 4` the parabolic (cusp) edge, `s > 4` hyperbolic: such an
element has no finite projective order (`hyperbolic_not_torsion`).

**READING, NOT PROVED** (every identification below is a reading; no theorem connects it to a Lean object unless the docstring names one):
the jitterbug's stages (tetra, octa/cubocta, icosa: orders 3, 4, 5) as the rungs `s = 1, 2, φ^{±2}`; the E8 Coxeter fold
(`E8Fold.cox_split`, `c5_sum`, `c10_sum`, `c15_neg`, `goldE8_golden`, intake) as the elements with `(t, d) = (1,1), (−1,1), (−2,1)`
and `t² + t − 1 = 0` (`quad_of_inverse`, `golden_s` prove the ring identities that those intake relations feed); the `(2,3,n)` triangle
group's corner of order `n` as the element of projective order `n`.  What *is* proved here is the algebra of the ladder. -/

namespace Ladder

section Alg

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- `a_0 = 0, a_1 = 1, a_{n+2} = t a_{n+1} − d a_n`. -/
def chebA (t d : K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | (n + 2) => t * chebA t d (n + 1) - d * chebA t d n

/-- **Powers of a quadratic element**: `x^(n+1) = a_{n+1} x − d a_n`. -/
theorem pow_succ_eq {x : A} {t d : K} (h : x * x = t • x - d • (1 : A)) (n : ℕ) :
    x ^ (n + 1) = chebA t d (n + 1) • x - (d * chebA t d n) • (1 : A) := by
  induction n with
  | zero => simp [chebA]
  | succ n ih =>
    have e : x ^ (n + 1 + 1) = x ^ (n + 1) * x := pow_succ x (n + 1)
    rw [e, ih, sub_mul, smul_mul_assoc, smul_mul_assoc, h, one_mul, smul_sub]
    simp only [chebA]
    module

/-- `x` is not a scalar. -/
def NonScalar (x : A) : Prop := ∀ r : K, x ≠ r • (1 : A)

/-- **A non-scalar element whose `(n+1)`-st power is scalar has `a_{n+1} = 0`.** -/
theorem chebA_zero_of_pow_scalar {x : A} {t d : K} (h : x * x = t • x - d • (1 : A)) (hx : NonScalar (K := K) x)
    {n : ℕ} {c : K} (hc : x ^ (n + 1) = c • (1 : A)) : chebA t d (n + 1) = 0 := by
  by_contra hne
  rw [pow_succ_eq h] at hc
  apply hx ((chebA t d (n + 1))⁻¹ * (c + d * chebA t d n))
  have : chebA t d (n + 1) • x = (c + d * chebA t d n) • (1 : A) := by
    have h2 : chebA t d (n + 1) • x = (chebA t d (n + 1) • x - (d * chebA t d n) • (1 : A)) + (d * chebA t d n) • (1 : A) := by
      abel
    rw [h2, hc]; module
  calc x = (chebA t d (n + 1))⁻¹ • (chebA t d (n + 1) • x) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = ((chebA t d (n + 1))⁻¹ * (c + d * chebA t d n)) • (1 : A) := by rw [this, smul_smul]

end Alg

section Rungs

variable {K : Type*} [Field K]

theorem chebA_two (t d : K) : chebA t d 2 = t := by simp [chebA]
theorem chebA_three (t d : K) : chebA t d 3 = t ^ 2 - d := by simp [chebA]; ring
theorem chebA_four (t d : K) : chebA t d 4 = t * (t ^ 2 - 2 * d) := by simp [chebA]; ring
theorem chebA_five (t d : K) : chebA t d 5 = t ^ 4 - 3 * d * t ^ 2 + d ^ 2 := by simp [chebA]; ring
theorem chebA_six (t d : K) : chebA t d 6 = t * (t ^ 2 - d) * (t ^ 2 - 3 * d) := by simp [chebA]; ring

/-- The rungs in the normalised parameter `s = t²/d` (`d ≠ 0`): order 2 `s = 0`, order 3 `s = 1`, order 4 `s = 0` or `2`,
order 5 `s² − 3s + 1 = 0`, order 6 `s ∈ {0, 1, 3}`. -/
theorem rung_two (t d : K) (hd : d ≠ 0) : chebA t d 2 = 0 ↔ t ^ 2 / d = 0 := by
  rw [chebA_two]; constructor
  · intro h; rw [h]; simp
  · intro h; have := (div_eq_zero_iff.mp h).resolve_right hd; exact pow_eq_zero_iff (two_ne_zero) |>.mp this
theorem rung_three (t d : K) (hd : d ≠ 0) : chebA t d 3 = d * (t ^ 2 / d - 1) := by
  rw [chebA_three]; field_simp
theorem rung_four (t d : K) (hd : d ≠ 0) : chebA t d 4 = t * d * (t ^ 2 / d - 2) := by
  rw [chebA_four]; field_simp
theorem rung_five (t d : K) (hd : d ≠ 0) :
    chebA t d 5 = d ^ 2 * ((t ^ 2 / d) ^ 2 - 3 * (t ^ 2 / d) + 1) := by
  rw [chebA_five]; field_simp
theorem rung_six (t d : K) (hd : d ≠ 0) :
    chebA t d 6 = t * d ^ 2 * ((t ^ 2 / d - 1) * (t ^ 2 / d - 3)) := by
  rw [chebA_six]; field_simp

end Rungs

/-- **Order 5 is the golden rung**: `s² − 3s + 1 = (s − φ²)(s − φ⁻²)`, `φ⁻² = ψ²` (`ψ` the Galois conjugate). -/
theorem golden_factor (s : ℝ) : s ^ 2 - 3 * s + 1 = (s - Real.goldenRatio ^ 2) * (s - Real.goldenConj ^ 2) := by
  have h1 : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h2 : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
  have h3 : Real.goldenRatio * Real.goldenConj = -1 := Real.goldenRatio_mul_goldenConj
  have h4 : Real.goldenRatio + Real.goldenConj = 1 := Real.goldenRatio_add_goldenConj
  have e1 : Real.goldenRatio ^ 2 + Real.goldenConj ^ 2 = 3 := by rw [h1, h2]; linarith
  have e2 : Real.goldenRatio ^ 2 * Real.goldenConj ^ 2 = 1 := by rw [← mul_pow, h3]; norm_num
  linear_combination s * e1 - e2

section Angle

open Real

/-- **Closed form**: with `d = r²`, `t = 2 r cos θ`: `sin θ · a_n · r = r^n sin(nθ)`. -/
theorem chebA_closed {t d r θ : ℝ} (hd : d = r ^ 2) (ht : t = 2 * r * Real.cos θ) (n : ℕ) :
    Real.sin θ * chebA t d n * r = r ^ n * Real.sin (n * θ) := by
  have key : ∀ n : ℕ, (Real.sin θ * chebA t d n * r = r ^ n * Real.sin (n * θ)) ∧
      (Real.sin θ * chebA t d (n + 1) * r = r ^ (n + 1) * Real.sin ((n + 1 : ℕ) * θ)) := by
    intro n
    induction n with
    | zero => constructor <;> simp [chebA] <;> ring
    | succ n ih =>
      refine ⟨by simpa using ih.2, ?_⟩
      obtain ⟨h0, h1⟩ := ih
      have e : chebA t d (n + 1 + 1) = t * chebA t d (n + 1) - d * chebA t d n := rfl
      have s2 : Real.sin (((n + 1 + 1 : ℕ) : ℝ) * θ)
          = Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ + Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
        rw [← Real.sin_add]; congr 1; push_cast; ring
      have s0 : Real.sin ((n : ℝ) * θ)
          = Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ - Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
        rw [← Real.sin_sub]; congr 1; push_cast; ring
      rw [s0] at h0
      rw [s2, e]
      have : Real.sin θ * (t * chebA t d (n + 1) - d * chebA t d n) * r
          = t * (Real.sin θ * chebA t d (n + 1) * r) - d * (Real.sin θ * chebA t d n * r) := by ring
      rw [this, h1, h0, ht, hd]
      ring
  exact (key n).1

/-- For `0 < θ < π` and `r > 0`: `a_n = 0 ⟺ sin(nθ) = 0 ⟺ θ = kπ/n` (`k` an integer). -/
theorem chebA_eq_zero_iff {t d r θ : ℝ} (hr : 0 < r) (hd : d = r ^ 2) (ht : t = 2 * r * Real.cos θ)
    (h0 : 0 < θ) (h1 : θ < π) (n : ℕ) :
    chebA t d n = 0 ↔ ∃ k : ℤ, (k : ℝ) * π = n * θ := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hc := chebA_closed hd ht n
  have hrn : 0 < r ^ n := pow_pos hr n
  rw [← Real.sin_eq_zero_iff]
  constructor
  · intro h
    rw [h] at hc
    have h2 : r ^ n * Real.sin (n * θ) = 0 := by rw [← hc]; ring
    exact (mul_eq_zero.mp h2).resolve_left hrn.ne'
  · intro h
    rw [h, mul_zero] at hc
    have : Real.sin θ * chebA t d n * r = 0 := hc
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hs.ne'
      · exact h
    · exact absurd h hr.ne'

/-- **The ladder (projective order `n` ⇒ `s = 4 cos²(kπ/n)`).** For `d > 0`, `t² < 4d` and `a_n = 0` (`n ≥ 1`): there is an integer
`0 < k < n` with `t²/d = 4 cos²(kπ/n)`. -/
theorem order_ladder {t d : ℝ} (hd : 0 < d) (ht : t ^ 2 < 4 * d) {n : ℕ} (hn : 1 ≤ n) (h : chebA t d n = 0) :
    ∃ k : ℤ, 0 < k ∧ k < n ∧ t ^ 2 / d = 4 * Real.cos ((k : ℝ) * π / n) ^ 2 := by
  set r := Real.sqrt d with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hd
  have hdr : d = r ^ 2 := (Real.sq_sqrt hd.le).symm
  have hx : |t / (2 * r)| < 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * r), div_lt_one (by positivity)]
    apply abs_lt_of_sq_lt_sq _ (by positivity)
    rw [mul_pow, ← hdr]; nlinarith
  set θ := Real.arccos (t / (2 * r)) with hθ
  have hθ0 : 0 < θ := Real.arccos_pos.mpr (abs_lt.mp hx).2
  have hθ1 : θ < π := Real.arccos_lt_pi.mpr (abs_lt.mp hx).1
  have hcos : Real.cos θ = t / (2 * r) := Real.cos_arccos (abs_lt.mp hx).1.le (abs_lt.mp hx).2.le
  have htθ : t = 2 * r * Real.cos θ := by rw [hcos]; field_simp
  obtain ⟨k, hk⟩ := (chebA_eq_zero_iff hr0 hdr htθ hθ0 hθ1 n).mp h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hθk : θ = k * π / n := by field_simp; linarith
  refine ⟨k, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < k * π := by rw [hk]; positivity
    have hk0 : (0 : ℝ) < k := by
      by_contra hneg; have hneg := not_lt.mp hneg; nlinarith [Real.pi_pos]
    exact_mod_cast hk0
  · have : (k : ℝ) * π < n * π := by rw [hk]; nlinarith
    have : (k : ℝ) < n := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  · rw [← hθk, htθ]; field_simp; rw [hdr]; ring

/-- **Converse**: `t = 2√d cos(kπ/n)`, `0 < k < n`, gives `a_n = 0`, i.e. an element of projective order dividing `n`. -/
theorem chebA_zero_of_angle {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) {k : ℤ} (hk0 : 0 < k) (hkn : k < n) :
    chebA (2 * Real.sqrt d * Real.cos ((k : ℝ) * π / n)) d n = 0 := by
  have hr0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hdr : d = Real.sqrt d ^ 2 := (Real.sq_sqrt hd.le).symm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  have hθ0 : 0 < (k : ℝ) * π / n := by positivity
  have hθ1 : (k : ℝ) * π / n < π := by
    rw [div_lt_iff₀ hn']; nlinarith [Real.pi_pos]
  rw [chebA_eq_zero_iff hr0 hdr rfl hθ0 hθ1 n]
  exact ⟨k, by field_simp⟩

/-- **Hyperbolic and parabolic elements are outside the ladder**: for `d > 0` and `t ≥ 2√d` (`s ≥ 4`, `t > 0`), no `a_{n+1}` vanishes,
so a non-scalar `x` with `x² = tx − d` has no scalar power (infinite projective order). -/
theorem hyperbolic_not_torsion {t d : ℝ} (hd : 0 < d) (ht : 2 * Real.sqrt d ≤ t) (n : ℕ) :
    chebA t d (n + 1) ≠ 0 := by
  have hr0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hdr : d = Real.sqrt d ^ 2 := (Real.sq_sqrt hd.le).symm
  set r := Real.sqrt d
  have key : ∀ n : ℕ, r ^ n ≤ chebA t d (n + 1) ∧ r * chebA t d (n + 1) ≤ chebA t d (n + 2) := by
    intro n
    induction n with
    | zero => simp [chebA]; linarith
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have hpos : 0 < chebA t d (n + 2) := lt_of_lt_of_le (pow_pos hr0 (n + 1)) (by
        calc r ^ (n + 1) = r * r ^ n := by ring
          _ ≤ r * chebA t d (n + 1) := by gcongr
          _ ≤ _ := h2)
      refine ⟨?_, ?_⟩
      · calc r ^ (n + 1) = r * r ^ n := by ring
          _ ≤ r * chebA t d (n + 1) := by gcongr
          _ ≤ _ := h2
      · have e : chebA t d (n + 3) = t * chebA t d (n + 2) - d * chebA t d (n + 1) := rfl
        rw [show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl, e]
        have h3 : d * chebA t d (n + 1) = r * (r * chebA t d (n + 1)) := by rw [hdr]; ring
        nlinarith [mul_nonneg (sub_nonneg.mpr ht) hpos.le, mul_nonneg hr0.le (sub_nonneg.mpr h2)]
  exact (lt_of_lt_of_le (pow_pos hr0 n) (key n).1).ne'

end Angle

section InverseForm

/-- **An element and its inverse with sum `t`** satisfy `x² = t x − 1`: the quadratic relation the E8 Coxeter powers feed
(`E8Fold.c5_sum`: `C⁵ + C²⁵ = 1`, `c10_sum`: `C¹⁰ + C²⁰ = −1`, `c15_neg`: `C¹⁵ = −1`; `d = 1`). -/
theorem quad_of_inverse {A : Type*} [Ring A] {y z : A} (hzy : z * y = 1) {t : ℤ}
    (hs : y + z = (t : A)) : y * y = (t : ℤ) • y - (1 : ℤ) • (1 : A) := by
  have h : (y + z) * y = y * y + 1 := by rw [add_mul, hzy]
  rw [hs] at h
  rw [zsmul_eq_mul, one_zsmul, h]
  abel

/-- Golden relation: `G² + G − 1 = 0` (`E8Fold.goldE8_golden`) forces `s = G²` to satisfy `s² − 3s + 1 = 0`, the order-5 rung. -/
theorem golden_s {R : Type*} [CommRing R] {G : R} (h : G ^ 2 + G - 1 = 0) : (G ^ 2) ^ 2 - 3 * G ^ 2 + 1 = 0 := by
  linear_combination (G ^ 2 - G - 1) * h

end InverseForm

end Ladder

/-! ## Part 2 : CUSP / WICK — `s → 4` and the edge `|t| = 2√d`

The rung of projective order `n` is `s = 4 cos²(π/n)` (`ladderS`).  Order 2 is `s = 0`: the flip at `i`.  `s → 4` as `n → ∞`
(`ladderS_tendsto`): the cusp, the parabolic element.  `s = 4 ⟺ |t| = 2√d`: with `d = ℓ`, `t = λ` a Hecke eigenvalue, that is the
Ramanujan / Ihara edge `|λ| ≤ 2√ℓ`.  The photon `λ = ℓ + 1` has `s = (ℓ+1)²/ℓ > 4`: hyperbolic, outside the ladder
(`photon_outside_ladder`).

**READING, NOT PROVED**: that the `n`-th rung is the corner of order `n` of the `(2,3,n)` triangle, and that the order-2 rung is the
flip at `i`.  What is proved: `archKernel_eq_cont_sub_order_two` (Part A) says the *order-2 elliptic kernel* is the term separating Weil's
kernel from the cusp-limit kernel, and `ladderS 2 = 0`; no theorem identifies the two beyond their both being "the order-2 point". -/

namespace Cusp

open Filter Topology

/-- The normalised trace square of a rung of projective order `n`: `s = 4 cos²(π/n)`. -/
noncomputable def ladderS (n : ℕ) : ℝ := 4 * Real.cos (π / n) ^ 2

theorem ladderS_two : ladderS 2 = 0 := by
  unfold ladderS; push_cast; rw [Real.cos_pi_div_two]; norm_num
theorem ladderS_three : ladderS 3 = 1 := by
  unfold ladderS; push_cast; rw [Real.cos_pi_div_three]; norm_num
theorem ladderS_four : ladderS 4 = 2 := by
  unfold ladderS; push_cast; rw [Real.cos_pi_div_four]
  have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [this]
theorem ladderS_five : ladderS 5 = Real.goldenRatio ^ 2 := by
  unfold ladderS; push_cast; rw [Real.cos_pi_div_five, Real.goldenRatio_sq]
  unfold Real.goldenRatio
  have : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [this]
theorem ladderS_six : ladderS 6 = 3 := by
  unfold ladderS; push_cast; rw [Real.cos_pi_div_six]
  have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [this]

/-- Every rung of order `n ≥ 2` is strictly elliptic: `s < 4`. -/
theorem ladderS_lt_four {n : ℕ} (hn : 2 ≤ n) : ladderS n < 4 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < π / n := by positivity
  have h1 : π / n < π := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have := Real.sin_pos_of_pos_of_lt_pi h0 h1
  unfold ladderS
  nlinarith [Real.sin_sq_add_cos_sq (π / n)]

/-- **The cusp**: `s → 4` as `n → ∞`. -/
theorem ladderS_tendsto : Tendsto ladderS atTop (𝓝 4) := by
  have h0 : Tendsto (fun n : ℕ => π / (n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat π
  have h1 := ((Real.continuous_cos.tendsto 0).comp h0)
  have h2 := (h1.pow 2).const_mul 4
  have e : ladderS = fun n : ℕ => 4 * Real.cos (π / (n : ℝ)) ^ 2 := rfl
  rw [e]
  simpa using h2

/-- **The edge**: `s = 4 ⟺ |t| = 2√d`; strictly below ⟺ `|t| < 2√d`; strictly above ⟺ `|t| > 2√d`. -/
theorem edge_iff {t d : ℝ} (hd : 0 < d) : t ^ 2 / d = 4 ↔ |t| = 2 * Real.sqrt d := by
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  rw [div_eq_iff hd.ne']
  constructor
  · intro h
    have : |t| ^ 2 = (2 * Real.sqrt d) ^ 2 := by rw [sq_abs, mul_pow, hs]; linarith
    exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp this
  · intro h
    have : t ^ 2 = (2 * Real.sqrt d) ^ 2 := by rw [← sq_abs, h]
    rw [this, mul_pow, hs]; ring

theorem lt_edge_iff {t d : ℝ} (hd : 0 < d) : t ^ 2 / d < 4 ↔ |t| < 2 * Real.sqrt d := by
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  rw [div_lt_iff₀ hd]
  constructor
  · intro h
    have : |t| ^ 2 < (2 * Real.sqrt d) ^ 2 := by rw [sq_abs, mul_pow, hs]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  · intro h
    have : |t| ^ 2 < (2 * Real.sqrt d) ^ 2 := pow_lt_pow_left₀ h (abs_nonneg _) (by norm_num)
    rw [sq_abs, mul_pow, hs] at this; linarith

/-- **The photon is hyperbolic**: `λ = ℓ + 1` has `s = (ℓ+1)²/ℓ > 4` (`ℓ > 0`, `ℓ ≠ 1`). -/
theorem photon_hyperbolic {ℓ : ℝ} (hℓ : 0 < ℓ) (h1 : ℓ ≠ 1) : 4 < (ℓ + 1) ^ 2 / ℓ := by
  rw [lt_div_iff₀ hℓ]
  have : 0 < (ℓ - 1) ^ 2 := by positivity
  nlinarith

/-- **The photon is outside the ladder**: for `ℓ > 0`, `Frob² = (ℓ+1) Frob − ℓ` has no scalar power (`a_{n+1}(ℓ+1, ℓ) ≠ 0`). -/
theorem photon_outside_ladder {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) : Ladder.chebA (ℓ + 1) ℓ (n + 1) ≠ 0 := by
  apply Ladder.hyperbolic_not_torsion hℓ _ n
  have hs : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt hℓ.le
  nlinarith [sq_nonneg (Real.sqrt ℓ - 1)]

end Cusp

/-! ## Part 3 : PHOTON SHEDDING — Ricci flow on a Brandt level

A level (the data of `FillM8.BrandtCert.toLevelData` at `ℓ = 2`, and of the sealed `RH.BrandtTower`): masses `m > 0`, a nonnegative
mass-self-adjoint matrix `B` (the Hecke operator `T_ℓ`) with constant row sum `ℓ + 1` (the photon `(ℓ+1)`), and the Fricke / Frobenius
involution `fr` (the flip) preserving `m` and `B`.  The Ricci flow of the record sheds exactly the `fr`-fixed vertices (`ricci_flip`,
`flip_pendants`: all class-number-one CM points `j = 0, 1728, −3375, 287496`); that is a receipt, not a theorem here.

Proved here, for any such data (hence for each of the 58 levels `FillM8.tower_levels`, whose `BrandtFacts` are exactly these
hypotheses): the photon is the only eigenvalue that can be hyperbolic (`only_photon_hyperbolic`, given Ramanujan); `fr`-odd vectors are
photon-free and vanish at shed vertices; the Hodge form has one positive direction (the photon) and is negative semidefinite on the shed
complement, with no Ramanujan needed (`hodgeQ_shed_nonpos`). -/

namespace Shed

open Matrix

structure Level where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  ℓ : ℕ
  ℓ_ge : 2 ≤ ℓ
  m : ι → ℝ
  B : Matrix ι ι ℝ
  m_pos : ∀ i, 0 < m i
  B_nonneg : ∀ i j, 0 ≤ B i j
  row_sum : ∀ i, ∑ j, B i j = (ℓ : ℝ) + 1
  selfAdj : ∀ i j, m i * B i j = m j * B j i
  fr : ι → ι
  fr_invol : Function.Involutive fr
  m_fr : ∀ i, m (fr i) = m i
  B_fr : ∀ i j, B (fr i) (fr j) = B i j

attribute [instance] Level.fin Level.dec

namespace Level

variable (L : Level)

/-- The photon eigenvalue `ℓ + 1`. -/
def μ : ℝ := (L.ℓ : ℝ) + 1

/-- The all-ones vector is the photon: `B · 1 = (ℓ+1) · 1`. -/
theorem photon_eigen : L.B *ᵥ (fun _ => (1 : ℝ)) = L.μ • (fun _ => (1 : ℝ)) := by
  ext i; simp [mulVec, dotProduct, L.row_sum i, μ]

/-- Mass-weighted sums are carried by the photon eigenvalue: `Σ m_i (B v)_i = (ℓ+1) Σ m_j v_j`. -/
theorem m_dot_B (v : L.ι → ℝ) : L.m ⬝ᵥ (L.B *ᵥ v) = L.μ * (L.m ⬝ᵥ v) := by
  have this : ∀ j, ∑ i, L.m i * (L.B i j * v j) = L.m j * v j * L.μ := by
    intro j
    have h1 : ∀ i, L.m i * (L.B i j * v j) = L.m j * v j * L.B j i := fun i => by
      rw [← mul_assoc, L.selfAdj i j]; ring
    simp only [h1, ← Finset.mul_sum, L.row_sum j]; unfold μ; ring
  calc L.m ⬝ᵥ (L.B *ᵥ v) = ∑ i, ∑ j, L.m i * (L.B i j * v j) := by
        simp [dotProduct, mulVec, Finset.mul_sum]
    _ = ∑ j, ∑ i, L.m i * (L.B i j * v j) := Finset.sum_comm
    _ = ∑ j, L.m j * v j * L.μ := Finset.sum_congr rfl fun j _ => this j
    _ = L.μ * (L.m ⬝ᵥ v) := by
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

/-- An eigenvector of `B` whose eigenvalue is not the photon's is photon-free (`m ⬝ v = 0`). -/
theorem perp_of_eigen {v : L.ι → ℝ} {lam : ℝ} (hv : L.B *ᵥ v = lam • v) (hne : lam ≠ L.μ) : L.m ⬝ᵥ v = 0 := by
  have h := L.m_dot_B v
  rw [hv, dotProduct_smul, smul_eq_mul] at h
  have : (lam - L.μ) * (L.m ⬝ᵥ v) = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

/-- **Ramanujan = the photon-shed ladder**: every photon-free eigenvector has `s = λ²/ℓ ≤ 4` (`λ² ≤ 4ℓ`).  For the 58 levels at
`ℓ = 2` this is `FillM8.ramanujan_sq` (`λ² ≤ 8`, `ram<q>` certificates; `tower_levels`), a kernel-checked certificate. -/
def PhotonShedLadder : Prop :=
  ∀ (v : L.ι → ℝ) (lam : ℝ), v ≠ 0 → L.m ⬝ᵥ v = 0 → L.B *ᵥ v = lam • v → lam ^ 2 ≤ 4 * (L.ℓ : ℝ)

/-- **Only the photon is hyperbolic**: given the shed ladder, every eigenvalue is the photon `ℓ + 1` (with `s > 4`) or lies on the
closed ladder `s ≤ 4`. -/
theorem only_photon_hyperbolic (hR : L.PhotonShedLadder) {v : L.ι → ℝ} {lam : ℝ} (hv0 : v ≠ 0)
    (hv : L.B *ᵥ v = lam • v) : lam = L.μ ∨ lam ^ 2 / (L.ℓ : ℝ) ≤ 4 := by
  by_cases h : lam = L.μ
  · exact Or.inl h
  · right
    have hℓ : (0 : ℝ) < L.ℓ := by have := L.ℓ_ge; exact_mod_cast (by omega : 0 < L.ℓ)
    rw [div_le_iff₀ hℓ]
    linarith [hR v lam hv0 (L.perp_of_eigen hv h) hv]

/-- The photon has `s > 4`. -/
theorem photon_s_gt_four : 4 < L.μ ^ 2 / (L.ℓ : ℝ) := by
  have h2 : (2 : ℝ) ≤ L.ℓ := by exact_mod_cast L.ℓ_ge
  exact Cusp.photon_hyperbolic (by linarith) (by intro h; linarith)

/-! ### The flip: odd vectors, shed vertices -/

/-- The flip fixes the photon (masses are `fr`-invariant). -/
theorem photon_fr_even (i : L.ι) : L.m (L.fr i) = L.m i := L.m_fr i

/-- **No odd vector at a shed (flip-fixed) vertex.** -/
theorem odd_vanishes_at_shed {u : L.ι → ℝ} (hu : ∀ i, u (L.fr i) = -u i) {i : L.ι} (hi : L.fr i = i) : u i = 0 := by
  have := hu i
  rw [hi] at this
  linarith

/-- **Odd vectors are photon-free**: `m ⬝ u = 0` for `u ∘ fr = −u` (the photon is `fr`-even). -/
theorem odd_perp_photon {u : L.ι → ℝ} (hu : ∀ i, u (L.fr i) = -u i) : L.m ⬝ᵥ u = 0 := by
  have e : ∑ i, L.m (L.fr i) * u (L.fr i) = ∑ i, L.m i * u i :=
    Equiv.sum_comp (L.fr_invol.toPerm) (fun i => L.m i * u i)
  simp only [L.m_fr, hu] at e
  simp only [dotProduct]
  have : ∑ i, L.m i * -u i = -∑ i, L.m i * u i := by simp
  linarith

/-! ### The Hodge form of a level, and what shedding the photon does to it -/

/-- The Laplacian quadratic form `D · Lap D`, `Lap = (μ − B) diag(1/m)`. -/
noncomputable def lapQuad (D : L.ι → ℝ) : ℝ :=
  ∑ i, (L.μ * D i ^ 2 / L.m i - ∑ j, L.B i j * D i * D j / L.m j)

/-- **Perron–Frobenius, no Ramanujan** (`FillM8.lap_quad`): `2 D·Lap D = Σ B_ij (D_i m_j − D_j m_i)² / (m_i m_j²)`. -/
theorem lapQuad_pairs (D : L.ι → ℝ) :
    2 * L.lapQuad D = ∑ i, ∑ j, L.B i j * (D i * L.m j - D j * L.m i) ^ 2 / (L.m i * L.m j ^ 2) := by
  have key : ∀ i j, L.B i j * (D i * L.m j - D j * L.m i) ^ 2 / (L.m i * L.m j ^ 2)
      = L.B i j * D i ^ 2 / L.m i - 2 * (L.B i j * D i * D j / L.m j) + L.B j i * D j ^ 2 / L.m j := by
    intro i j
    have hi := (L.m_pos i).ne'
    have hj := (L.m_pos j).ne'
    have h := L.selfAdj i j
    field_simp
    linear_combination (D j ^ 2 * L.m i) * h
  unfold lapQuad
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have e1 : ∑ i, ∑ j, L.B i j * D i ^ 2 / L.m i = ∑ i, L.μ * D i ^ 2 / L.m i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul, L.row_sum i]; rfl
  have e2 : ∑ i, ∑ j, L.B j i * D j ^ 2 / L.m j = ∑ i, L.μ * D i ^ 2 / L.m i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul, L.row_sum j]; rfl
  rw [e1, e2]
  ring

theorem lapQuad_nonneg (D : L.ι → ℝ) : 0 ≤ L.lapQuad D := by
  have h := L.lapQuad_pairs D
  have : 0 ≤ ∑ i, ∑ j, L.B i j * (D i * L.m j - D j * L.m i) ^ 2 / (L.m i * L.m j ^ 2) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      div_nonneg (mul_nonneg (L.B_nonneg i j) (sq_nonneg _)) (mul_nonneg (L.m_pos i).le (sq_nonneg _))
  linarith

/-- The photon `m` is in the kernel of the Laplacian form. -/
theorem lapQuad_photon : L.lapQuad L.m = 0 := by
  unfold lapQuad
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := (L.m_pos i).ne'
  have : ∑ j, L.B i j * L.m i * L.m j / L.m j = L.m i * ((L.ℓ : ℝ) + 1) := by
    have : ∀ j, L.B i j * L.m i * L.m j / L.m j = L.B i j * L.m i := fun j => by
      field_simp [(L.m_pos j).ne']
    simp only [this, ← Finset.sum_mul, L.row_sum i]; ring
  rw [this]; unfold μ; field_simp; ring

/-- **The level's Hodge form** `(Σ D)² − D·Lap D` (`FillM8.hodgeLap`, `x ⬝ (J − Lap) x`). -/
noncomputable def hodgeQ (D : L.ι → ℝ) : ℝ := (∑ i, D i) ^ 2 - L.lapQuad D

/-- The photon is the one positive direction: `Q(m) = (Σ m)² > 0`. -/
theorem hodgeQ_photon [Nonempty L.ι] : 0 < L.hodgeQ L.m := by
  unfold hodgeQ
  rw [L.lapQuad_photon]
  have h : 0 < ∑ i, L.m i := Finset.sum_pos (fun i _ => L.m_pos i) Finset.univ_nonempty
  have := pow_pos h 2
  linarith

/-- **Shedding the photon (`Σ D = 0`) leaves `−D·Lap D ≤ 0`**: the Hodge form is negative semidefinite on the shed complement; its
negative is the Laplacian form, positive semidefinite (Perron–Frobenius; Ramanujan only sharpens it to the gap `(μ − 2√ℓ)Σ D²/m`). -/
theorem hodgeQ_shed_eq {D : L.ι → ℝ} (hD : ∑ i, D i = 0) : L.hodgeQ D = -L.lapQuad D := by
  unfold hodgeQ; rw [hD]; ring

theorem hodgeQ_shed_nonpos {D : L.ι → ℝ} (hD : ∑ i, D i = 0) : L.hodgeQ D ≤ 0 := by
  rw [L.hodgeQ_shed_eq hD]; linarith [L.lapQuad_nonneg D]

/-- Odd divisors (`D ∘ fr = −D`; a function `u` with `u ∘ fr = −u` gives the divisor `D = m·u`, and `m ⬝ u = ΣD`) have degree zero. -/
theorem odd_sum_zero {D : L.ι → ℝ} (hD : ∀ i, D (L.fr i) = -D i) : ∑ i, D i = 0 := by
  have e : ∑ i, D (L.fr i) = ∑ i, D i := Equiv.sum_comp (L.fr_invol.toPerm) D
  simp only [hD, Finset.sum_neg_distrib] at e
  linarith

/-- On odd divisors the photon is already absent: no shedding is needed, the Hodge form there is `−Lap ≤ 0`. -/
theorem hodgeQ_odd_nonpos {D : L.ι → ℝ} (hD : ∀ i, D (L.fr i) = -D i) : L.hodgeQ D ≤ 0 :=
  L.hodgeQ_shed_nonpos (L.odd_sum_zero hD)

end Level

/-- **The sealed Brandt tower**: no odd vector at a flip-fixed (shed) class, and the photon is orthogonal to every odd vector. -/
theorem sealed_shed_no_odd {p : ℕ} (B : RH.BrandtTower p) {v : Fin B.H}
    (hv : B.T p *ᵥ Pi.single v 1 = Pi.single v 1) {u : Fin B.H → ℂ} (hu : B.T p *ᵥ u = -u) : u v = 0 :=
  B.odd_vanishes_at_fixed_vendored hv hu

theorem sealed_photon_odd {p : ℕ} (B : RH.BrandtTower p) {u : Fin B.H → ℂ} (hu : B.T p *ᵥ u = -u) :
    B.ip (RH.BrandtTower.photon B.H) u = 0 :=
  B.photon_ip_odd_vendored hu

end Shed

/-! ## Part 4 : the four fields, the OPEN STEP, and the door

The door has one parameter, `s = t²/d`, and four fields:

1. **JITTERBUG** (`LadderStatement`, proved: `ladderStatement_holds`): the order ladder `s = 4 cos²(kπ/n)` for `s < 4`, hyperbolic
   elements have no finite order.  *Reading, not proved*: stages of the jitterbug / the E8 Coxeter fold / the `(2,3,n)` corners as rungs.
2. **CUSP / WICK** (`CuspStatement`, proved: `cuspStatement_holds`): `s → 4`, `s = 4 ⟺ |t| = 2√d`, the photon is hyperbolic, and Weil's
   kernel is the cusp-limit kernel minus the order-2 (`s = 0`) elliptic kernel.
3. **PHOTON SHEDDING** (`Door.shed`, a hypothesis per level, a kernel-checked certificate at the 58 levels of `FillM8.tower_levels`):
   every photon-free eigenvalue has `s ≤ 4`; the only hyperbolic eigenvalue is the photon (`Level.only_photon_hyperbolic`).
4. **THE OPEN STEP** (`ShedIsWeil`): the shed Hodge forms of the levels *are* Weil's form on the photon-free windows.  Everything above
   is already known to hold without this and is not used to derive RH: `rh_of_door` consumes only `openStep` (Fields 1–3 constrain, they do
   not imply).  `ShedIsWeil` is the existential form of the sealed `CascadeBridge` fields `U`, `U_weil`, `vis_exhaust` (without linearity,
   Hecke or Fricke compatibility, or directedness: a weaker hypothesis than the bridge, so `rh_of_cascadeBridge` is not needed); it
   implies the leaf (`photonFree_of_shedIsWeil`), so it is at least RH-strength.  It is **blocked by the registered negatives** (NOTES §4):
   by Eichler, `ζ` is the photon (Eisenstein) part of every level, so shedding the photon removes `ζ`'s data; `u167_wick` and `cand_theta` (NEG)
   found no such `U` at levels 167 and 1009. -/

def LadderStatement : Prop :=
  (∀ {t d : ℝ}, 0 < d → t ^ 2 < 4 * d → ∀ {n : ℕ}, 1 ≤ n → Ladder.chebA t d n = 0 →
      ∃ k : ℤ, 0 < k ∧ k < n ∧ t ^ 2 / d = 4 * Real.cos ((k : ℝ) * π / n) ^ 2) ∧
  (∀ {d : ℝ}, 0 < d → ∀ {n : ℕ}, 1 ≤ n → ∀ {k : ℤ}, 0 < k → k < n →
      Ladder.chebA (2 * Real.sqrt d * Real.cos ((k : ℝ) * π / n)) d n = 0) ∧
  (∀ {t d : ℝ}, 0 < d → 2 * Real.sqrt d ≤ t → ∀ n : ℕ, Ladder.chebA t d (n + 1) ≠ 0)

theorem ladderStatement_holds : LadderStatement :=
  ⟨fun hd ht _ hn h => Ladder.order_ladder hd ht hn h,
   fun hd _ hn _ hk0 hkn => Ladder.chebA_zero_of_angle hd hn hk0 hkn,
   fun hd ht n => Ladder.hyperbolic_not_torsion hd ht n⟩

open Filter Topology in
def CuspStatement : Prop :=
  Tendsto Cusp.ladderS atTop (𝓝 4) ∧
  (∀ {t d : ℝ}, 0 < d → (t ^ 2 / d = 4 ↔ |t| = 2 * Real.sqrt d)) ∧
  (∀ {ℓ : ℝ}, 0 < ℓ → ℓ ≠ 1 → 4 < (ℓ + 1) ^ 2 / ℓ) ∧
  Cusp.ladderS 2 = 0 ∧
  (∀ τ : ℝ, Arch.archKernel τ = Wick.contKernel τ - 2 * π * Arch.ellipticKernel 2 τ)

theorem cuspStatement_holds : CuspStatement :=
  ⟨Cusp.ladderS_tendsto, fun hd => Cusp.edge_iff hd, fun hℓ h1 => Cusp.photon_hyperbolic hℓ h1, Cusp.ladderS_two,
   fun τ => Arch.archKernel_eq_cont_sub_order_two τ⟩

/-- **THE OPEN STEP.**  For every window `g` at level `x > 1` with zero pole moment (photon removed from the window), there is a level
`k` of the family and a photon-shed vector `D` (`Σ D = 0`) whose Hodge form is `−W_x(g)`: `W_x(g) = −Q_k(D)`.  Tom: *"the Ricci flow
that sheds the photon leaves the Weil form."*  Missing (exactly): the map `g ↦ D` (`U` of `CascadeBridge`) for the genuine Brandt
levels — see the preamble of Part 4 and NOTES §4. -/
def ShedIsWeil {κ : Type} (L : κ → Shed.Level) : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g → RH.Thesis.poleMoment g = 0 →
    ∃ k : κ, ∃ D : (L k).ι → ℝ, ∑ j, D j = 0 ∧ RH.Thesis.weilForm x g = -(L k).hodgeQ D

/-- **The open step gives the leaf**: photon-free Weil positivity.  (The shed Hodge form is `−Lap ≤ 0` by Perron–Frobenius alone, so
`W = −Q = Lap ≥ 0`; neither Ramanujan nor `s ≤ 4` is used.) -/
theorem photonFree_of_shedIsWeil {κ : Type} {L : κ → Shed.Level} (h : ShedIsWeil L) :
    RH.Thesis.PhotonFree.PhotonFreePositivity := by
  intro x hx g hg hM
  obtain ⟨k, D, hD, e⟩ := h x hx g hg hM
  rw [e]
  have := (L k).hodgeQ_shed_nonpos hD
  linarith

/-- **Mathlib's `RiemannHypothesis`** from the open step, through the sealed hub. -/
theorem rh_of_shedIsWeil {κ : Type} {L : κ → Shed.Level} (h : ShedIsWeil L) : _root_.RiemannHypothesis :=
  RH.Hub.leaf_iff_mathlibRH.mp (RH.Hub.leaf_iff_photonFree.mpr (photonFree_of_shedIsWeil h))

/-- **The door.**  Fields 1–2 are proofs (`ladderStatement_holds`, `cuspStatement_holds`); Field 3 is the shed ladder on each level;
Field 4 is the open step. -/
structure Door where
  κ : Type
  levels : κ → Shed.Level
  jitterbug : LadderStatement
  cuspWick : CuspStatement
  shed : ∀ k, (levels k).PhotonShedLadder
  openStep : ShedIsWeil levels

/-- The door built from the levels, their shed ladders and the open step; Fields 1–2 are supplied. -/
def Door.ofLevels {κ : Type} (L : κ → Shed.Level) (hR : ∀ k, (L k).PhotonShedLadder) (hW : ShedIsWeil L) : Door :=
  ⟨κ, L, ladderStatement_holds, cuspStatement_holds, hR, hW⟩

theorem rh_of_door (D : Door) : _root_.RiemannHypothesis := rh_of_shedIsWeil D.openStep

open Matrix in
/-- **What the door says about every level**: every eigenvalue of `B` is the photon (hyperbolic, `s > 4`) or on the closed ladder
`s ≤ 4`; and the photon is never on the ladder. -/
theorem Door.spectrum (D : Door) (k : D.κ) {v : (D.levels k).ι → ℝ} {lam : ℝ} (hv0 : v ≠ 0)
    (hv : (D.levels k).B *ᵥ v = lam • v) :
    (lam = (D.levels k).μ ∧ 4 < lam ^ 2 / ((D.levels k).ℓ : ℝ)) ∨ lam ^ 2 / ((D.levels k).ℓ : ℝ) ≤ 4 := by
  rcases (D.levels k).only_photon_hyperbolic (D.shed k) hv0 hv with h | h
  · left; exact ⟨h, by rw [h]; exact (D.levels k).photon_s_gt_four⟩
  · right; exact h

end RH.Plans.HornWick

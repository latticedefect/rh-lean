import Mathlib
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta
import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticDedekind
import Vendor.Whole.Dec14.ERHBridge.ERHBridge
import Vendor.Whole.Dec14.AlpogeVerified.AlpogeVerified

/-!
# The Dedekind zeta function does not vanish on `re s ≥ 1`, and Alpöge's ERH on the tree

`ζ_K` here is Mathlib's `NumberField.dedekindZeta K` (the L-series of ideal counts) on `re s > 1`, and on the rest of
the plane its continuation: OpenAI's entire `g` with `g s = (s − 1) · NumberField.dedekindZeta K s` for `re s > 1`
(`OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine`, `Ports/OpenaiErh`). Every statement below
names `_root_.NumberField.dedekindZeta` explicitly, and the Euler product used (`Artin.Dedekind.excise_tendsto`, in the
same port) is about that same constant; the proofs type-check only because the constants agree.

* `dedekindZeta_ne_zero_of_one_lt_re`: `ζ_K(s) ≠ 0` for `re s > 1` (the Euler product over the prime ideals).
* `norm_dedekindZeta_product_ge_one`: `‖ζ_K(1+x)³ ζ_K(1+x+iy)⁴ ζ_K(1+x+2iy)‖ ≥ 1` for `x > 0` (3-4-1).
* `ne_zero_of_re_eq_one`: for any entire `g` with `g = (s − 1) ζ_K` on `re s > 1`, `g (1 + i t) ≠ 0` for `t ≠ 0`
  (Hadamard–de la Vallée Poussin, modelled on Mathlib's `DirichletCharacter.LFunction_ne_zero_of_re_eq_one`).
* `eq_residue`: such a `g` has `g 1 = ` Mathlib's `dedekindZeta_residue K` (class number formula), so `g 1 ≠ 0`.
* `ne_zero_of_one_le_re`: `g s ≠ 0` for every `s` with `re s ≥ 1`, `s = 1` included.
* `dedekindZeta_eq_zero_of_re_le_one`: Mathlib's `NumberField.dedekindZeta K s` is the junk value `0` for `re s ≤ 1`.
* `continuation_ne_zero_of_one_le_re`: every continuation `Z` of `ζ_K` holomorphic on `ℂ ∖ {1}` has `Z s ≠ 0` for
  `re s ≥ 1`, `s ≠ 1` (`exists_continuation`, `isDedekindZeta_ne_zero_of_one_le_re`).
* `alpoge_erh`: Alpöge's `Alpoge.ExtendedRiemannHypothesis.Statement`, from OpenAI's strip theorem plus the line.
* `cm_form_all`, `totallyReal_form`, `cm_form`, `erh_bridge_copy`: the totally real / CM form and the bridge's copy.
* `verified_of`: `RH.AlpogeVerified.Verified` from its other five fields.

Mathlib's `NumberField.dedekindZeta K s` itself is a junk value on `re s ≤ 1` (an `LSeries` that does not converge
there); the line statements are therefore about the continuation, never about Mathlib's function on the line.
-/

set_option autoImplicit false

namespace RH.DedekindLine

open Complex Filter Topology Asymptotics

/-! ## The 3-4-1 inequality for one Euler factor -/

/-- The positivity behind 3-4-1 (Mathlib's private `DirichletCharacter.re_log_comb_nonneg'`, reproved here). -/
lemma re_log_comb_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re + (-log (1 - a * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by
    simp only [Complex.norm_of_nonneg ha₀, ha₁]
  have hac₁ : ‖a * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have hac₂ : ‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
    ((hasSum_re <| hasSum_taylorSeries_neg_log hac₁).mul_left 4) |>.add
    (hasSum_re <| hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
    sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, hz]
    convert! (show 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 by positivity) using 1
    ring

/-- One Euler factor: `‖1 − a‖³ ‖1 − a z‖⁴ ‖1 − a z²‖ ≤ 1` for `0 ≤ a < 1`, `‖z‖ = 1`. -/
lemma norm_factor_comb_le_one {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(1 - (a : ℂ)) ^ 3 * (1 - a * z) ^ 4 * (1 - a * z ^ 2)‖ ≤ 1 := by
  have h := re_log_comb_nonneg ha₀ ha₁ hz
  have n0 : (1 - (a : ℂ)) ≠ 0 := by
    intro h0
    have h1 : (a : ℂ) = 1 := by linear_combination -h0
    have h2 := congrArg Complex.re h1
    simp only [ofReal_re, one_re] at h2
    linarith
  have n1 : (1 - (a : ℂ) * z) ≠ 0 := by
    intro h0
    have h1 : (a : ℂ) * z = 1 := by linear_combination -h0
    have h2 := congrArg norm h1
    rw [norm_mul, hz, mul_one, Complex.norm_of_nonneg ha₀, norm_one] at h2
    linarith
  have n2 : (1 - (a : ℂ) * z ^ 2) ≠ 0 := by
    intro h0
    have h1 : (a : ℂ) * z ^ 2 = 1 := by linear_combination -h0
    have h2 := congrArg norm h1
    rw [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_of_nonneg ha₀, norm_one] at h2
    linarith
  have p0 : 0 < ‖1 - (a : ℂ)‖ := norm_pos_iff.mpr n0
  have p1 : 0 < ‖1 - (a : ℂ) * z‖ := norm_pos_iff.mpr n1
  have p2 : 0 < ‖1 - (a : ℂ) * z ^ 2‖ := norm_pos_iff.mpr n2
  simp only [neg_re, Complex.log_re] at h
  rw [norm_mul, norm_mul, norm_pow, norm_pow, ← Real.log_nonpos_iff (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  push_cast
  linarith

/-- The 3-4-1 bound for the Euler factor of an ideal of norm `N ≥ 2`. -/
lemma norm_euler_comb_le_one {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖(1 - (N : ℂ) ^ (-(1 + x : ℂ))) ^ 3 * (1 - (N : ℂ) ^ (-(1 + x + I * y))) ^ 4 *
      (1 - (N : ℂ) ^ (-(1 + x + 2 * I * y)))‖ ≤ 1 := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  set a : ℝ := (N : ℝ) ^ (-(1 + x)) with ha
  set z : ℂ := (N : ℂ) ^ (-(I * y)) with hz
  have ha₀ : 0 ≤ a := by positivity
  have ha₁ : a < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < N by omega)) (by linarith)
  have hzn : ‖z‖ = 1 := by
    rw [hz, norm_natCast_cpow_of_pos (by omega)]
    simp
  have e0 : (N : ℂ) ^ (-(1 + x : ℂ)) = (a : ℂ) := by
    rw [ha, ofReal_cpow (Nat.cast_nonneg N)]
    push_cast
    ring_nf
  have e1 : (N : ℂ) ^ (-(1 + x + I * y)) = (a : ℂ) * z := by
    rw [← e0, hz, ← cpow_add _ _ hN0]
    ring_nf
  have e2 : (N : ℂ) ^ (-(1 + x + 2 * I * y)) = (a : ℂ) * z ^ 2 := by
    rw [← e0, hz, ← cpow_nat_mul, ← cpow_add _ _ hN0]
    push_cast
    ring_nf
  rw [e0, e1, e2]
  exact norm_factor_comb_le_one ha₀ ha₁ hzn

/-- The norm of a nonzero prime ideal of `𝓞 K` is at least `2`. -/
lemma two_le_absNorm {K : Type} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

/-! ## The Euler product: `re s > 1` and the 3-4-1 product -/

section euler

open OAI.NumberTheory.Transcendence.Artin.Dedekind

variable {K : Type} [Field K] [NumberField K]

/-- **`ζ_K(s) ≠ 0` for `re s > 1`.** From the Euler product (`(∏_{v ∈ S} (1 − N v^{−s})) ζ_K(s) → 1`). -/
theorem dedekindZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    _root_.NumberField.dedekindZeta K s ≠ 0 := by
  intro h
  have T := excise_tendsto K hs
  simp only [h, mul_zero] at T
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds T)

lemma one_lt_re_one_add {x : ℝ} (hx : 0 < x) (y : ℝ) :
    1 < (1 + x : ℂ).re ∧ 1 < (1 + x + I * y).re ∧ 1 < (1 + x + 2 * I * y).re := by
  simp only [add_re, one_re, ofReal_re, lt_add_iff_pos_right, hx, mul_re, I_re, zero_mul, I_im,
    ofReal_im, mul_zero, sub_self, add_zero, re_ofNat, im_ofNat, mul_one, mul_im, and_self]

/-- **3-4-1 for `ζ_K`**: `‖ζ_K(1+x)³ ζ_K(1+x+iy)⁴ ζ_K(1+x+2iy)‖ ≥ 1` for `x > 0`, `y` real. -/
theorem norm_dedekindZeta_product_ge_one {x : ℝ} (hx : 0 < x) (y : ℝ) :
    1 ≤ ‖_root_.NumberField.dedekindZeta K (1 + x) ^ 3 *
      _root_.NumberField.dedekindZeta K (1 + x + I * y) ^ 4 *
      _root_.NumberField.dedekindZeta K (1 + x + 2 * I * y)‖ := by
  obtain ⟨h₀, h₁, h₂⟩ := one_lt_re_one_add hx y
  have T := (((excise_tendsto K h₀).pow 3).mul ((excise_tendsto K h₁).pow 4)).mul (excise_tendsto K h₂)
  simp only [one_pow, mul_one] at T
  have Tn := T.norm
  rw [norm_one] at Tn
  refine le_of_tendsto' Tn (fun S => ?_)
  set ζ₀ := _root_.NumberField.dedekindZeta K (1 + x)
  set ζ₁ := _root_.NumberField.dedekindZeta K (1 + x + I * y)
  set ζ₂ := _root_.NumberField.dedekindZeta K (1 + x + 2 * I * y)
  set P₀ := ∏ v ∈ S, (1 - weight K (1 + x) v.asIdeal)
  set P₁ := ∏ v ∈ S, (1 - weight K (1 + x + I * y) v.asIdeal)
  set P₂ := ∏ v ∈ S, (1 - weight K (1 + x + 2 * I * y) v.asIdeal)
  have hP : ‖P₀ ^ 3 * P₁ ^ 4 * P₂‖ ≤ 1 := by
    simp only [P₀, P₁, P₂]
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      Complex.norm_prod]
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun v _ => ?_)
    simp only [weight]
    exact norm_euler_comb_le_one (two_le_absNorm v) hx y
  have hsplit : (P₀ * ζ₀) ^ 3 * (P₁ * ζ₁) ^ 4 * (P₂ * ζ₂) =
      (P₀ ^ 3 * P₁ ^ 4 * P₂) * (ζ₀ ^ 3 * ζ₁ ^ 4 * ζ₂) := by ring
  rw [hsplit, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hP

end euler

/-! ## The line `re s = 1` -/

section line

variable {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}

/-- On `re s > 1`, `ζ_K = g / (s − 1)`. -/
lemma eq_div_of_eq (hgeq : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * _root_.NumberField.dedekindZeta K s)
    {s : ℂ} (hs : 1 < s.re) : _root_.NumberField.dedekindZeta K s = g s / (s - 1) := by
  have hs1 : s - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, one_re] at hs
    exact lt_irrefl _ hs
  rw [hgeq s hs, mul_div_cancel_left₀ _ hs1]

/-- **The value at `1` is the residue** (Mathlib's class number formula): `g 1 = dedekindZeta_residue K`. -/
theorem eq_residue (hg : Continuous g)
    (hgeq : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * _root_.NumberField.dedekindZeta K s) :
    g 1 = (_root_.NumberField.dedekindZeta_residue K : ℂ) := by
  have T := _root_.NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have T' : Tendsto (fun s : ℝ => g s) (𝓝[>] 1) (𝓝 (g 1)) := by
    have h := (hg.comp continuous_ofReal).tendsto 1
    simp only [Function.comp_def, ofReal_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (T'.congr' ?_) T
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hgeq s (by simpa using hs)

theorem one_ne_zero_of_eq (hg : Continuous g)
    (hgeq : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * _root_.NumberField.dedekindZeta K s) : g 1 ≠ 0 := by
  rw [eq_residue hg hgeq]
  exact ofReal_ne_zero.mpr (_root_.NumberField.dedekindZeta_residue_ne_zero K)

/-- **Hadamard–de la Vallée Poussin for `ζ_K`**: an entire `g = (s − 1) ζ_K` has no zero `1 + i t`, `t ≠ 0`. -/
theorem ne_zero_of_re_eq_one (hg : Differentiable ℂ g)
    (hgeq : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * _root_.NumberField.dedekindZeta K s)
    {t : ℝ} (ht : t ≠ 0) : g (1 + I * t) ≠ 0 := by
  intro hz
  -- `ζ_K(1 + x) = O(1/x)`
  have Ha : (fun x : ℝ => _root_.NumberField.dedekindZeta K (1 + x)) =O[𝓝[>] 0]
      (fun x : ℝ => (x : ℂ)⁻¹) := by
    have hc : Tendsto (fun x : ℝ => g (1 + x)) (𝓝 0) (𝓝 (g (1 + ((0 : ℝ) : ℂ)))) :=
      (hg.continuous.comp (continuous_const.add continuous_ofReal)).tendsto 0
    have h1 : (fun x : ℝ => g (1 + x)) =O[𝓝[>] 0] (fun _ : ℝ => (1 : ℂ)) :=
      (hc.isBigO_one ℂ).mono nhdsWithin_le_nhds
    refine (h1.mul (isBigO_refl (fun x : ℝ => (x : ℂ)⁻¹) _)).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [eq_div_of_eq hgeq (s := 1 + x) (by simpa using hx), div_eq_mul_inv]
      ring_nf
    · exact Eventually.of_forall fun x => one_mul _
  -- `ζ_K(1 + x + i t) = O(x)`, since `g (1 + i t) = 0`
  have Hb : (fun x : ℝ => _root_.NumberField.dedekindZeta K (1 + x + I * t)) =O[𝓝[>] 0]
      (fun x : ℝ => (x : ℂ)) := by
    have he : Differentiable ℂ (fun w : ℂ => g (1 + w + I * t)) := hg.comp (by fun_prop)
    have hd := ((he ((0 : ℝ) : ℂ)).hasDerivAt).comp_ofReal
    have h1 := hd.isBigO_sub
    simp only [ofReal_zero, add_zero, hz, sub_zero] at h1
    have h1' : (fun y : ℝ => g (1 + y + I * t)) =O[𝓝 0] (fun y : ℝ => (y : ℂ)) :=
      h1.trans (IsBigO.of_bound' (Eventually.of_forall fun y => by simp))
    have hne : ((0 : ℝ) : ℂ) + I * t ≠ 0 := by simp [ht, I_ne_zero]
    have h3 : (fun x : ℝ => ((x : ℂ) + I * t)⁻¹) =O[𝓝 0] (fun _ : ℝ => (1 : ℂ)) :=
      ((((continuous_ofReal.add continuous_const).continuousAt (x := (0 : ℝ))).inv₀ hne).tendsto
        |>.isBigO_one ℂ)
    refine ((h1'.mul h3).mono nhdsWithin_le_nhds).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hre : 1 < (1 + (x : ℂ) + I * t).re := by simpa using hx
      rw [eq_div_of_eq hgeq hre, div_eq_mul_inv]
      ring_nf
    · exact Eventually.of_forall fun x => mul_one _
  -- `ζ_K(1 + x + 2 i t) = O(1)`
  have Hc : (fun x : ℝ => _root_.NumberField.dedekindZeta K (1 + x + 2 * I * t)) =O[𝓝[>] 0]
      (fun _ : ℝ => (1 : ℂ)) := by
    have hne : ((0 : ℝ) : ℂ) + 2 * I * t ≠ 0 := by simp [ht, I_ne_zero]
    have hc : ContinuousAt (fun x : ℝ => g (1 + x + 2 * I * t) * ((x : ℂ) + 2 * I * t)⁻¹) 0 := by
      refine ContinuousAt.mul ?_ ?_
      · exact (hg.continuous.comp ((continuous_const.add continuous_ofReal).add continuous_const)).continuousAt
      · exact ((continuous_ofReal.add continuous_const).continuousAt).inv₀ hne
    refine ((hc.tendsto.isBigO_one ℂ).mono nhdsWithin_le_nhds).congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hre : 1 < (1 + (x : ℂ) + 2 * I * t).re := by simpa using hx
    rw [eq_div_of_eq hgeq hre, div_eq_mul_inv]
    ring_nf
  -- the product is `≥ 1` but `O(x)`
  have H₀ : (fun _ : ℝ => (1 : ℝ)) =O[𝓝[>] 0]
      (fun x : ℝ => _root_.NumberField.dedekindZeta K (1 + x) ^ 3 *
        _root_.NumberField.dedekindZeta K (1 + x + I * t) ^ 4 *
        _root_.NumberField.dedekindZeta K (1 + x + 2 * I * t)) :=
    IsBigO.of_bound' <| eventually_nhdsWithin_of_forall fun x hx => by
      rw [norm_one]; exact norm_dedekindZeta_product_ge_one hx t
  have H := ((Ha.pow 3).mul (Hb.pow 4)).mul Hc
  have H' : (fun x : ℝ => _root_.NumberField.dedekindZeta K (1 + x) ^ 3 *
        _root_.NumberField.dedekindZeta K (1 + x + I * t) ^ 4 *
        _root_.NumberField.dedekindZeta K (1 + x + 2 * I * t)) =O[𝓝[>] 0] (fun x : ℝ => (x : ℂ)) := by
    refine H.congr' (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
    field_simp
  replace H' := (H₀.trans H').norm_right
  simp only [norm_real] at H'
  exact isLittleO_irrefl (.of_forall (fun _ ↦ one_ne_zero)) <|
    H'.of_norm_right.trans_isLittleO <| isLittleO_id_one.mono nhdsWithin_le_nhds

/-- **`g s ≠ 0` for `re s ≥ 1`**, for every entire `g` with `g = (s − 1) ζ_K` on `re s > 1` (`s = 1` included). -/
theorem ne_zero_of_one_le_re (hg : Differentiable ℂ g)
    (hgeq : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * _root_.NumberField.dedekindZeta K s)
    {s : ℂ} (hs : 1 ≤ s.re) : g s ≠ 0 := by
  rcases hs.lt_or_eq with hs | hs
  · rw [hgeq s hs]
    have hs1 : s - 1 ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [h, one_re] at hs
      exact lt_irrefl _ hs
    exact mul_ne_zero hs1 (dedekindZeta_ne_zero_of_one_lt_re hs)
  · have hs' : s = 1 + I * s.im := by
      conv_lhs => rw [← re_add_im s, ← hs, ofReal_one, mul_comm]
    by_cases him : s.im = 0
    · rw [hs', him, ofReal_zero, mul_zero, add_zero]
      exact one_ne_zero_of_eq hg.continuous hgeq
    · rw [hs']
      exact ne_zero_of_re_eq_one hg hgeq him

end line

/-! ## Mathlib's `dedekindZeta` on `re s ≤ 1` is a junk value -/

/-- **Mathlib's `NumberField.dedekindZeta K s` is `0` for `re s ≤ 1`**: the L-series of ideal counts does not converge
absolutely there (if it did at some `s` with `re s ≤ 1`, `ζ_K` would be bounded on `(1, 2)` and `(σ − 1) ζ_K(σ)` would
tend to `0`, not to the nonzero residue), and Mathlib's `LSeries` is `0` where it does not converge. So "`ζ_K ≠ 0` on
`re s = 1`" is false for Mathlib's function and true for its continuation: the theorems above and below are about the
continuation. -/
theorem dedekindZeta_eq_zero_of_re_le_one (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : s.re ≤ 1) :
    _root_.NumberField.dedekindZeta K s = 0 := by
  refine LSeries.eq_zero_of_not_LSeriesSummable _ _ fun hsum => ?_
  set f : ℕ → ℂ := fun n ↦ (Nat.card {I : Ideal (NumberField.RingOfIntegers K) // Ideal.absNorm I = n} : ℂ)
    with hf
  have h1 : LSeriesSummable f 1 := hsum.of_re_le_re (by simpa using hs)
  have hn : Summable (fun n => ‖LSeries.term f 1 n‖) := h1.norm
  set B := ∑' n, ‖LSeries.term f 1 n‖
  have hb : ∀ σ : ℝ, 1 < σ → ‖_root_.NumberField.dedekindZeta K σ‖ ≤ B := by
    intro σ hσ
    have hσ' : (1 : ℂ).re ≤ (σ : ℂ).re := by simpa using hσ.le
    have hsσ : Summable (fun n => ‖LSeries.term f σ n‖) := (h1.of_re_le_re hσ').norm
    calc ‖_root_.NumberField.dedekindZeta K σ‖ = ‖∑' n, LSeries.term f σ n‖ := rfl
      _ ≤ ∑' n, ‖LSeries.term f σ n‖ := norm_tsum_le_tsum_norm hsσ
      _ ≤ B := hsσ.tsum_le_tsum (fun n => LSeries.norm_term_le_of_re_le_re f hσ' n) hn
  have T := _root_.NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have T0 : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * _root_.NumberField.dedekindZeta K σ) (𝓝[>] 1) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun σ : ℝ => (σ - 1) * B) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ1 : (1 : ℝ) < σ := hσ
      have hn1 : ‖(σ : ℂ) - 1‖ = σ - 1 := by
        rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]
      rw [norm_mul, hn1]
      exact mul_le_mul_of_nonneg_left (hb σ hσ1) (by linarith)
    · have hc : Tendsto (fun σ : ℝ => (σ - 1) * B) (𝓝 1) (𝓝 ((1 - 1) * B)) :=
        ((continuous_id.sub continuous_const).mul continuous_const).tendsto 1
      simpa using hc.mono_left nhdsWithin_le_nhds
  have h0 := tendsto_nhds_unique T T0
  exact (_root_.NumberField.dedekindZeta_residue_ne_zero K) (by exact_mod_cast h0)

/-! ## Every continuation of `ζ_K`, from OpenAI's `g` -/

/-- **`ζ_K(s) ≠ 0` for `re s ≥ 1`, `s ≠ 1`**: every continuation `Z` of Mathlib's `dedekindZeta K` holomorphic on
`ℂ ∖ {1}` is nonzero there. The continuation exists (`exists_continuation`); `Z = g / (s − 1)` by the identity
theorem, with OpenAI's entire `g`. -/
theorem continuation_ne_zero_of_one_le_re (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ)
    (hZ : DifferentiableOn ℂ Z {1}ᶜ)
    (hZeq : ∀ s : ℂ, 1 < s.re → Z s = _root_.NumberField.dedekindZeta K s)
    {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) : Z s ≠ 0 := by
  obtain ⟨g, hg, -, hgeq, -⟩ := OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine K
  have hW : DifferentiableOn ℂ (fun s : ℂ ↦ g s / (s - 1)) {1}ᶜ := by
    intro t ht
    have ht' : t - 1 ≠ 0 := sub_ne_zero.mpr ht
    exact ((hg t).div ((differentiableAt_id).sub_const 1) ht').differentiableWithinAt
  have hWeq : ∀ t : ℂ, 1 < t.re →
      (fun s : ℂ ↦ g s / (s - 1)) t = _root_.NumberField.dedekindZeta K t :=
    fun t ht => (eq_div_of_eq hgeq ht).symm
  have key := RH.ERHBridge.ERHBridge.eqOn_compl_one (_root_.NumberField.dedekindZeta K) Z _ hZ hZeq hW hWeq
    (show s ∈ ({1}ᶜ : Set ℂ) from hs1)
  rw [key]
  exact div_ne_zero (ne_zero_of_one_le_re hg hgeq hs) (sub_ne_zero.mpr hs1)

/-- A continuation as in `continuation_ne_zero_of_one_le_re` exists: `g / (s − 1)` with OpenAI's `g`. -/
theorem exists_continuation (K : Type) [Field K] [NumberField K] :
    ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {1}ᶜ ∧
      (∀ s : ℂ, 1 < s.re → Z s = _root_.NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → Z s ≠ 0 := by
  obtain ⟨g, hg, -, hgeq, -⟩ := OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine K
  refine ⟨fun s : ℂ ↦ g s / (s - 1), ?_, fun t ht => (eq_div_of_eq hgeq ht).symm, ?_⟩
  · intro t ht
    have ht' : t - 1 ≠ 0 := sub_ne_zero.mpr ht
    exact ((hg t).div ((differentiableAt_id).sub_const 1) ht').differentiableWithinAt
  · intro s hs hs1
    exact div_ne_zero (ne_zero_of_one_le_re hg hgeq hs) (sub_ne_zero.mpr hs1)

/-- The Formal Conjectures form: every `Z` with `IsDedekindZeta K Z` is nonzero on `re s ≥ 1`, `s ≠ 1`. -/
theorem isDedekindZeta_ne_zero_of_one_le_re (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ)
    (hZ : RH.ERHBridge.FC.ERH.IsDedekindZeta K Z) {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) : Z s ≠ 0 :=
  continuation_ne_zero_of_one_le_re K Z hZ.1 hZ.2 hs hs1

/-! ## Alpöge's ERH and what it closes -/

/-- **Alpöge's Extended Riemann Hypothesis** (`Vendor/Whole/Dec13/AlpogeStatements`), on the tree: OpenAI's entire
`g = (s − 1) ζ_K` has every zero with `re s > 0` on the line, the strip by OpenAI's theorem and `re s ≥ 1` by
`ne_zero_of_one_le_re`. -/
theorem alpoge_erh : Alpoge.ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨g, hg, -, hgeq, hstrip⟩ := OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine F
  refine ⟨g, hg, hgeq, fun s hs0 hzero => ?_⟩
  rcases lt_or_ge s.re 1 with h | h
  · exact hstrip s hs0 h hzero
  · exact absurd hzero (ne_zero_of_one_le_re hg hgeq h)

/-- The bridge's own copy of Alpöge's statement. -/
theorem erh_bridge_copy : RH.ERHBridge.ExtendedRiemannHypothesis.Statement :=
  RH.ERHBridge.statement_iff_port.2 alpoge_erh

/-- **The totally real / CM form of ERH for every number field**: a continuation of `ζ_K` holomorphic on `ℂ ∖ {1}`
whose every zero `s ≠ 1` with `re s > 0` is on the line. -/
theorem cm_form_all : ∀ (K : Type) [Field K] [NumberField K], RH.ERHBridge.CM.DedekindZetaZerosOnLine K :=
  fun K _ _ => RH.AlpogeVerified.cm_form_of_statement alpoge_erh K

/-- **ERH for every totally real field**, in the totally real / CM proof's form. -/
theorem totallyReal_form : RH.ERHBridge.CM.TotallyRealDedekindZetaZerosOnLine :=
  fun F _ _ _ => cm_form_all F

/-- **ERH for every CM field**, in the totally real / CM proof's form. -/
theorem cm_form : RH.ERHBridge.CM.CMDedekindZetaZerosOnLine :=
  fun E _ _ _ => cm_form_all E

/-- **`Verified` from its other five fields**: its `erh` field is now `alpoge_erh`. -/
theorem verified_of (subspace : Alpoge.EffectiveSubspace.Statement) (roth : Alpoge.EffectiveRoth.Statement)
    (ridout : Alpoge.EffectiveRidout.Statement) (abcRat : Alpoge.AbcInequalityRationals.Statement)
    (szpiro : Alpoge.SzpiroConjecture.Statement) : RH.AlpogeVerified.Verified :=
  ⟨subspace, roth, ridout, abcRat, alpoge_erh, szpiro⟩

end RH.DedekindLine

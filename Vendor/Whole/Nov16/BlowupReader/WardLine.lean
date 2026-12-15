-- MOVED from intake/raw/plans_2026-11-16/blowup_reader/WardLine.lean@b75b7a677 (whole file, raw).
-- rh-lean's own. On the line `Re s = 1` (`s = 1 + it`, `t ≠ 0`), given the prime number theorem with error `O(x/log²x)`:
-- `ζ(s) ∏_{p≤P}(1 − p^{−s}) → 1`, and so does any correction `W` with `W P s → 1` multiplied in.
import Mathlib
import Vendor.Nov14.Sections
import Vendor.Nov14.SectionsLevel

set_option autoImplicit false
noncomputable section

namespace RH.BlowupReader.Line

open MeasureTheory Set Filter Topology Complex

/-- The partial Euler product over the primes `≤ P` (the sections' `eulerDet`).
Proof path: the Euler half of the Ward sequence on the line `Re s = 1`. -/
def partialDet (P : ℕ) (s : ℂ) : ℂ := RH.Sections.eulerDet ((Finset.range (P + 1)).filter Nat.Prime) s

/-- The prime number theorem with error `θ(x) = x + O(x/log²x)` (de la Vallée Poussin 1899), a cited classical input,
not proved here. Proof path: the only input that controls the prime sums `∑ p^{−s}` on the line `Re s = 1`. -/
def PNTError : Prop := ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x → |Chebyshev.theta x - x| ≤ C * x / Real.log x ^ 2

/-! ### The weight `u^{−s}/log u` and its derivative -/

/-- The Abel-summation weight `u^{−s}/log u`. Proof path: turns `θ` into the prime sum `∑ p^{−s}` on the line. -/
def wt (s : ℂ) (u : ℝ) : ℂ := (u : ℂ) ^ (-s) / (Real.log u : ℂ)

/-- The derivative of `wt s`: `−s u^{−s}/(u log u) − u^{−s}/(u log² u)`. Proof path: the integrand of Abel summation. -/
def wtD (s : ℂ) (u : ℝ) : ℂ :=
  -s * (u : ℂ) ^ (-s) / ((u : ℂ) * Real.log u) - (u : ℂ) ^ (-s) / ((u : ℂ) * (Real.log u : ℂ) ^ 2)

/-- The second weight `u^{−s}/log² u`. Proof path: the remainder after integrating the main term by parts. -/
def hh (s : ℂ) (u : ℝ) : ℂ := (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2

/-- For `u ≥ 3`, `1 ≤ log u`. Proof path: the elementary inequality behind every bound on the line. -/
lemma one_le_log {u : ℝ} (hu : 3 ≤ u) : 1 ≤ Real.log u := by
  rw [Real.le_log_iff_exp_le (by linarith)]; exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hu

/-- For `u > 0`, `‖u^{−s}‖ = u^{−Re s}`. Proof path: the size of each prime term on the line. -/
lemma norm_cpow_neg (s : ℂ) {u : ℝ} (hu : 0 < u) : ‖(u : ℂ) ^ (-s)‖ = u ^ (-s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu, neg_re]

/-- For `Re s ≥ 1` and `u ≥ 1`, `u^{−Re s} ≤ u⁻¹`. Proof path: reduces every bound to the line `Re s = 1`. -/
lemma rpow_neg_le_inv {σ u : ℝ} (hσ : 1 ≤ σ) (hu : 1 ≤ u) : u ^ (-σ) ≤ u⁻¹ := by
  rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)

/-- For `u > 0`, `y ↦ y^c` (real `y`, complex `c`) is continuous at `u`. Proof path: integrability of the weights. -/
lemma cpow_cont (c : ℂ) {u : ℝ} (hu : 0 < u) : ContinuousAt (fun y : ℝ => (y : ℂ) ^ c) u :=
  (continuousAt_cpow_const (ofReal_mem_slitPlane.2 hu)).comp continuous_ofReal.continuousAt

/-- `wt s` has derivative `wtD s u` at `u > 1`. Proof path: the hypothesis of Abel summation. -/
lemma hasDerivAt_wt (s : ℂ) {u : ℝ} (hu : 1 < u) : HasDerivAt (wt s) (wtD s u) u := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hL : Real.log u ≠ 0 := (Real.log_pos hu).ne'
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) (-s * (u : ℂ) ^ (-s - 1)) u :=
    (hasStrictDerivAt_cpow_const (c := -s) (Or.inl (by simpa using hu0))).hasDerivAt.comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => ((Real.log y : ℝ) : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
    (Real.hasDerivAt_log hu0.ne').ofReal_comp
  have h3 := h1.div h2 (by exact_mod_cast hL)
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  have hL' : (Real.log u : ℂ) ≠ 0 := by exact_mod_cast hL
  refine h3.congr_deriv ?_
  rw [Complex.cpow_sub _ _ hu', Complex.cpow_one, wtD]
  push_cast
  field_simp

/-- `wtD s` is continuous at `u > 1`. Proof path: integrability of the Abel-summation integrand. -/
lemma wtD_cont (s : ℂ) {u : ℝ} (hu : 1 < u) : ContinuousAt (wtD s) u := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hL : Real.log u ≠ 0 := (Real.log_pos hu).ne'
  have hc := cpow_cont (-s) hu0
  have hl : ContinuousAt (fun y : ℝ => ((Real.log y : ℝ) : ℂ)) u :=
    continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu0.ne')
  unfold wtD
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  have hL' : (Real.log u : ℂ) ≠ 0 := by exact_mod_cast hL
  apply ContinuousAt.sub
  · exact (continuousAt_const.mul hc).div (continuous_ofReal.continuousAt.mul hl) (mul_ne_zero hu' hL')
  · exact hc.div (continuous_ofReal.continuousAt.mul (hl.pow 2)) (mul_ne_zero hu' (pow_ne_zero _ hL'))

/-- `hh s` is continuous at `u > 1`. Proof path: integrability of the main term's remainder. -/
lemma hh_cont (s : ℂ) {u : ℝ} (hu : 1 < u) : ContinuousAt (hh s) u := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hL : Real.log u ≠ 0 := (Real.log_pos hu).ne'
  have hl : ContinuousAt (fun y : ℝ => ((Real.log y : ℝ) : ℂ)) u :=
    continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu0.ne')
  have hL' : (Real.log u : ℂ) ≠ 0 := by exact_mod_cast hL
  exact (cpow_cont (-s) hu0).div (hl.pow 2) (pow_ne_zero _ hL')

/-- `u ↦ (u log² u)⁻¹` is continuous at `u > 1`. Proof path: the comparison function for every integral bound. -/
lemma g_cont {u : ℝ} (hu : 1 < u) : ContinuousAt (fun y : ℝ => (y * Real.log y ^ 2)⁻¹) u := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hL : Real.log u ≠ 0 := (Real.log_pos hu).ne'
  exact (continuousAt_id.mul ((Real.continuousAt_log hu0.ne').pow 2)).inv₀ (mul_ne_zero hu0.ne' (pow_ne_zero _ hL))

/-- `∫_P^Q du/(u log² u) ≤ 1/log P` for `3 ≤ P ≤ Q`. Proof path: the decay `1/log P` of every tail on the line. -/
lemma integral_g_le {P Q : ℝ} (hP : 3 ≤ P) (hPQ : P ≤ Q) :
    ∫ u in P..Q, (u * Real.log u ^ 2)⁻¹ ≤ (Real.log P)⁻¹ := by
  have hsub : ∀ x ∈ uIcc P Q, 3 ≤ x := fun x hx => by
    rw [uIcc_of_le hPQ] at hx; exact hP.trans hx.1
  have hderiv : ∀ x ∈ uIcc P Q, HasDerivAt (fun y => -(Real.log y)⁻¹) (x * Real.log x ^ 2)⁻¹ x := by
    intro x hx
    have hx3 := hsub x hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hL : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    refine ((Real.hasDerivAt_log hx0.ne').inv hL).neg.congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun y : ℝ => (y * Real.log y ^ 2)⁻¹) volume P Q :=
    ContinuousOn.intervalIntegrable fun x hx => (g_cont (by linarith [hsub x hx])).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have : 0 ≤ (Real.log Q)⁻¹ := inv_nonneg.2 (by linarith [one_le_log (hP.trans hPQ)])
  linarith

/-! ### The main term -/

/-- Integration by parts for the main term: `(1 − s)(Q wt Q − P wt P − ∫_P^Q u wt'(u)) = Q wt Q − P wt P + ∫_P^Q hh`.
Proof path: exposes the factor `1/(1 − s)`, of size `≤ 1/|t|` on the line. -/
lemma main_identity (s : ℂ) {P Q : ℝ} (hP : 3 ≤ P) (hPQ : P ≤ Q) :
    (1 - s) * (wt s Q * Q - wt s P * P - ∫ u in P..Q, wtD s u * u) =
      wt s Q * Q - wt s P * P + ∫ u in P..Q, hh s u := by
  have hsub : ∀ x ∈ uIcc P Q, 3 ≤ x := fun x hx => by
    rw [uIcc_of_le hPQ] at hx; exact hP.trans hx.1
  have hderiv : ∀ x ∈ uIcc P Q, HasDerivAt (fun y : ℝ => -s * (y : ℂ) * wt s y)
      ((1 - s) * (wtD s x * x) + hh s x) x := by
    intro x hx
    have hx1 : 1 < x := by linarith [hsub x hx]
    have hx0 : (0 : ℝ) < x := by linarith
    have hL : (Real.log x : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hx1).ne'
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    refine (((hasDerivAt_id x).ofReal_comp.const_mul (-s)).mul (hasDerivAt_wt s hx1)).congr_deriv ?_
    simp only [wt, wtD, hh, id]
    push_cast
    field_simp
    ring
  have hc1 : IntervalIntegrable (fun u => wtD s u * u) volume P Q :=
    ContinuousOn.intervalIntegrable fun x hx =>
      ((wtD_cont s (by linarith [hsub x hx])).mul continuous_ofReal.continuousAt).continuousWithinAt
  have hc2 : IntervalIntegrable (hh s) volume P Q :=
    ContinuousOn.intervalIntegrable fun x hx => (hh_cont s (by linarith [hsub x hx])).continuousWithinAt
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hc1.const_mul (1 - s)).add hc2)
  rw [intervalIntegral.integral_add (hc1.const_mul (1 - s)) hc2, intervalIntegral.integral_const_mul] at hF
  simp only [wt] at hF ⊢
  linear_combination (-1 : ℂ) * hF

/-- For `u ≥ 3` and `Re s ≥ 1`, `‖wt s u · u‖ ≤ 1/log u`. Proof path: the boundary terms of the main term. -/
lemma norm_wt_mul_le (s : ℂ) (hσ : 1 ≤ s.re) {u : ℝ} (hu : 3 ≤ u) :
    ‖wt s u * u‖ ≤ (Real.log u)⁻¹ := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hL := one_le_log hu
  rw [wt, norm_mul, norm_div, norm_cpow_neg s hu0, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hu0, abs_of_pos (by linarith)]
  have h1 := rpow_neg_le_inv hσ (by linarith : (1 : ℝ) ≤ u)
  have h2 : u ^ (-s.re) * u ≤ 1 := by
    calc u ^ (-s.re) * u ≤ u⁻¹ * u := by gcongr
      _ = 1 := inv_mul_cancel₀ hu0.ne'
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), inv_mul_cancel₀ (by linarith)]
  exact h2

/-- For `u ≥ 3` and `Re s ≥ 1`, `‖hh s u‖ ≤ (u log² u)⁻¹`. Proof path: the remainder of the main term. -/
lemma norm_hh_le (s : ℂ) (hσ : 1 ≤ s.re) {u : ℝ} (hu : 3 ≤ u) :
    ‖hh s u‖ ≤ (u * Real.log u ^ 2)⁻¹ := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hL := one_le_log hu
  rw [hh, norm_div, norm_pow, norm_cpow_neg s hu0, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith), mul_inv, div_eq_mul_inv]
  gcongr
  exact rpow_neg_le_inv hσ (by linarith)

/-- The main term on `[P, Q]` is at most `3/log P` times `1/‖1 − s‖`, for `Re s ≥ 1`, `3 ≤ P ≤ Q`.
Proof path: the oscillation `u^{−it}` of the line makes the PNT main term small. -/
lemma main_bound (s : ℂ) (hσ : 1 ≤ s.re) {P Q : ℝ} (hP : 3 ≤ P) (hPQ : P ≤ Q) :
    ‖1 - s‖ * ‖wt s Q * Q - wt s P * P - ∫ u in P..Q, wtD s u * u‖ ≤ 3 * (Real.log P)⁻¹ := by
  rw [← norm_mul, main_identity s hP hPQ]
  have hQ : 3 ≤ Q := hP.trans hPQ
  have hlogPQ : (Real.log Q)⁻¹ ≤ (Real.log P)⁻¹ :=
    inv_anti₀ (by linarith [one_le_log hP]) (Real.log_le_log (by linarith) hPQ)
  have hint : ‖∫ u in P..Q, hh s u‖ ≤ (Real.log P)⁻¹ := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hPQ (ae_of_all _ fun u hu => ?_) ?_).trans
      (integral_g_le hP hPQ)
    · exact norm_hh_le s hσ (hP.trans hu.1.le)
    · exact ContinuousOn.intervalIntegrable fun x hx => by
        rw [uIcc_of_le hPQ] at hx
        exact (g_cont (by linarith [hx.1])).continuousWithinAt
  calc ‖wt s Q * Q - wt s P * P + ∫ u in P..Q, hh s u‖
      ≤ ‖wt s Q * Q‖ + ‖wt s P * P‖ + ‖∫ u in P..Q, hh s u‖ := by
        refine (norm_add_le _ _).trans ?_; gcongr; exact norm_sub_le _ _
    _ ≤ (Real.log P)⁻¹ + (Real.log P)⁻¹ + (Real.log P)⁻¹ := by
        gcongr
        · exact (norm_wt_mul_le s hσ hQ).trans hlogPQ
        · exact norm_wt_mul_le s hσ hP
    _ = 3 * (Real.log P)⁻¹ := by ring

/-! ### The error term -/

/-- For `u ≥ 3` and `Re s ≥ 1`, `‖wtD s u‖ ≤ (‖s‖ + 1)/(u² log u)`. Proof path: the error integral. -/
lemma norm_wtD_le (s : ℂ) (hσ : 1 ≤ s.re) {u : ℝ} (hu : 3 ≤ u) :
    ‖wtD s u‖ ≤ (‖s‖ + 1) * (u * (u * Real.log u))⁻¹ := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hL := one_le_log hu
  have hX := rpow_neg_le_inv hσ (by linarith : (1 : ℝ) ≤ u)
  have hX0 : 0 ≤ u ^ (-s.re) := Real.rpow_nonneg hu0.le _
  rw [wtD]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, norm_cpow_neg s hu0,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu0,
    abs_of_pos (by linarith : 0 < Real.log u)]
  have hA : ‖s‖ * u ^ (-s.re) / (u * Real.log u) ≤ ‖s‖ * (u * (u * Real.log u))⁻¹ := by
    rw [mul_div_assoc]
    gcongr
    calc u ^ (-s.re) / (u * Real.log u) ≤ u⁻¹ / (u * Real.log u) := by gcongr
      _ = (u * (u * Real.log u))⁻¹ := by field_simp
  have hB : u ^ (-s.re) / (u * Real.log u ^ 2) ≤ (u * (u * Real.log u))⁻¹ := by
    calc u ^ (-s.re) / (u * Real.log u ^ 2) ≤ u⁻¹ / (u * Real.log u) := by
          gcongr
          nlinarith
      _ = (u * (u * Real.log u))⁻¹ := by field_simp
  linarith

/-- The error integrand: `‖wtD s u · E(u)‖ ≤ (‖s‖ + 1) C (u log² u)⁻¹` when `|E(u)| ≤ C u/log² u`, `u ≥ 3`.
Proof path: the PNT error contributes `O(1/log P)` to the prime tail. -/
lemma norm_wtD_mul_le (s : ℂ) (hσ : 1 ≤ s.re) {C : ℝ} {u e : ℝ} (hu : 3 ≤ u)
    (he : |e| ≤ C * u / Real.log u ^ 2) :
    ‖wtD s u * (e : ℂ)‖ ≤ (‖s‖ + 1) * C * (u * Real.log u ^ 2)⁻¹ := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hL := one_le_log hu
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖wtD s u‖ * |e| ≤ (‖s‖ + 1) * (u * (u * Real.log u))⁻¹ * (C * u / Real.log u ^ 2) := by
        gcongr
        exact norm_wtD_le s hσ hu
    _ = (‖s‖ + 1) * C * (u * Real.log u ^ 2)⁻¹ * (Real.log u)⁻¹ := by
        field_simp
    _ ≤ (‖s‖ + 1) * C * (u * Real.log u ^ 2)⁻¹ * 1 := by
        have hC : 0 ≤ C := by
          have := (abs_nonneg e).trans he
          rwa [mul_div_assoc, mul_nonneg_iff_of_pos_right (by positivity)] at this
        gcongr
        exact inv_le_one_of_one_le₀ hL
    _ = _ := mul_one _

/-- The boundary error: `‖wt s u · E(u)‖ ≤ C/log u` when `|E(u)| ≤ C u/log² u`, `u ≥ 3`, `Re s ≥ 1`.
Proof path: the boundary terms of the PNT error in the prime tail. -/
lemma norm_wt_mul_err_le (s : ℂ) (hσ : 1 ≤ s.re) {C : ℝ} {u e : ℝ} (hu : 3 ≤ u)
    (he : |e| ≤ C * u / Real.log u ^ 2) :
    ‖wt s u * (e : ℂ)‖ ≤ C * (Real.log u)⁻¹ := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hL := one_le_log hu
  have hC : 0 ≤ C := by
    have := (abs_nonneg e).trans he
    rwa [mul_div_assoc, mul_nonneg_iff_of_pos_right (by positivity)] at this
  have h1 : ‖wt s u * u‖ ≤ (Real.log u)⁻¹ := norm_wt_mul_le s hσ hu
  have hwt : ‖wt s u * (e : ℂ)‖ = ‖wt s u * u‖ * (|e| / u) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hu0]
    field_simp
  rw [hwt]
  have h2 : |e| / u ≤ C := by
    rw [div_le_iff₀ hu0]
    calc |e| ≤ C * u / Real.log u ^ 2 := he
      _ ≤ C * u / 1 := by gcongr; nlinarith
      _ = C * u := div_one _
  calc ‖wt s u * u‖ * (|e| / u) ≤ (Real.log u)⁻¹ * C := by gcongr
    _ = C * (Real.log u)⁻¹ := mul_comm _ _

/-! ### Abel summation over the primes -/

/-- The coefficients `log n` at primes, `0` elsewhere; their partial sums are `θ`. Proof path: Abel summation. -/
def cθ (k : ℕ) : ℂ := if k.Prime then (Real.log k : ℂ) else 0

/-- `∑_{k ≤ u} cθ k = θ(u)`. Proof path: identifies Abel summation's partial sums with Chebyshev's `θ`. -/
lemma sum_cθ (u : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, cθ k = (Chebyshev.theta u : ℂ) := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by unfold cθ; split_ifs <;> simp

/-- Abel summation: `∑_{P<p≤Q} p^{−s} = wt(Q)θ(Q) − wt(P)θ(P) − ∫_P^Q wt'(u)θ(u) du`, for `3 ≤ P ≤ Q`.
Proof path: rewrites the prime tail through `θ`, where the PNT applies. -/
lemma prime_sum_abel (s : ℂ) {P Q : ℕ} (hP : 3 ≤ P) (hPQ : P ≤ Q) :
    ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, (p : ℂ) ^ (-s) =
      wt s Q * (Chebyshev.theta Q : ℂ) - wt s P * (Chebyshev.theta P : ℂ) -
        ∫ u in (P : ℝ)..Q, wtD s u * (Chebyshev.theta u : ℂ) := by
  have hP3 : (3 : ℝ) ≤ P := by exact_mod_cast hP
  have hPQ' : (P : ℝ) ≤ Q := by exact_mod_cast hPQ
  have hsub : ∀ t ∈ Set.Icc (P : ℝ) Q, 1 < t := fun t ht => by linarith [ht.1]
  have hcont : ContinuousOn (wtD s) (Set.Icc (P : ℝ) Q) :=
    fun t ht => (wtD_cont s (hsub t ht)).continuousWithinAt
  have hderiv : Set.EqOn (wtD s) (deriv (wt s)) (Set.Icc (P : ℝ) Q) :=
    fun t ht => ((hasDerivAt_wt s (hsub t ht)).deriv).symm
  have hab := sum_mul_eq_sub_sub_integral_mul' cθ hPQ
    (fun t ht => (hasDerivAt_wt s (hsub t ht)).differentiableAt)
    ((hcont.integrableOn_Icc).congr_fun hderiv measurableSet_Icc)
  have hL : ∑ k ∈ Finset.Ioc P Q, wt s k * cθ k = ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, (p : ℂ) ^ (-s) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold cθ wt
    split_ifs with hk
    · have : (Real.log k : ℂ) ≠ 0 := by
        exact_mod_cast (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      field_simp
      norm_cast
    · simp
  rw [← hL, hab, intervalIntegral.integral_of_le hPQ']
  have hθQ := sum_cθ (Q : ℝ)
  have hθP := sum_cθ (P : ℝ)
  rw [Nat.floor_natCast] at hθQ hθP
  rw [hθQ, hθP]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [sum_cθ, ← hderiv ⟨ht.1.le, ht.2⟩]

/-- The prime tail on the line: given `PNTError`, `t ≠ 0`, there is `K` with
`‖∑_{P<p≤Q} p^{−s}‖ ≤ K/log P` for all `3 ≤ P ≤ Q` and all `s` with `Im s = t`, `1 ≤ Re s ≤ 2`.
Proof path: the uniform smallness of the prime tail that carries the Euler product to `Re s = 1`. -/
theorem prime_tail_bound (hPNT : PNTError) {t : ℝ} (ht : t ≠ 0) :
    ∃ K : ℝ, ∀ s : ℂ, s.im = t → 1 ≤ s.re → s.re ≤ 2 → ∀ P Q : ℕ, 3 ≤ P → P ≤ Q →
      ‖∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, (p : ℂ) ^ (-s)‖ ≤ K * (Real.log P)⁻¹ := by
  obtain ⟨C, hC⟩ := hPNT
  have hC0 : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hC 3 le_rfl)
    rwa [mul_div_assoc, mul_nonneg_iff_of_pos_right (by have := one_le_log (le_refl (3:ℝ)); positivity)] at h
  have ht0 : 0 < |t| := abs_pos.2 ht
  refine ⟨3 / |t| + 2 * C + (|t| + 3) * C, fun s hs hσ hσ2 P Q hP hPQ => ?_⟩
  have hP3 : (3 : ℝ) ≤ P := by exact_mod_cast hP
  have hPQ' : (P : ℝ) ≤ Q := by exact_mod_cast hPQ
  have hQ3 : (3 : ℝ) ≤ Q := hP3.trans hPQ'
  have hlogP := one_le_log hP3
  set E : ℝ → ℝ := fun u => Chebyshev.theta u - u with hEdef
  have hsub : ∀ x ∈ uIcc (P : ℝ) Q, 3 ≤ x := fun x hx => by
    rw [uIcc_of_le hPQ'] at hx; exact hP3.trans hx.1
  -- integrability
  have hiθ : IntervalIntegrable (fun u => wtD s u * (Chebyshev.theta u : ℂ)) volume (P : ℝ) Q := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hPQ']
    have hcont : ContinuousOn (wtD s) (Set.Icc (P : ℝ) Q) :=
      fun t ht => (wtD_cont s (by linarith [ht.1])).continuousWithinAt
    have := integrableOn_mul_sum_Icc cθ (m := 0) (by linarith : (0 : ℝ) ≤ P) hcont.integrableOn_Icc
    refine this.congr_fun (fun u _ => ?_) measurableSet_Icc
    simp only [sum_cθ]
  have hiu : IntervalIntegrable (fun u => wtD s u * u) volume (P : ℝ) Q :=
    ContinuousOn.intervalIntegrable fun x hx =>
      ((wtD_cont s (by linarith [hsub x hx])).mul continuous_ofReal.continuousAt).continuousWithinAt
  have hsplit : ∫ u in (P : ℝ)..Q, wtD s u * (Chebyshev.theta u : ℂ) =
      (∫ u in (P : ℝ)..Q, wtD s u * u) + ∫ u in (P : ℝ)..Q, wtD s u * (E u : ℂ) := by
    have hfun : (fun u => wtD s u * (E u : ℂ)) =
        fun u => wtD s u * (Chebyshev.theta u : ℂ) - wtD s u * u := by
      funext u; simp only [hEdef]; push_cast; ring
    rw [← intervalIntegral.integral_add hiu (by rw [hfun]; exact hiθ.sub hiu)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [hEdef]; push_cast; ring
  have hident : ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, (p : ℂ) ^ (-s) =
      (wt s Q * Q - wt s P * P - ∫ u in (P : ℝ)..Q, wtD s u * u) +
        (wt s Q * (E Q : ℂ) - wt s P * (E P : ℂ) - ∫ u in (P : ℝ)..Q, wtD s u * (E u : ℂ)) := by
    rw [prime_sum_abel s hP hPQ, hsplit]
    simp only [hEdef]; push_cast; ring
  -- the main term
  have h1s : |t| ≤ ‖1 - s‖ := by
    have := Complex.abs_im_le_norm (1 - s)
    simpa [hs] using this
  have hmain := main_bound s hσ hP3 hPQ'
  have hmain' : ‖wt s Q * Q - wt s P * P - ∫ u in (P : ℝ)..Q, wtD s u * u‖ ≤ 3 / |t| * (Real.log P)⁻¹ := by
    have hpos : 0 < ‖1 - s‖ := ht0.trans_le h1s
    rw [div_mul_eq_mul_div, le_div_iff₀ ht0]
    calc ‖wt s Q * Q - wt s P * P - ∫ u in (P : ℝ)..Q, wtD s u * u‖ * |t|
        ≤ ‖wt s Q * Q - wt s P * P - ∫ u in (P : ℝ)..Q, wtD s u * u‖ * ‖1 - s‖ := by gcongr
      _ ≤ 3 * (Real.log P)⁻¹ := by rw [mul_comm]; exact hmain
  -- the error term
  have hlogPQ : (Real.log Q)⁻¹ ≤ (Real.log P)⁻¹ :=
    inv_anti₀ (by linarith) (Real.log_le_log (by linarith) hPQ')
  have heQ := norm_wt_mul_err_le s hσ hQ3 (hC Q hQ3)
  have heP := norm_wt_mul_err_le s hσ hP3 (hC P hP3)
  have hns : ‖s‖ ≤ |t| + 2 := by
    have := Complex.norm_le_abs_re_add_abs_im s
    rw [hs, abs_of_pos (by linarith : (0 : ℝ) < s.re)] at this
    linarith
  have heI : ‖∫ u in (P : ℝ)..Q, wtD s u * (E u : ℂ)‖ ≤ (‖s‖ + 1) * C * (Real.log P)⁻¹ := by
    have hg : IntervalIntegrable (fun u : ℝ => (‖s‖ + 1) * C * (u * Real.log u ^ 2)⁻¹) volume (P : ℝ) Q :=
      (ContinuousOn.intervalIntegrable fun x hx =>
        (g_cont (by linarith [hsub x hx])).continuousWithinAt).const_mul _
    refine (intervalIntegral.norm_integral_le_of_norm_le hPQ' (ae_of_all _ fun u hu => ?_) hg).trans ?_
    · have hu3 : 3 ≤ u := hP3.trans hu.1.le
      exact norm_wtD_mul_le s hσ hu3 (hC u hu3)
    · rw [intervalIntegral.integral_const_mul]
      gcongr
      exact integral_g_le hP3 hPQ'
  rw [hident]
  have hlP0 : 0 ≤ (Real.log P)⁻¹ := inv_nonneg.2 (by linarith)
  calc _ ≤ ‖wt s Q * Q - wt s P * P - ∫ u in (P : ℝ)..Q, wtD s u * u‖ +
        (‖wt s Q * (E Q : ℂ)‖ + ‖wt s P * (E P : ℂ)‖ + ‖∫ u in (P : ℝ)..Q, wtD s u * (E u : ℂ)‖) := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ 3 / |t| * (Real.log P)⁻¹ + (C * (Real.log P)⁻¹ + C * (Real.log P)⁻¹ + (‖s‖ + 1) * C * (Real.log P)⁻¹) := by
        gcongr
        exact heQ.trans (by gcongr)
    _ ≤ 3 / |t| * (Real.log P)⁻¹ + (C * (Real.log P)⁻¹ + C * (Real.log P)⁻¹ + (|t| + 3) * C * (Real.log P)⁻¹) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith : ‖s‖ + 1 ≤ |t| + 3) hC0) hlP0
        linarith
    _ = (3 / |t| + 2 * C + (|t| + 3) * C) * (Real.log P)⁻¹ := by ring

/-! ### The logarithm of the tail product -/

/-- `∑_{P<n≤Q} 1/n² ≤ 1/P − 1/Q` for `1 ≤ P ≤ Q`. Proof path: the `k ≥ 2` part of `−log(1 − p^{−s})` is uniformly small. -/
lemma sum_inv_sq_le {P : ℕ} (hP : 1 ≤ P) : ∀ Q : ℕ, P ≤ Q →
    ∑ n ∈ Finset.Ioc P Q, ((n : ℝ) ^ 2)⁻¹ ≤ (P : ℝ)⁻¹ - (Q : ℝ)⁻¹ := by
  intro Q hPQ
  induction Q, hPQ using Nat.le_induction with
  | base => simp
  | succ Q hPQ ih =>
    rw [Finset.sum_Ioc_succ_top hPQ]
    have hQ : (1 : ℝ) ≤ Q := by exact_mod_cast hP.trans hPQ
    have h : (((Q + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (Q : ℝ)⁻¹ - ((Q + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast
      rw [inv_sub_inv (by positivity) (by positivity)]
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- For a prime `p` and `Re s ≥ 1`, `‖p^{−s}‖ ≤ 1/p`. Proof path: every prime term on the line is at most `1/p`. -/
lemma norm_prime_cpow_le (s : ℂ) (hσ : 1 ≤ s.re) {p : ℕ} (hp : p.Prime) : ‖(p : ℂ) ^ (-s)‖ ≤ (p : ℝ)⁻¹ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have := norm_cpow_neg s hp0
  rw [Complex.ofReal_natCast] at this
  rw [this]
  exact rpow_neg_le_inv hσ (by exact_mod_cast hp.one_lt.le)

/-- The `k ≥ 2` part: `‖∑_{P<p≤Q} (log (1 − p^{−s})⁻¹ − p^{−s})‖ ≤ 1/P` for `Re s ≥ 1`, `1 ≤ P ≤ Q`.
Proof path: the logarithm of the tail product is its prime sum up to `1/P`. -/
lemma log_tail_sub_le (s : ℂ) (hσ : 1 ≤ s.re) {P Q : ℕ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    ‖∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, (Complex.log (1 - (p : ℂ) ^ (-s))⁻¹ - (p : ℂ) ^ (-s))‖ ≤
      (P : ℝ)⁻¹ := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p ∈ (Finset.Ioc P Q).filter Nat.Prime,
      ‖Complex.log (1 - (p : ℂ) ^ (-s))⁻¹ - (p : ℂ) ^ (-s)‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
    intro p hp
    have hpp := (Finset.mem_filter.1 hp).2
    have hz := norm_prime_cpow_le s hσ hpp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hz2 : ‖(p : ℂ) ^ (-s)‖ ≤ 1 / 2 := hz.trans (by rw [inv_eq_one_div]; gcongr)
    refine (Complex.norm_log_one_sub_inv_sub_self_le (by linarith)).trans ?_
    have hz0 := norm_nonneg ((p : ℂ) ^ (-s))
    have hinv : (1 - ‖(p : ℂ) ^ (-s)‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc ‖(p : ℂ) ^ (-s)‖ ^ 2 * (1 - ‖(p : ℂ) ^ (-s)‖)⁻¹ / 2 ≤ ‖(p : ℂ) ^ (-s)‖ ^ 2 * 2 / 2 := by gcongr
      _ = ‖(p : ℂ) ^ (-s)‖ ^ 2 := by ring
      _ ≤ ((p : ℝ)⁻¹) ^ 2 := by gcongr
      _ = ((p : ℝ) ^ 2)⁻¹ := by rw [inv_pow]
  refine (Finset.sum_le_sum hterm).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => by positivity).trans ?_
  refine (sum_inv_sq_le hP Q hPQ).trans ?_
  have : (0 : ℝ) ≤ (Q : ℝ)⁻¹ := by positivity
  linarith

/-- For primes and `Re s ≥ 1`, `∏_{p∈F} (1 − p^{−s})⁻¹ = exp (∑_{p∈F} log (1 − p^{−s})⁻¹)`.
Proof path: the tail product is the exponential of its logarithm (branch-free: `exp ∘ log = id` off `0`). -/
lemma prod_eq_exp_sum (s : ℂ) (hσ : 1 ≤ s.re) (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) :
    ∏ p ∈ F, (1 - (p : ℂ) ^ (-s))⁻¹ = Complex.exp (∑ p ∈ F, Complex.log (1 - (p : ℂ) ^ (-s))⁻¹) := by
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hz := norm_prime_cpow_le s hσ (hF p hp)
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hF p hp).two_le
  have hz1 : ‖(p : ℂ) ^ (-s)‖ < 1 := hz.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  have hne : (1 - (p : ℂ) ^ (-s)) ≠ 0 := by
    intro h
    have : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 h).symm
    rw [this, norm_one] at hz1; exact lt_irrefl _ hz1
  rw [Complex.exp_log (inv_ne_zero hne)]

/-- The Euler product split at `P`: `(∏_{p≤Q}(1 − p^{−s})⁻¹) · partialDet P s = ∏_{P<p≤Q}(1 − p^{−s})⁻¹`, `P ≤ Q`.
Proof path: `ζ(s) · partialDet P s` is the limit of the tail products. -/
lemma euler_split (s : ℂ) (hσ : 1 ≤ s.re) {P Q : ℕ} (hPQ : P ≤ Q) :
    (∏ p ∈ Nat.primesBelow (Q + 1), (1 - (p : ℂ) ^ (-s))⁻¹) * partialDet P s =
      ∏ p ∈ (Finset.Ioc P Q).filter Nat.Prime, (1 - (p : ℂ) ^ (-s))⁻¹ := by
  set A := (Finset.range (P + 1)).filter Nat.Prime
  set B := (Finset.Ioc P Q).filter Nat.Prime
  have hU : Nat.primesBelow (Q + 1) = A ∪ B := by
    ext n; simp only [Nat.mem_primesBelow, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩; by_cases h : n ≤ P
      · exact Or.inl ⟨by omega, h2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h3⟩, h2⟩) <;> exact ⟨by omega, h2⟩
  have hD : Disjoint A B := by
    rw [Finset.disjoint_left]; intro n hA hB
    simp only [A, B, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hA hB; omega
  have hA0 : ∏ p ∈ A, (1 - (p : ℂ) ^ (-s)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro p hp h
    have hpp := (Finset.mem_filter.1 hp).2
    have hz := norm_prime_cpow_le s hσ hpp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 h).symm
    rw [this, norm_one] at hz
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  rw [hU, Finset.prod_union hD, partialDet, RH.Sections.eulerDet, Finset.prod_inv_distrib]
  field_simp
  exact mul_comm _ _

/-! ### The bound on `Re s > 1` and its extension to `Re s = 1` -/

/-- Given `PNTError` and `t ≠ 0` there is `K` such that for `Im s = t`, `1 < Re s ≤ 2`, `P ≥ 3` and
`δ = K/log P + 1/P ≤ 1`: `‖ζ(s) · partialDet P s − 1‖ ≤ 2δ`.
Proof path: the uniform bound to the right of the line `Re s = 1`, from the prime tail and Mathlib's Euler product. -/
theorem euler_bound_right (hPNT : PNTError) {t : ℝ} (ht : t ≠ 0) :
    ∃ K : ℝ, ∀ s : ℂ, s.im = t → 1 < s.re → s.re ≤ 2 → ∀ P : ℕ, 3 ≤ P →
      K * (Real.log P)⁻¹ + (P : ℝ)⁻¹ ≤ 1 →
        ‖riemannZeta s * partialDet P s - 1‖ ≤ 2 * (K * (Real.log P)⁻¹ + (P : ℝ)⁻¹) := by
  obtain ⟨K, hK⟩ := prime_tail_bound hPNT ht
  refine ⟨K, fun s hs hσ hσ2 P hP hδ => ?_⟩
  have hσ1 : 1 ≤ s.re := hσ.le
  have hbound : ∀ Q : ℕ, P ≤ Q →
      ‖(∏ p ∈ Nat.primesBelow (Q + 1), (1 - (p : ℂ) ^ (-s))⁻¹) * partialDet P s - 1‖ ≤
        2 * (K * (Real.log P)⁻¹ + (P : ℝ)⁻¹) := by
    intro Q hPQ
    rw [euler_split s hσ1 hPQ, prod_eq_exp_sum s hσ1 _ (fun p hp => (Finset.mem_filter.1 hp).2)]
    set L := ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, Complex.log (1 - (p : ℂ) ^ (-s))⁻¹
    have hL : ‖L‖ ≤ K * (Real.log P)⁻¹ + (P : ℝ)⁻¹ := by
      have hsplit : L = ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, (p : ℂ) ^ (-s) +
          ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, (Complex.log (1 - (p : ℂ) ^ (-s))⁻¹ - (p : ℂ) ^ (-s)) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (hK s hs hσ1 hσ2 P Q hP hPQ)
        (log_tail_sub_le s hσ1 (by omega) hPQ))
    exact (Complex.norm_exp_sub_one_le (hL.trans hδ)).trans (by gcongr)
  have hlim : Tendsto (fun Q : ℕ => (∏ p ∈ Nat.primesBelow (Q + 1), (1 - (p : ℂ) ^ (-s))⁻¹) * partialDet P s)
      atTop (𝓝 (riemannZeta s * partialDet P s)) :=
    ((riemannZeta_eulerProduct hσ).comp (tendsto_add_atTop_nat 1)).mul_const _
  exact le_of_tendsto ((hlim.sub_const 1).norm) (eventually_atTop.2 ⟨P, hbound⟩)

/-- `σ ↦ partialDet P (σ + it)` is continuous. Proof path: lets the bound pass from `Re s > 1` to `Re s = 1`. -/
lemma continuous_partialDet (P : ℕ) : Continuous (partialDet P) := by
  unfold partialDet RH.Sections.eulerDet
  refine continuous_finsetProd _ fun p hp => continuous_const.sub (continuous_neg.const_cpow (Or.inl ?_))
  exact_mod_cast (Finset.mem_filter.1 hp).2.ne_zero

/-- The same bound on the line: `‖ζ(1 + it) · partialDet P (1 + it) − 1‖ ≤ 2δ`, `δ = K/log P + 1/P ≤ 1`, `P ≥ 3`.
Proof path: the edge of the top rung, reached by continuity of `ζ` off `s = 1`. -/
theorem euler_bound_line (hPNT : PNTError) {t : ℝ} (ht : t ≠ 0) :
    ∃ K : ℝ, ∀ P : ℕ, 3 ≤ P → K * (Real.log P)⁻¹ + (P : ℝ)⁻¹ ≤ 1 →
      ‖riemannZeta (1 + t * I) * partialDet P (1 + t * I) - 1‖ ≤ 2 * (K * (Real.log P)⁻¹ + (P : ℝ)⁻¹) := by
  obtain ⟨K, hK⟩ := euler_bound_right hPNT ht
  refine ⟨K, fun P hP hδ => ?_⟩
  set F : ℝ → ℂ := fun σ => riemannZeta ((σ : ℂ) + t * I) * partialDet P ((σ : ℂ) + t * I) with hF
  have hc : Continuous fun σ : ℝ => (σ : ℂ) + t * I := continuous_ofReal.add continuous_const
  have hne : ((1 : ℝ) : ℂ) + t * I ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this; exact ht this
  have hFc : ContinuousAt F 1 :=
    (ContinuousAt.comp (f := fun σ : ℝ => (σ : ℂ) + t * I) (x := 1)
        (differentiableAt_riemannZeta hne).continuousAt hc.continuousAt).mul
      (ContinuousAt.comp (f := fun σ : ℝ => (σ : ℂ) + t * I) (x := 1)
        (continuous_partialDet P).continuousAt hc.continuousAt)
  have hT : Tendsto F (𝓝[>] 1) (𝓝 (F 1)) := hFc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ σ in 𝓝[>] (1 : ℝ), ‖F σ - 1‖ ≤ 2 * (K * (Real.log P)⁻¹ + (P : ℝ)⁻¹) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with σ hσ
    exact hK _ (by simp) (by simpa using hσ.1) (by simpa using hσ.2.le) P hP hδ
  have := le_of_tendsto ((hT.sub_const 1).norm) hev
  simpa [hF] using this

/-! ### The line -/

/-- **The Euler half of Ward convergence on the line:** given `PNTError`, for `t ≠ 0`,
`ζ(1 + it) ∏_{p≤P}(1 − p^{−1−it}) → 1`.
Proof path: the line `Re s = 1` of the Ward route, the edge of the top rung. -/
theorem euler_line_tendsto (hPNT : PNTError) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun P : ℕ => riemannZeta (1 + t * I) * partialDet P (1 + t * I)) atTop (𝓝 1) := by
  obtain ⟨K, hK⟩ := euler_bound_line hPNT ht
  have hδ : Tendsto (fun P : ℕ => K * (Real.log P)⁻¹ + (P : ℝ)⁻¹) atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_mul K
    have h2 := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using h1.add h2
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm : (0 : ℝ) < min 1 (ε / 3) := lt_min one_pos (by linarith)
  filter_upwards [hδ.eventually (gt_mem_nhds hm), eventually_ge_atTop 3] with P hP h3
  rw [dist_eq_norm]
  have hle := hK P h3 (hP.le.trans (min_le_left _ _))
  have := min_le_right 1 (ε / 3)
  linarith

/-- **Ward convergence on the line, any correction:** given `PNTError` and `t ≠ 0`, if `W P (1 + it) → 1` then
`ζ(1 + it) ∏_{p≤P}(1 − p^{−1−it}) W P (1 + it) → 1`.
Proof path: the line `Re s = 1` of the Ward route, the edge of the top rung, for any Ward factor tending to `1`. -/
theorem corrected_line_tendsto (hPNT : PNTError) {t : ℝ} (ht : t ≠ 0) (W : ℕ → ℂ → ℂ)
    (hW : Tendsto (fun P => W P (1 + t * I)) atTop (𝓝 1)) :
    Tendsto (fun P : ℕ => riemannZeta (1 + t * I) * partialDet P (1 + t * I) * W P (1 + t * I)) atTop (𝓝 1) := by
  simpa using (euler_line_tendsto hPNT ht).mul hW

end RH.BlowupReader.Line

#print axioms RH.BlowupReader.Line.one_le_log
#print axioms RH.BlowupReader.Line.norm_cpow_neg
#print axioms RH.BlowupReader.Line.rpow_neg_le_inv
#print axioms RH.BlowupReader.Line.cpow_cont
#print axioms RH.BlowupReader.Line.hasDerivAt_wt
#print axioms RH.BlowupReader.Line.wtD_cont
#print axioms RH.BlowupReader.Line.hh_cont
#print axioms RH.BlowupReader.Line.g_cont
#print axioms RH.BlowupReader.Line.integral_g_le
#print axioms RH.BlowupReader.Line.main_identity
#print axioms RH.BlowupReader.Line.norm_wt_mul_le
#print axioms RH.BlowupReader.Line.norm_hh_le
#print axioms RH.BlowupReader.Line.main_bound
#print axioms RH.BlowupReader.Line.norm_wtD_le
#print axioms RH.BlowupReader.Line.norm_wtD_mul_le
#print axioms RH.BlowupReader.Line.norm_wt_mul_err_le
#print axioms RH.BlowupReader.Line.sum_cθ
#print axioms RH.BlowupReader.Line.prime_sum_abel
#print axioms RH.BlowupReader.Line.prime_tail_bound
#print axioms RH.BlowupReader.Line.sum_inv_sq_le
#print axioms RH.BlowupReader.Line.norm_prime_cpow_le
#print axioms RH.BlowupReader.Line.log_tail_sub_le
#print axioms RH.BlowupReader.Line.prod_eq_exp_sum
#print axioms RH.BlowupReader.Line.euler_split
#print axioms RH.BlowupReader.Line.euler_bound_right
#print axioms RH.BlowupReader.Line.continuous_partialDet
#print axioms RH.BlowupReader.Line.euler_bound_line
#print axioms RH.BlowupReader.Line.euler_line_tendsto
#print axioms RH.BlowupReader.Line.corrected_line_tendsto

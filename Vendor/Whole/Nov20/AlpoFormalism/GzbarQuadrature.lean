-- MOVED from intake/raw/plans_2026-11-20/alpo_formalism/GzbarQuadrature.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov20.GzDoor
import Vendor.Nov15.DilationDoor

/-!
# GzbarQuadrature — the dilation average of `Gz`, its quadratures, and their one-sided doors

`Gz(x) = Σ_{n≤x} Λ(n)(x/n − 1) − x log x + (1 + γ)x` (`RH.GzDoor.Gz`). Here:
* `Gz` is `24`-Lipschitz on `[1/2, ∞)` with `|Gz t| ≤ 24 t` (`gz_lipschitz`), from Mertens's bounds
  `log y − 1 − log 2 ≤ Σ_{n≤y} Λ(n)/n ≤ log y + log 4 + 4` (`Amer_bounds`) and Chebyshev's `ψ(y) ≤ (log 4 + 4) y`;
* the dilation average `Gzbar(x) = ∫₁² u Gz(x/u) du` and the weighted sample sum `wavg`; a sample sum with
  points within `η x` of `x` is within `48 η x` of `Gz x` (`sample_average_approx`); the right Riemann sum with `m`
  points is within `72 x/m` of `Gzbar x` (`riemann_sum_approx`);
* the Landau door for `Gzbar`: its transform is that of `Gz` times `W(s) = ∫₁² u^{1−s} du = (2^{2−s} − 1)/(2 − s)`,
  zero-free for `Re s < 2` (`tailMellin_rbar`, `Wm_ne_zero`), so a one-sided bound `s₀ Gzbar(x) ≤ C x^{θ+ε}` gives
  `ζ(s) ≠ 0` for `Re s > max θ ½` (`zeta_ne_zero_of_Gzbar_eps`) and RH at `θ = ½`; the range `x/u < 1` (only `x < 2`) is
  handled by the reader `rbar`, which uses `Gint` cut off below `1`, agrees with `Gzbar(x) x^{−1/2}` for `x > 2`, and is
  bounded on bounded sets;
* the quadrature door: the same conclusion from a one-sided bound on the Riemann sum with `m ≥ x^{1−θ−ε}` points
  (`zeta_ne_zero_of_quadrature`, `riemannHypothesis_of_quadrature`: about `√x` points at `θ = ½`).
These are the statements `GzLipschitz`, `SampleAverageApprox`, `RiemannSumApprox`, `ZetaLandauBar(Eps)` of the
alpo.ge tree's `Formalism/StatementU.lean` on our objects; its doors are stated for `θ < Re s`, ours for `max θ ½ < Re s`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.GzBar

open MeasureTheory Set Filter Topology Finset
open RH.GzDoor
open scoped ArithmeticFunction

/-- `A(y) = Σ_{n ≤ y} Λ(n)/n`. On the proof path it is the slope of `Sz`, bounded by Mertens. -/
def Amer (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (Λ n : ℝ) / n

/-- `Sz y = y A(y) − ψ(y)`. On the proof path it writes `Gz y / y` through Mertens's sum. -/
theorem Sz_eq_mul_sub (y : ℝ) : Sz y = y * Amer y - cheb y := by
  unfold Sz Amer cheb
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- `A(y) = 0` for `y < 1`. -/
theorem Amer_of_lt_one {y : ℝ} (hy : y < 1) : Amer y = 0 := by
  unfold Amer
  rw [Nat.floor_eq_zero.2 hy]
  simp

/-- Chebyshev: `ψ(y) ≤ (log 4 + 4) y` for `y ≥ 0`. On the proof path it bounds `ψ/y` in `Gz y / y`. -/
theorem cheb_le (y : ℝ) (hy : 0 ≤ y) : cheb y ≤ (Real.log 4 + 4) * y := by
  have h := Chebyshev.psi_le_const_mul_self hy
  have he : cheb y = Chebyshev.psi y := by
    unfold cheb Chebyshev.psi
    rfl
  rw [he]; exact h

/-- `log n! = Σ_{d ≤ n} Λ(d) ⌊n/d⌋`. On the proof path it is the source of Mertens's bounds. -/
theorem log_factorial_eq (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) * ((n / d : ℕ) : ℝ) := by
  have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (Λ : ArithmeticFunction ℝ) n
  rw [ArithmeticFunction.vonMangoldt_mul_zeta] at h
  rw [show Finset.Icc 1 n = Finset.Ioc 0 n from rfl, ← h]
  simp only [ArithmeticFunction.log_apply]
  clear h
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le k), ← ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), add_comm]

/-- `log n! ≤ n log n`. -/
theorem log_factorial_le_mul (n : ℕ) : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  have h1 : ((n.factorial : ℕ) : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow n
  have := Real.log_le_log (by positivity) h1
  rw [Nat.cast_pow, Real.log_pow] at this
  exact this

/-- `n log n − n ≤ log n!`. -/
theorem mul_log_sub_le_log_factorial (n : ℕ) : n * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  have hn : (0 : ℝ) < n := by exact_mod_cast h
  have h1 := Real.pow_div_factorial_le_exp (n : ℝ) hn.le n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h2
  linarith

/-- `log n! ≤ n A(n) ≤ log n! + ψ(n)`. On the proof path it is Mertens's sandwich. -/
theorem nat_mul_Amer_bounds (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ n * Amer n ∧ n * Amer n ≤ Real.log (n.factorial : ℝ) + cheb n := by
  have hfl : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  have hA : (n : ℝ) * Amer n = ∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) * ((n : ℝ) / d) := by
    unfold Amer
    rw [hfl, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    ring
  have hc : cheb n = ∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) := by unfold cheb; rw [hfl]
  rw [hA, hc, log_factorial_eq, ← sum_add_distrib]
  constructor
  · refine sum_le_sum fun d hd => ?_
    exact mul_le_mul_of_nonneg_left (Nat.cast_div_le) ArithmeticFunction.vonMangoldt_nonneg
  · refine sum_le_sum fun d hd => ?_
    have h1 := Nat.lt_floor_add_one ((n : ℝ) / d)
    rw [Nat.floor_div_natCast, Nat.floor_natCast] at h1
    have := mul_le_mul_of_nonneg_left h1.le (ArithmeticFunction.vonMangoldt_nonneg (n := d))
    linarith

/-- Mertens: `log y − 1 − log 2 ≤ A(y) ≤ log y + log 4 + 4` for `y ≥ 1`. On the proof path they bound the slope of
`Gz`. -/
theorem Amer_bounds {y : ℝ} (hy : 1 ≤ y) :
    Real.log y - 1 - Real.log 2 ≤ Amer y ∧ Amer y ≤ Real.log y + (Real.log 4 + 4) := by
  set n := ⌊y⌋₊ with hn
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hy)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hny : (n : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy2 : y < 2 * n := by
    have := Nat.lt_floor_add_one y
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hAn : Amer y = Amer n := by unfold Amer; rw [Nat.floor_natCast]
  obtain ⟨h1, h2⟩ := nat_mul_Amer_bounds n
  have hl1 := log_factorial_le_mul n
  have hl2 := mul_log_sub_le_log_factorial n
  have hcn := cheb_le n hnpos.le
  have hlogn : Real.log n ≤ Real.log y := Real.log_le_log hnpos hny
  have hlogy : Real.log y ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) hnpos.ne']
    exact Real.log_le_log (by linarith) hy2.le
  rw [hAn]
  constructor
  · have : Real.log n - 1 ≤ Amer n := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_left hc hnpos
      nlinarith
    linarith
  · have : Amer n ≤ Real.log n + (Real.log 4 + 4) := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_left hc hnpos
      nlinarith
    linarith

/-- `Gz y = y (A(y) − ψ(y)/y − log y + 1 + γ)` for `y > 0`. -/
theorem Gz_div_eq {y : ℝ} (hy : 0 < y) :
    Gz y = y * (Amer y - cheb y / y - Real.log y + (1 + Real.eulerMascheroniConstant)) := by
  unfold Gz
  rw [Sz_eq_mul_sub]
  field_simp

/-- `log 2 < 1`. -/
theorem log_two_lt_one : Real.log 2 < 1 := by
  have := Real.log_two_lt_d9; linarith

/-- `log 4 < 2`. -/
theorem log_four_lt_two : Real.log 4 < 2 := by
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [this]; linarith [log_two_lt_one]

/-- `0 ≤ γ < 1`. -/
theorem gamma_bounds : 0 ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < 1 :=
  ⟨by linarith [Real.one_half_lt_eulerMascheroniConstant], by linarith [Real.eulerMascheroniConstant_lt_two_thirds]⟩

/-- `|Gz y| ≤ 8 y` for `y ≥ 1/2`. On the proof path it is the size bound of the Lipschitz statement. -/
theorem abs_Gz_le {y : ℝ} (hy : 1 / 2 ≤ y) : |Gz y| ≤ 8 * y := by
  have hy0 : 0 < y := by linarith
  have hg := gamma_bounds
  rw [Gz_div_eq hy0, abs_mul, abs_of_pos hy0, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hy0.le
  rw [abs_le]
  rcases lt_or_ge y 1 with h1 | h1
  · rw [Amer_of_lt_one h1]
    have hc : cheb y = 0 := by
      unfold cheb; rw [Nat.floor_eq_zero.2 h1]; simp
    rw [hc]
    have hl1 : Real.log y < 0 := Real.log_neg hy0 h1
    have hl2 : -Real.log 2 ≤ Real.log y := by
      have := Real.log_le_log (by norm_num) hy
      rwa [one_div, Real.log_inv] at this
    have := log_two_lt_one
    constructor <;> simp <;> linarith
  · obtain ⟨hA1, hA2⟩ := Amer_bounds h1
    have hc1 : 0 ≤ cheb y / y := div_nonneg (cheb_nonneg y) hy0.le
    have hc2 : cheb y / y ≤ Real.log 4 + 4 := by
      rw [div_le_iff₀ hy0]; exact cheb_le y hy0.le
    have := log_two_lt_one
    have := log_four_lt_two
    constructor <;> linarith

/-- `Sz y = Σ_{n ≤ N} Λ(n) max(y/n − 1, 0)` for `N ≥ ⌊y⌋`. -/
theorem Sz_eq_sum_max (y : ℝ) {N : ℕ} (hN : ⌊y⌋₊ ≤ N) (hy : 0 ≤ y) :
    Sz y = ∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * max (y / n - 1) 0 := by
  unfold Sz
  have h1 : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (Λ n : ℝ) * (y / n - 1) = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (Λ n : ℝ) * max (y / n - 1) 0 := by
    refine sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy).1 (Finset.mem_Icc.1 hn).2
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have : 0 ≤ y / n - 1 := by rw [sub_nonneg, le_div_iff₀ hnpos]; linarith
    rw [max_eq_left this]
  rw [h1]
  refine sum_subset (Finset.Icc_subset_Icc le_rfl hN) (fun n hn hn' => ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hlt : ⌊y⌋₊ < n := by
    by_contra hc; push Not at hc; exact hn' (Finset.mem_Icc.2 ⟨hn1, hc⟩)
  have hyn : y < n := (Nat.floor_lt hy).1 hlt
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have : y / n - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hnpos]; exact hyn.le
  rw [max_eq_right this, mul_zero]

/-- `(t' − t) A(t) ≤ Sz t' − Sz t ≤ (t' − t) A(t')` for `0 ≤ t ≤ t'`. On the proof path it is the slope of `Sz`
between two points. -/
theorem Sz_sub_bounds {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') :
    (t' - t) * Amer t ≤ Sz t' - Sz t ∧ Sz t' - Sz t ≤ (t' - t) * Amer t' := by
  set N := ⌊t'⌋₊
  have hN : ⌊t⌋₊ ≤ N := Nat.floor_le_floor htt
  rw [Sz_eq_sum_max t' le_rfl (ht.trans htt), Sz_eq_sum_max t hN ht, ← sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.Icc 1 N, (n : ℝ) ≤ t' → ((Λ n : ℝ) * max (t' / n - 1) 0 - (Λ n : ℝ) * max (t / n - 1) 0)
      ≤ (t' - t) * ((Λ n : ℝ) / n) ∧
      (if (n : ℝ) ≤ t then (t' - t) * ((Λ n : ℝ) / n) else 0) ≤
        ((Λ n : ℝ) * max (t' / n - 1) 0 - (Λ n : ℝ) * max (t / n - 1) 0) := by
    intro n hn hnt'
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hL := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have hd : t' / n - t / n = (t' - t) / n := by ring
    have hdd : t / n ≤ t' / n := div_le_div_of_nonneg_right htt hnpos.le
    have heq : (t' - t) * ((Λ n : ℝ) / n) = (Λ n : ℝ) * ((t' - t) / n) := by ring
    rw [heq, ← mul_sub]
    constructor
    · refine mul_le_mul_of_nonneg_left ?_ hL
      rw [← hd]
      rcases le_total (t / n - 1) 0 with h | h <;> rcases le_total (t' / n - 1) 0 with h' | h' <;>
        simp only [max_eq_left, max_eq_right, h, h'] <;> linarith
    · split_ifs with hnt
      · refine mul_le_mul_of_nonneg_left ?_ hL
        have h1 : 0 ≤ t / n - 1 := by rw [sub_nonneg, le_div_iff₀ hnpos]; linarith
        have h2 : 0 ≤ t' / n - 1 := by linarith
        rw [max_eq_left h1, max_eq_left h2, ← hd]; ring_nf; rfl
      · refine mul_nonneg hL (sub_nonneg.2 (max_le_max (by linarith) le_rfl))
  have hmemN : ∀ n ∈ Finset.Icc 1 N, (n : ℝ) ≤ t' := fun n hn =>
    (Nat.le_floor_iff (ht.trans htt)).1 (Finset.mem_Icc.1 hn).2
  constructor
  · have hA : (t' - t) * Amer t = ∑ n ∈ Finset.Icc 1 N, (if (n : ℝ) ≤ t then (t' - t) * ((Λ n : ℝ) / n) else 0) := by
      unfold Amer
      rw [← sum_filter, mul_sum]
      refine (sum_congr ?_ fun _ _ => rfl)
      ext n
      simp only [mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        have h2' : (n : ℝ) ≤ t := (Nat.le_floor_iff ht).1 h2
        exact ⟨⟨h1, h2.trans hN⟩, h2'⟩
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, Nat.le_floor h2⟩
    rw [hA]
    exact sum_le_sum fun n hn => (hterm n hn (hmemN n hn)).2
  · unfold Amer
    rw [mul_sum]
    exact sum_le_sum fun n hn => (hterm n hn (hmemN n hn)).1

/-- `(t' − t)(log t + 1) ≤ t' log t' − t log t ≤ (t' − t)(log t' + 1)` for `0 < t ≤ t'`. -/
theorem mul_log_sub_bounds {t t' : ℝ} (ht : 0 < t) (htt : t ≤ t') :
    (t' - t) * (Real.log t + 1) ≤ t' * Real.log t' - t * Real.log t ∧
      t' * Real.log t' - t * Real.log t ≤ (t' - t) * (Real.log t' + 1) := by
  have ht' : 0 < t' := lt_of_lt_of_le ht htt
  have hq : 0 < t' / t := div_pos ht' ht
  have hl : Real.log t' - Real.log t = Real.log (t' / t) := (Real.log_div ht'.ne' ht.ne').symm
  have h1 := Real.log_le_sub_one_of_pos hq
  have h2 := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at h2
  have e1 : t * (t' / t - 1) = t' - t := by field_simp
  have e2 : t' * (1 - t / t') = t' - t := by field_simp
  constructor
  · have := mul_le_mul_of_nonneg_left h2 ht'.le
    rw [e2, ← hl] at this
    nlinarith
  · have := mul_le_mul_of_nonneg_left h1 ht.le
    rw [e1, ← hl] at this
    nlinarith

/-- For `1/2 ≤ t ≤ t' ≤ 2t`, `|Gz t' − Gz t| ≤ 8 (t' − t)`. On the proof path it is the local half of the Lipschitz
bound. -/
theorem Gz_sub_le_local {t t' : ℝ} (ht : 1 / 2 ≤ t) (htt : t ≤ t') (ht2 : t' ≤ 2 * t) :
    |Gz t' - Gz t| ≤ 8 * (t' - t) := by
  have ht0 : 0 < t := by linarith
  have ht'0 : 0 < t' := by linarith
  obtain ⟨hS1, hS2⟩ := Sz_sub_bounds ht0.le htt
  obtain ⟨hL1, hL2⟩ := mul_log_sub_bounds ht0 htt
  have hg := gamma_bounds
  have hd : 0 ≤ t' - t := by linarith
  have hlogq : Real.log t' - Real.log t ≤ Real.log 2 := by
    rw [← Real.log_div ht'0.ne' ht0.ne']
    exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ ht0]; linarith)
  have hlt := Real.log_le_log ht0 htt
  have l2 := log_two_lt_one
  have l4 := log_four_lt_two
  -- upper: A(t') − log t ≤ 7
  have hup : Amer t' - Real.log t ≤ 7 := by
    rcases lt_or_ge t' 1 with h | h
    · rw [Amer_of_lt_one h]
      have : -Real.log 2 ≤ Real.log t := by
        have := Real.log_le_log (by norm_num) ht
        rwa [one_div, Real.log_inv] at this
      linarith
    · have := (Amer_bounds h).2; linarith
  have hlo : -3 ≤ Amer t - Real.log t' := by
    rcases lt_or_ge t 1 with h | h
    · rw [Amer_of_lt_one h]
      have : Real.log t' ≤ Real.log 2 := Real.log_le_log ht'0 (by linarith)
      linarith
    · have := (Amer_bounds h).1; linarith
  have e : Gz t' - Gz t = (Sz t' - Sz t) - (t' * Real.log t' - t * Real.log t)
      + (1 + Real.eulerMascheroniConstant) * (t' - t) := by unfold Gz; ring
  rw [e, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlo hd]
  · nlinarith [mul_le_mul_of_nonneg_left hup hd]

/-- **`Gz` is Lipschitz.** For `t, t' ≥ 1/2`, `|Gz t| ≤ 24 t` and `|Gz t − Gz t'| ≤ 24 |t − t'|`. On the proof path it
carries every quadrature of `Gz`: sample sums and Riemann sums of its dilation average. -/
theorem gz_lipschitz : ∀ t t' : ℝ, 1 / 2 ≤ t → 1 / 2 ≤ t' →
    |Gz t| ≤ 24 * t ∧ |Gz t - Gz t'| ≤ 24 * |t - t'| := by
  have key : ∀ t t' : ℝ, 1 / 2 ≤ t → t ≤ t' → |Gz t' - Gz t| ≤ 24 * (t' - t) := by
    intro t t' ht htt
    rcases le_or_gt t' (2 * t) with h | h
    · have := Gz_sub_le_local ht htt h
      linarith
    · have h1 := abs_Gz_le ht
      have h2 := abs_Gz_le (ht.trans htt)
      calc |Gz t' - Gz t| ≤ |Gz t'| + |Gz t| := abs_sub _ _
        _ ≤ 8 * t' + 8 * t := by linarith
        _ ≤ 24 * (t' - t) := by linarith
  intro t t' ht ht'
  refine ⟨by linarith [abs_Gz_le ht], ?_⟩
  rcases le_total t t' with h | h
  · rw [abs_sub_comm, abs_of_nonpos (by linarith : t - t' ≤ 0)]
    have := key t t' ht h; linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ t - t')]
    exact key t' t ht' h

/-! ## The dilation average and its quadratures -/

/-- The dilation average `Gzbar(x) = ∫₁² u Gz(x/u) du`. On the proof path it is the averaged reader whose one-sided
bound the doors below read. -/
def Gzbar (x : ℝ) : ℝ := ∫ u in (1 : ℝ)..2, u * Gz (x / u)

/-- The weighted sample sum `Σ_j ω_j (x / x_j) f(x_j)`. On the proof path it is the finite quadrature fed to the
doors. -/
def wavg {m : ℕ} (xs ω : Fin m → ℝ) (x : ℝ) (f : ℝ → ℝ) : ℝ := ∑ j, ω j * (x / xs j) * f (xs j)

/-- **Sample sums near `x`.** For `x ≥ 1`, weights `ω ≥ 0` summing to `1`, points `x_j ∈ [x/2, x]` with
`|x_j/x − 1| ≤ η`: `|wavg − Gz x| ≤ 48 η x`. On the proof path it compares a sampled sum with `Gz` itself. -/
theorem sample_average_approx : ∀ (m : ℕ) (xs ω : Fin m → ℝ) (x η : ℝ), 1 ≤ x → (∀ j, 0 ≤ ω j) →
    ∑ j, ω j = 1 → (∀ j, x / 2 ≤ xs j ∧ xs j ≤ x) → (∀ j, |xs j / x - 1| ≤ η) →
    |wavg xs ω x Gz - Gz x| ≤ 48 * η * x := by
  intro m xs ω x η hx hω hsum hxs hη
  have hx0 : 0 < x := by linarith
  have e : wavg xs ω x Gz - Gz x = ∑ j, ω j * ((x / xs j) * Gz (xs j) - Gz x) := by
    unfold wavg
    have h1 : ∑ j, ω j * ((x / xs j) * Gz (xs j) - Gz x)
        = ∑ j, ω j * (x / xs j) * Gz (xs j) - ∑ j, ω j * Gz x := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, ← Finset.sum_mul, hsum, one_mul]
  have hterm : ∀ j, |ω j * ((x / xs j) * Gz (xs j) - Gz x)| ≤ ω j * (48 * η * x) := by
    intro j
    obtain ⟨h1, h2⟩ := hxs j
    have hy : 1 / 2 ≤ xs j := by linarith
    have hy0 : 0 < xs j := by linarith
    rw [abs_mul, abs_of_nonneg (hω j)]
    refine mul_le_mul_of_nonneg_left ?_ (hω j)
    have hd : |xs j - x| ≤ η * x := by
      have := hη j
      rw [show xs j / x - 1 = (xs j - x) / x by field_simp, abs_div, abs_of_pos hx0, div_le_iff₀ hx0] at this
      exact this
    obtain ⟨hG, hL⟩ := gz_lipschitz (xs j) x hy (by linarith)
    have e2 : (x / xs j) * Gz (xs j) - Gz x = ((x - xs j) / xs j) * Gz (xs j) + (Gz (xs j) - Gz x) := by
      field_simp; ring
    rw [e2]
    have hA : |((x - xs j) / xs j) * Gz (xs j)| ≤ 24 * η * x := by
      rw [abs_mul, abs_div, abs_of_pos hy0, abs_sub_comm]
      have hη0 : 0 ≤ η * x := (abs_nonneg _).trans hd
      calc |xs j - x| / xs j * |Gz (xs j)| ≤ (η * x) / xs j * (24 * xs j) :=
            mul_le_mul (div_le_div_of_nonneg_right hd hy0.le) hG (abs_nonneg _) (div_nonneg hη0 hy0.le)
        _ = 24 * η * x := by field_simp
    have hB : |Gz (xs j) - Gz x| ≤ 24 * η * x := by
      calc _ ≤ 24 * |xs j - x| := hL
        _ ≤ 24 * (η * x) := by gcongr
        _ = 24 * η * x := by ring
    calc _ ≤ |((x - xs j) / xs j) * Gz (xs j)| + |Gz (xs j) - Gz x| := abs_add_le _ _
      _ ≤ 24 * η * x + 24 * η * x := add_le_add hA hB
      _ = 48 * η * x := by ring
  rw [e]
  calc _ ≤ ∑ j, |ω j * ((x / xs j) * Gz (xs j) - Gz x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ω j * (48 * η * x) := Finset.sum_le_sum fun j _ => hterm j
    _ = 48 * η * x := by rw [← Finset.sum_mul, hsum, one_mul]

/-- `Gz` is continuous on `[1/2, ∞)`. -/
theorem continuousOn_Gz : ContinuousOn Gz (Ici (1 / 2 : ℝ)) := by
  have h : LipschitzOnWith (24 : NNReal) Gz (Ici (1 / 2)) := LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => by
    rw [Real.dist_eq, Real.dist_eq]; push_cast; exact (gz_lipschitz t t' ht ht').2
  exact h.continuousOn

/-- For `x ≥ 1`, `u ↦ u Gz(x/u)` is `72 x`-Lipschitz on `[1, 2]`. On the proof path it bounds the Riemann sum's
error. -/
theorem dil_lip {x u v : ℝ} (hx : 1 ≤ x) (hu : u ∈ Icc (1 : ℝ) 2) (hv : v ∈ Icc (1 : ℝ) 2) :
    |u * Gz (x / u) - v * Gz (x / v)| ≤ 72 * x * |u - v| := by
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hx0 : 0 < x := by linarith
  have hxu : 1 / 2 ≤ x / u := by rw [le_div_iff₀ hu0]; linarith
  have hxv : 1 / 2 ≤ x / v := by rw [le_div_iff₀ hv0]; linarith
  obtain ⟨hG, hL⟩ := gz_lipschitz (x / u) (x / v) hxu hxv
  have e : u * Gz (x / u) - v * Gz (x / v) = (u - v) * Gz (x / u) + v * (Gz (x / u) - Gz (x / v)) := by ring
  have hq : |x / u - x / v| ≤ x * |u - v| := by
    rw [div_sub_div _ _ hu0.ne' hv0.ne', abs_div, abs_of_pos (mul_pos hu0 hv0), div_le_iff₀ (mul_pos hu0 hv0),
      show x * v - u * x = x * (v - u) by ring, abs_mul, abs_of_pos hx0, abs_sub_comm]
    have : 1 ≤ u * v := by nlinarith
    exact le_mul_of_one_le_right (by positivity) this
  have hGu : |Gz (x / u)| ≤ 24 * x := hG.trans (by gcongr; exact div_le_self hx0.le hu1)
  rw [e]
  calc _ ≤ |(u - v) * Gz (x / u)| + |v * (Gz (x / u) - Gz (x / v))| := abs_add_le _ _
    _ = |u - v| * |Gz (x / u)| + v * |Gz (x / u) - Gz (x / v)| := by rw [abs_mul, abs_mul, abs_of_pos hv0]
    _ ≤ |u - v| * (24 * x) + 2 * (24 * (x * |u - v|)) := by
        gcongr
        exact hL.trans (by gcongr)
    _ = 72 * x * |u - v| := by ring

/-- **The Riemann sum of `Gzbar`.** For `m > 0`, `x ≥ 1`, the right Riemann sum with samples `x/(1 + (j+1)/m)` and
weights `1/m` is within `72 x/m` of `Gzbar x`. On the proof path it moves a bound on the sum to `Gzbar`. -/
theorem riemann_sum_approx : ∀ (m : ℕ) (x : ℝ), 0 < m → 1 ≤ x →
    |wavg (fun j : Fin m => x / (1 + ((j : ℕ) + 1 : ℝ) / m)) (fun _ => (1 : ℝ) / m) x Gz - Gzbar x|
      ≤ 72 * x / m := by
  intro m x hm hx
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set a : ℕ → ℝ := fun k => 1 + (k : ℝ) / m with ha
  set f : ℝ → ℝ := fun u => u * Gz (x / u) with hf
  have hcont : ContinuousOn f (Icc 1 2) := by
    refine continuousOn_id.mul (continuousOn_Gz.comp (continuousOn_const.div continuousOn_id
      (fun u hu => by have := hu.1; positivity)) ?_)
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    show 1 / 2 ≤ x / u
    rw [le_div_iff₀ hu0]; linarith [hu.2]
  have hak : ∀ k ≤ m, a k ∈ Icc (1 : ℝ) 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
    have h1 : 0 ≤ (k : ℝ) / m := by positivity
    have h2 : (k : ℝ) / m ≤ 1 := by rw [div_le_one hm0]; exact hk'
    exact ⟨by simp only [ha]; linarith, by simp only [ha]; linarith⟩
  have hint : ∀ k < m, IntervalIntegrable f volume (a k) (a (k + 1)) := fun k hk =>
    (hcont.mono (uIcc_subset_Icc (hak k hk.le) (hak (k + 1) hk))).intervalIntegrable
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have h0 : a 0 = 1 := by simp [ha]
  have hmm : a m = 2 := by simp only [ha]; rw [div_self hm0.ne']; norm_num
  rw [h0, hmm] at hsum
  have hw : wavg (fun j : Fin m => x / (1 + ((j : ℕ) + 1 : ℝ) / m)) (fun _ => (1 : ℝ) / m) x Gz
      = ∑ k ∈ Finset.range m, (1 / (m : ℝ)) * f (a (k + 1)) := by
    unfold wavg
    rw [Fin.sum_univ_eq_sum_range (fun k => (1 : ℝ) / m * (x / (x / (1 + ((k : ℝ) + 1) / m))) *
      Gz (x / (1 + ((k : ℝ) + 1) / m))) m]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hf, ha]
    push_cast
    have : (0 : ℝ) < 1 + ((k : ℝ) + 1) / m := by positivity
    field_simp
  unfold Gzbar
  rw [hw, ← hsum, ← Finset.sum_sub_distrib]
  have hpiece : ∀ k ∈ Finset.range m,
      |(1 / (m : ℝ)) * f (a (k + 1)) - ∫ u in a k..a (k + 1), f u| ≤ 72 * x / m / m := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have hab : a (k + 1) - a k = 1 / m := by simp only [ha]; push_cast; ring
    have hle : a k ≤ a (k + 1) := by have := one_div_pos.2 hm0; linarith
    have hc : (1 / (m : ℝ)) * f (a (k + 1)) = ∫ _ in a k..a (k + 1), f (a (k + 1)) := by
      rw [intervalIntegral.integral_const, hab, smul_eq_mul]
    rw [hc, ← intervalIntegral.integral_sub intervalIntegrable_const (hint k hk')]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1))
      (f := fun u => f (a (k + 1)) - f u) (C := 72 * x / m) (fun u hu => by
        rw [uIoc_of_le hle] at hu
        rw [Real.norm_eq_abs]
        have hu' : u ∈ Icc (1 : ℝ) 2 := ⟨(hak k hk'.le).1.trans hu.1.le, hu.2.trans (hak (k + 1) hk').2⟩
        calc _ ≤ 72 * x * |a (k + 1) - u| := dil_lip hx (hak (k + 1) hk') hu'
          _ ≤ 72 * x * (1 / m) := by
              gcongr
              rw [abs_of_nonneg (by linarith [hu.2])]; linarith [hu.1]
          _ = 72 * x / m := by ring)
    rw [Real.norm_eq_abs, hab, abs_of_pos (one_div_pos.2 hm0)] at hb
    calc _ ≤ 72 * x / m * (1 / m) := hb
      _ = 72 * x / m / m := by ring
  calc _ ≤ ∑ k ∈ Finset.range m, |(1 / (m : ℝ)) * f (a (k + 1)) - ∫ u in a k..a (k + 1), f u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range m, 72 * x / m / m := Finset.sum_le_sum hpiece
    _ = 72 * x / m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

/-! ## The Landau door for the dilation average -/

open RH.Collab.Mellin DesertTargetAudit.V305 RH.OneSided

/-- `Gint` cut off below `1`. On the proof path it makes the reader's transform exactly `W · M[Gz]`. -/
def G1 (y : ℝ) : ℝ := if 1 < y then Gint y else 0

/-- `∫₁² u G1(x/u) du`, equal to `Gzbar x` for `x > 2`. -/
def Ibar (x : ℝ) : ℝ := ∫ u in (1 : ℝ)..2, u * G1 (x / u)

/-- The averaged reader `Ibar(x) x^{−1/2}` in the Mellin normalisation of the Landau step. -/
def rbar (x : ℝ) : ℝ := Ibar x * x ^ (-(1 / 2 : ℝ))

/-- The multiplier `W(s) = ∫₁² u · u^{−s} du`. On the proof path it is the factor the average puts on the transform
of `Gz`. -/
def Wm (s : ℂ) : ℂ := dilMult (fun u => u) 2 (-s)

/-- `G1` is measurable. -/
theorem measurable_G1 : Measurable G1 :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) continuous_Gint.measurable measurable_const

/-- `|G1 y| ≤ 3 y²`. -/
theorem abs_G1_le (y : ℝ) : |G1 y| ≤ 3 * y ^ 2 := by
  unfold G1
  split_ifs with h
  · exact abs_Gint_le h.le
  · simp; positivity

/-- `|u G1(x/u)| ≤ 6 x²` for `u ∈ [1, 2]`. -/
theorem abs_mul_G1_le {x u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) : |u * G1 (x / u)| ≤ 6 * x ^ 2 := by
  have hu0 : 0 < u := by linarith
  rw [abs_mul, abs_of_pos hu0]
  have h1 := abs_G1_le (x / u)
  have h2 : (x / u) ^ 2 ≤ x ^ 2 := by
    rw [div_pow]; exact div_le_self (sq_nonneg x) (by nlinarith)
  calc u * |G1 (x / u)| ≤ 2 * (3 * x ^ 2) := by
        apply mul_le_mul hu2 (h1.trans (by linarith)) (abs_nonneg _) (by norm_num)
    _ = 6 * x ^ 2 := by ring

/-- `|Ibar x| ≤ 6 x²`. -/
theorem abs_Ibar_le (x : ℝ) : |Ibar x| ≤ 6 * x ^ 2 := by
  unfold Ibar
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 2)
    (f := fun u => u * G1 (x / u)) (C := 6 * x ^ 2) (fun u hu => by
      rw [uIoc_of_le (by norm_num)] at hu
      rw [Real.norm_eq_abs]
      exact abs_mul_G1_le hu.1.le hu.2)
  rw [Real.norm_eq_abs] at h
  norm_num at h
  exact h

/-- `Ibar x = 0` for `x ≤ 1`. -/
theorem Ibar_of_le_one {x : ℝ} (hx : x ≤ 1) : Ibar x = 0 := by
  unfold Ibar
  rw [← intervalIntegral.integral_zero (a := (1 : ℝ)) (b := 2) (μ := volume)]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le (by norm_num)] at hu
  have hu0 : 0 < u := by linarith [hu.1]
  have : ¬ 1 < x / u := by rw [lt_div_iff₀ hu0]; linarith [hu.1]
  simp [G1, this]

/-- `|rbar x| ≤ 6 x²`. On the proof path it gives the reader's local integrability and its initial transform. -/
theorem abs_rbar_le (x : ℝ) : |rbar x| ≤ 6 * x ^ 2 := by
  unfold rbar
  rcases le_or_gt x 1 with h | h
  · rw [Ibar_of_le_one h]; simp; positivity
  · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    have hp : x ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h.le (by norm_num)
    calc |Ibar x| * x ^ (-(1 / 2 : ℝ)) ≤ (6 * x ^ 2) * 1 :=
          mul_le_mul (abs_Ibar_le x) hp (by positivity) (by positivity)
      _ = 6 * x ^ 2 := mul_one _

/-- `Ibar x = Gzbar x` for `x > 2`. On the proof path it moves the bound on `Gzbar` to the reader. -/
theorem Ibar_eq_Gzbar {x : ℝ} (hx : 2 < x) : Ibar x = Gzbar x := by
  unfold Ibar Gzbar
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le (by norm_num)] at hu
  have hu0 : 0 < u := by linarith [hu.1]
  have h1 : 1 < x / u := by rw [lt_div_iff₀ hu0]; linarith [hu.2]
  simp only [G1, if_pos h1, Gz_eq_Gint h1.le]

/-- `Ibar` is measurable. -/
theorem measurable_Ibar : Measurable Ibar := by
  have hfun : Ibar = fun x => ∫ u in Ioc (1 : ℝ) 2, u * G1 (x / u) := by
    funext x; unfold Ibar; rw [intervalIntegral.integral_of_le (by norm_num)]
  rw [hfun]
  have hm : Measurable (Function.uncurry fun (x u : ℝ) => u * G1 (x / u)) :=
    measurable_snd.mul (measurable_G1.comp (measurable_fst.div measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc (1 : ℝ) 2))).measurable

/-- `rbar` is measurable. -/
theorem measurable_rbar : Measurable rbar :=
  measurable_Ibar.mul (measurable_id.pow_const _)

/-- `rbar` is locally integrable. -/
theorem locallyIntegrable_rbar : LocallyIntegrable rbar volume := by
  refine ((continuous_const.mul (continuous_pow 2)).locallyIntegrable (f := fun x : ℝ => 6 * x ^ 2)).mono
    measurable_rbar.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6 * x ^ 2)]
  exact abs_rbar_le x

/-- `x^{−s−1/2} (g x^{−1/2}) = x^{−s−1} g` for `x > 0`. -/
theorem cpow_half_mul {s : ℂ} {x : ℝ} (hx : 0 < x) (g : ℝ) :
    (x : ℂ) ^ (-s - 1 / 2) * (((g * x ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) = (x : ℂ) ^ (-s - 1) * (g : ℂ) := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.le]
  push_cast
  have : (x : ℂ) ^ (-s - 1 / 2) * (x : ℂ) ^ (-(1 / 2 : ℂ)) = (x : ℂ) ^ (-s - 1) := by
    rw [← Complex.cpow_add _ _ hx']; congr 1; ring
  rw [← this]; ring

/-- For `Re s > 2`, `x^{−s−1} u G1(x/u)` is integrable on `(1, ∞) × (1, 2]`. On the proof path it licenses Fubini in
the reader's transform. -/
theorem integrable_dil {s : ℂ} (hs : 2 < s.re) :
    Integrable (Function.uncurry fun (x u : ℝ) => (x : ℂ) ^ (-s - 1) * (((u * G1 (x / u)) : ℝ) : ℂ))
      ((volume.restrict (Ioi (1 : ℝ))).prod (volume.restrict (Ioc (1 : ℝ) 2))) := by
  have hmeas : Measurable (Function.uncurry fun (x u : ℝ) => (x : ℂ) ^ (-s - 1) * (((u * G1 (x / u)) : ℝ) : ℂ)) :=
    ((Complex.measurable_ofReal.comp measurable_fst).pow_const _).mul
      (Complex.measurable_ofReal.comp (measurable_snd.mul (measurable_G1.comp (measurable_fst.div measurable_snd))))
  have hg : Integrable (fun p : ℝ × ℝ => (6 * p.1 ^ (1 - s.re)) * (1 : ℝ))
      ((volume.restrict (Ioi (1 : ℝ))).prod (volume.restrict (Ioc (1 : ℝ) 2))) := by
    refine Integrable.mul_prod (f := fun x : ℝ => 6 * x ^ (1 - s.re)) (g := fun _ : ℝ => (1 : ℝ)) ?_ ?_
    · exact (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul 6
    · have : IsFiniteMeasure (volume.restrict (Ioc (1 : ℝ) 2)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      exact integrable_const _
  refine hg.mono' hmeas.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioc) fun p hp => ?_
  obtain ⟨hx, hu⟩ := hp
  have hx0 : (0 : ℝ) < p.1 := lt_trans one_pos hx
  simp only [mul_one]
  show ‖(p.1 : ℂ) ^ (-s - 1) * (((p.2 * G1 (p.1 / p.2)) : ℝ) : ℂ)‖ ≤ 6 * p.1 ^ (1 - s.re)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs]
  have h1 := abs_mul_G1_le (x := p.1) hu.1.le hu.2
  have hp : 0 < p.1 ^ (-s - 1).re := Real.rpow_pos_of_pos hx0 _
  calc p.1 ^ (-s - 1).re * |p.2 * G1 (p.1 / p.2)| ≤ p.1 ^ (-s - 1).re * (6 * p.1 ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hp.le
    _ = 6 * p.1 ^ (1 - s.re) := by
        rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hx0]; congr 2; simp; ring

/-- For `u > 1`, `∫_{x>1} x^{−s−1} u G1(x/u) dx = u · u^{−s} ∫_{y>1} y^{−s−1} Gint(y) dy`. On the proof path it is the
dilation step of the reader's transform. -/
theorem inner_dil {s : ℂ} {u : ℝ} (hu : 1 < u) :
    ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1) * (((u * G1 (x / u)) : ℝ) : ℂ)
      = ((u : ℂ) * (u : ℂ) ^ (-s)) * ∫ y in Ioi (1 : ℝ), (y : ℂ) ^ (-s - 1) * ((Gint y : ℝ) : ℂ) := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu0.ne'
  set g : ℝ → ℂ := fun x => (x : ℂ) ^ (-s - 1) * (((u * G1 (x / u)) : ℝ) : ℂ) with hg
  have h1 : ∫ x in Ioi (1 : ℝ), g x = ∫ x in Ioi u, g x := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi hu.le) ?_
    intro x hx
    obtain ⟨_, hx2⟩ := hx
    have hxu : x ≤ u := le_of_not_gt hx2
    have : ¬ 1 < x / u := by rw [lt_div_iff₀ hu0]; linarith
    simp [hg, G1, this]
  have h2 := integral_comp_mul_left_Ioi g 1 hu0
  rw [mul_one] at h2
  have h3 : ∫ y in Ioi (1 : ℝ), g (u * y)
      = ((u : ℂ) ^ (-s - 1) * u) * ∫ y in Ioi (1 : ℝ), (y : ℂ) ^ (-s - 1) * ((Gint y : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy1 : 1 < y := hy
    have hy0 : (0 : ℝ) ≤ y := by linarith
    simp only [hg]
    rw [mul_div_cancel_left₀ _ hu0.ne']
    simp only [G1, if_pos hy1]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hu0.le hy0]
    ring
  have h4 : ∫ x in Ioi u, g x = (u : ℂ) * ∫ y in Ioi (1 : ℝ), g (u * y) := by
    rw [h2, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hu0.ne', Complex.ofReal_one,
      one_mul]
  have h5 : (u : ℂ) ^ (-s - 1) * u = (u : ℂ) ^ (-s) := by
    rw [show -s - 1 = -s + (-1) by ring, Complex.cpow_add _ _ hu', Complex.cpow_neg_one]
    field_simp
  rw [h1, h4, h3, h5]
  ring

/-- The transform of `rG` as `∫_{y>1} y^{−s−1} Gint(y) dy`. -/
theorem tailMellin_rG_eq {s : ℂ} :
    tailMellin rG s = ∫ y in Ioi (1 : ℝ), (y : ℂ) ^ (-s - 1) * ((Gint y : ℝ) : ℂ) := by
  unfold tailMellin
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy => cpow_half_mul (lt_trans one_pos hy) _

/-- **The transform of the averaged reader**: `M[rbar](s) = W(s) · M[rG](s)` for `Re s > 2`. On the proof path it is
why the average's door is the `Gz` door with the multiplier `W`. -/
theorem tailMellin_rbar {s : ℂ} (hs : 2 < s.re) : tailMellin rbar s = Wm s * tailMellin rG s := by
  have hpt : ∀ x : ℝ, 1 < x → (x : ℂ) ^ (-s - 1 / 2) * ((rbar x : ℝ) : ℂ)
      = ∫ u in Ioc (1 : ℝ) 2, (x : ℂ) ^ (-s - 1) * (((u * G1 (x / u)) : ℝ) : ℂ) := by
    intro x hx
    unfold rbar
    rw [cpow_half_mul (lt_trans one_pos hx), integral_const_mul]
    congr 1
    unfold Ibar
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact integral_ofReal.symm
  unfold tailMellin
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_integral_swap (integrable_dil hs)]
  rw [setIntegral_congr_fun measurableSet_Ioc (fun u hu => inner_dil (s := s) hu.1), integral_mul_const,
    ← tailMellin_rG_eq]
  unfold tailMellin
  congr 1
  unfold Wm dilMult
  rw [intervalIntegral.integral_of_le (by norm_num)]

/-- `W` is entire. -/
theorem differentiable_Wm : Differentiable ℂ Wm :=
  (differentiable_dilMult_vendored (fun u => u) continuous_id 2 (by norm_num)).comp differentiable_neg

/-- `W(s) = (2^{2−s} − 1)/(2 − s)` for `Re s < 2`. -/
theorem Wm_eq {s : ℂ} (hs : s.re < 2) : Wm s = ((2 : ℂ) ^ (2 - s) - 1) / (2 - s) := by
  unfold Wm dilMult
  have h : ∫ u in (1 : ℝ)..2, ((u : ℝ) : ℂ) * (u : ℂ) ^ (-s) = ∫ u in (1 : ℝ)..2, (u : ℂ) ^ (1 - s) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hu.1])
    rw [show (1 : ℂ) - s = 1 + -s by ring, Complex.cpow_add _ _ hu', Complex.cpow_one]
  rw [h, integral_cpow (Or.inl (by simp; linarith))]
  push_cast
  rw [Complex.one_cpow, show (1 : ℂ) - s + 1 = 2 - s by ring]

/-- `W(s) ≠ 0` for `Re s < 2`. On the proof path it is why the average loses no zero of `ζ` in the strip. -/
theorem Wm_ne_zero {s : ℂ} (hs : s.re < 2) : Wm s ≠ 0 := by
  rw [Wm_eq hs]
  have h2 : (2 : ℂ) - s ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  refine div_ne_zero ?_ h2
  intro h
  have h1 : (2 : ℂ) ^ (2 - s) = 1 := by linear_combination h
  have hn := congrArg norm h1
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), norm_one] at hn
  have e : (((2 : ℝ) : ℂ) - s).re = 2 - s.re := by simp
  rw [e] at hn
  have : (1 : ℝ) < 2 ^ (2 - s.re) := Real.one_lt_rpow (by norm_num) (by linarith)
  linarith

/-- **The relation**: `s · zetaReg(s) · M[rbar](s) = W(s) Rg(s)` for `Re s > 2`, both sides entire on the right. On
the proof path it is the input of the Landau step for the average. -/
theorem rel_rbar {s : ℂ} (hs : 2 < s.re) : s * zetaReg s * tailMellin rbar s = Wm s * Rg s := by
  rw [tailMellin_rbar hs, ← rel_rG hs]
  ring

/-- The reader's transform converges at `s = 3`. -/
theorem integrableOn_tailFun_rbar : IntegrableOn (tailFun rbar ((3 : ℝ) : ℂ)) (Ioi 1) := by
  refine integrableOn_of_bound' (a := -(3 / 2)) (K := 6) ?_ (by norm_num) ?_
  · exact ((Complex.measurable_ofReal.pow_const _).mul
      (Complex.measurable_ofReal.comp measurable_rbar)).aestronglyMeasurable
  · intro t ht
    have ht0 : (0 : ℝ) < t := by linarith
    simp only [tailFun]
    rw [norm_mul, norm_cpow_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
    have hr := abs_rbar_le t
    have hp : 0 < t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re := Real.rpow_pos_of_pos ht0 _
    calc t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re * |rbar t| ≤ t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re * (6 * t ^ 2) :=
          mul_le_mul_of_nonneg_left hr hp.le
      _ = 6 * t ^ (-(3 / 2) : ℝ) := by
          rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add ht0]; congr 2; norm_num

/-- **Door: a one-sided bound on the dilation average `Gzbar` with one exponent.** If for one sign `σ` and one `e > 0`
there are `C, X₀` with `σ · Gzbar(x) ≤ C x^{1/2 + e}` for `x ≥ X₀`, then `ζ(s) ≠ 0` for `Re s > 1/2 + e`. On the proof
path it is the Landau step of the `Gz` door read through the dilation average: the transform of `Gzbar` is that of `Gz`
times `∫₁² u^{1−s} du`, which has no zero left of `Re s = 2`. -/
theorem zeta_ne_zero_of_Gzbar_bound (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * Gzbar x ≤ C * x ^ (1 / 2 + e))
    (s : ℂ) (hs : 1 / 2 + e < s.re) : riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1
  have hs1 : s ≠ 1 := fun h => by rw [h] at h1; norm_num at h1
  obtain ⟨C, X0, hC⟩ := hbound
  have habsσ : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have hσ0 : (σ : ℂ) ≠ 0 := by rcases hσ with h | h <;> simp [h]
  set X1 : ℝ := max X0 3 with hX1
  set K : ℝ := 6 * X1 ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hone : ∀ x : ℝ, 1 < x → σ * rbar x ≤ max C K * x ^ e := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hxe : 1 ≤ x ^ e := Real.one_le_rpow hx.le he.le
    rcases le_or_gt X1 x with hX | hX
    · have hx2 : 2 < x := by linarith [le_max_right X0 3]
      have hX0 : X0 ≤ x := le_trans (le_max_left _ _) hX
      have hp : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
      calc σ * rbar x = (σ * Gzbar x) * x ^ (-(1 / 2 : ℝ)) := by unfold rbar; rw [Ibar_eq_Gzbar hx2]; ring
        _ ≤ (C * x ^ (1 / 2 + e)) * x ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (hC x hX0) hp.le
        _ = C * x ^ e := by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; ring
        _ ≤ max C K * x ^ e := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · have hxX1 : x ≤ X1 := hX.le
      calc σ * rbar x ≤ |σ * rbar x| := le_abs_self _
        _ = |rbar x| := by rw [abs_mul, habsσ, one_mul]
        _ ≤ 6 * x ^ 2 := abs_rbar_le x
        _ ≤ K := by rw [hK]; gcongr
        _ ≤ K * x ^ e := le_mul_of_one_le_right hK0 hxe
        _ ≤ max C K * x ^ e := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  obtain ⟨T, hTd, hTrel⟩ := landau_core_vendored rbar (fun z => z) (fun z => Wm z * Rg z) differentiable_id
    (differentiable_Wm.mul differentiable_Rg)
    (fun t ht => Complex.ofReal_ne_zero.2 (by linarith : (0 : ℝ) < t).ne')
    (locallyIntegrable_rbar.locallyIntegrableOn _) 3 integrableOn_tailFun_rbar
    (fun z hz => rel_rbar (by linarith)) σ e (max C K) he hone
  set b : ℂ := ((1 / 2 + e : ℝ) : ℂ) with hb
  have hUo : IsOpen {z : ℂ | 1 / 2 + e < z.re ∧ z.re < 2} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hsU : s ∈ {z : ℂ | 1 / 2 + e < z.re ∧ z.re < 2} := ⟨hs, by linarith⟩
  have hbne : ∀ z : ℂ, 1 / 2 + e < z.re → z - b ≠ 0 := by
    intro z hz h0
    have := congrArg Complex.re h0
    rw [hb] at this
    simp at this
    linarith
  set c : ℂ := ((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) with hc
  set q : ℂ → ℂ := fun z =>
    (z - 1) * ((z - b) * z * T z - ((max C K : ℝ) : ℂ) * z) / ((σ : ℂ) * (z - b) * Wm z) + (c * z - 1) with hq
  have hTc : ContinuousAt T s :=
    (hTd.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)).continuousAt
  have hWc : ContinuousAt Wm s := differentiable_Wm.continuous.continuousAt
  have hden : (σ : ℂ) * (s - b) * Wm s ≠ 0 :=
    mul_ne_zero (mul_ne_zero hσ0 (hbne s hs)) (Wm_ne_zero (by linarith))
  have hqc : ContinuousAt q s := by
    refine ContinuousAt.add (ContinuousAt.div ?_ ?_ hden) ?_
    · exact (continuousAt_id.sub continuousAt_const).mul
        ((((continuousAt_id.sub continuousAt_const).mul continuousAt_id).mul hTc).sub
          (continuousAt_const.mul continuousAt_id))
    · exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul hWc
    · exact (continuousAt_const.mul continuousAt_id).sub continuousAt_const
  have hne1 : ∀ᶠ z in 𝓝 s, z ≠ 1 := isOpen_ne.mem_nhds hs1
  have hode : ∀ᶠ z in 𝓝 s, deriv zetaReg z = q z * zetaReg z := by
    filter_upwards [hUo.mem_nhds hsU, hne1] with z hz hz1
    have he' := hTrel z hz.1
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.2 hz1
    have hzb : z - b ≠ 0 := hbne z hz.1
    have hW : Wm z ≠ 0 := Wm_ne_zero hz.2
    simp only [Rg] at he'
    rw [dslope_of_ne _ hz1, slope_def_field, R0_one, sub_zero] at he'
    simp only [R0] at he'
    rw [← hc] at he'
    simp only [hq]
    field_simp at he' ⊢
    linear_combination -he'
  intro hzero
  have hz0 : zetaReg s = 0 := by rw [zetaReg_of_ne hs1, hzero, mul_zero]
  have hloc0 := eventually_eq_zero_of_deriv_eq_mul (differentiable_zetaReg.analyticAt s) hqc hode hz0
  have hall : Set.EqOn zetaReg 0 (Set.univ : Set ℂ) :=
    (differentiable_zetaReg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ s) hloc0
  exact zetaReg_ne_zero_of_one_le_re (s := 2) (by norm_num) (hall (Set.mem_univ 2))

/-- **The Landau door for the dilation average, every exponent.** If for one sign `s₀` and every `ε > 0`, `s₀ · Gzbar(x) ≤ C x^{θ+ε}` for large `x`, then `ζ(s) ≠ 0` for
`Re s > max θ ½`. On the proof path it is the one-sided input of the averaged engine read as a door of ours. -/
theorem zeta_ne_zero_of_Gzbar_eps (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) (θ : ℝ)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * Gzbar x ≤ C * x ^ (θ + ε)) :
    ∀ s : ℂ, max θ (1 / 2) < s.re → riemannZeta s ≠ 0 := by
  intro s hs
  set θ' := max θ (1 / 2) with hθ'
  have hθ1 : θ ≤ θ' := le_max_left _ _
  have hθ2 : 1 / 2 ≤ θ' := le_max_right _ _
  set ε := (s.re - θ') / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨C, x₀, hC⟩ := hbound ε hε0
  refine zeta_ne_zero_of_Gzbar_bound s₀ hs₀ (θ' - 1 / 2 + ε) (by linarith)
    ⟨max C 0, max x₀ 1, fun x hx => ?_⟩ s (by rw [hε]; linarith)
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  calc s₀ * Gzbar x ≤ C * x ^ (θ + ε) := hC x (le_trans (le_max_left _ _) hx)
    _ ≤ max C 0 * x ^ (θ + ε) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * x ^ (1 / 2 + (θ' - 1 / 2 + ε)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (le_max_right _ _)

/-- For `θ ≥ ½`: a one-sided bound `s₀ Gzbar(x) ≤ C x^{θ+ε}` for every `ε > 0` gives `ζ(s) ≠ 0` for `Re s > θ`. On
the proof path it is the averaged door at the exponents where it sees zeros. -/
theorem zetaLandauBarEps (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) (θ : ℝ) (hθ : 1 / 2 ≤ θ)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * Gzbar x ≤ C * x ^ (θ + ε)) :
    ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0 := fun s hs =>
  zeta_ne_zero_of_Gzbar_eps s₀ hs₀ θ hbound s (by rw [max_eq_left hθ]; exact hs)

/-- A one-sided bound `s₀ Gzbar(x) ≤ C x^θ` gives `ζ(s) ≠ 0` for `Re s > max θ ½`. On the proof path it is the
averaged door with a fixed exponent. -/
theorem zetaLandauBar (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) (θ : ℝ)
    (hbound : ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * Gzbar x ≤ C * x ^ θ) :
    ∀ s : ℂ, max θ (1 / 2) < s.re → riemannZeta s ≠ 0 := by
  obtain ⟨C, x₀, hC⟩ := hbound
  refine zeta_ne_zero_of_Gzbar_eps s₀ hs₀ θ fun ε hε => ⟨max C 0, max x₀ 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  calc s₀ * Gzbar x ≤ C * x ^ θ := hC x (le_trans (le_max_left _ _) hx)
    _ ≤ max C 0 * x ^ θ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * x ^ (θ + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (le_max_right _ _)

/-- **RH from a one-sided bound on the dilation average.** If for one sign `s₀` and every `ε > 0`,
`s₀ · Gzbar(x) ≤ C x^{1/2+ε}` for large `x`, then the Riemann hypothesis. On the proof path it is the averaged form of
`riemannHypothesis_of_Gz_bound`. -/
theorem riemannHypothesis_of_Gzbar_bound (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * Gzbar x ≤ C * x ^ (1 / 2 + ε)) :
    _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero fun s hs =>
    zeta_ne_zero_of_Gzbar_eps s₀ hs₀ (1 / 2) hbound s (by rw [max_self]; exact hs)

/-! ## The quadrature door -/

/-- **The quadrature door, every exponent.** If for one sign `s₀` and every `ε > 0` there are `C, x₀` such that every
`x ≥ x₀` has a number of points `m ≥ x^{1−θ−ε}` at which the right Riemann sum of `Gzbar` (the samples
`x/(1 + (j+1)/m)` with weight `1/m`) satisfies `s₀ · sum ≤ C x^{θ+ε}`, then `ζ(s) ≠ 0` for `Re s > max θ ½`. On the
proof path it is the door of the sampled average: the sum is within `72 x/m ≤ 72 x^{θ+ε}` of `Gzbar`. -/
theorem zeta_ne_zero_of_quadrature (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) (θ : ℝ)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∃ m : ℕ, 0 < m ∧ x ^ (1 - θ - ε) ≤ m ∧
        s₀ * wavg (fun j : Fin m => x / (1 + ((j : ℕ) + 1 : ℝ) / m)) (fun _ => (1 : ℝ) / m) x Gz
          ≤ C * x ^ (θ + ε)) :
    ∀ s : ℂ, max θ (1 / 2) < s.re → riemannZeta s ≠ 0 := by
  refine zeta_ne_zero_of_Gzbar_eps s₀ hs₀ θ fun ε hε => ?_
  obtain ⟨C, x₀, hC⟩ := hbound ε hε
  refine ⟨C + 72, max x₀ 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  obtain ⟨m, hm, hxm, hw⟩ := hC x (le_trans (le_max_left _ _) hx)
  have happ := riemann_sum_approx m x hm hx1
  have hp : 0 < x ^ (1 - θ - ε) := Real.rpow_pos_of_pos hx0 _
  have habs : |s₀| = 1 := by rcases hs₀ with h | h <;> simp [h]
  have hq : 72 * x / m ≤ 72 * x ^ (θ + ε) := by
    calc 72 * x / m ≤ 72 * x / x ^ (1 - θ - ε) := div_le_div_of_nonneg_left (by positivity) hp hxm
      _ = 72 * x ^ (θ + ε) := by
          rw [mul_div_assoc]
          congr 1
          have h := Real.rpow_sub hx0 1 (1 - θ - ε)
          rw [Real.rpow_one, show (1 : ℝ) - (1 - θ - ε) = θ + ε by ring] at h
          exact h.symm
  set W := wavg (fun j : Fin m => x / (1 + ((j : ℕ) + 1 : ℝ) / m)) (fun _ => (1 : ℝ) / m) x Gz
  have h1 : s₀ * Gzbar x ≤ s₀ * W + |W - Gzbar x| := by
    have : s₀ * Gzbar x = s₀ * W - s₀ * (W - Gzbar x) := by ring
    rw [this]
    have : -(s₀ * (W - Gzbar x)) ≤ |W - Gzbar x| := by
      calc -(s₀ * (W - Gzbar x)) ≤ |s₀ * (W - Gzbar x)| := neg_le_abs _
        _ = |W - Gzbar x| := by rw [abs_mul, habs, one_mul]
    linarith
  linarith

/-- **RH from the quadrature with about `√x` points.** If for one sign `s₀` and every `ε > 0` there are `C, x₀` such
that every `x ≥ x₀` has `m ≥ x^{1/2−ε}` with `s₀ · (right Riemann sum of Gzbar with m points) ≤ C x^{1/2+ε}`, then the
Riemann hypothesis. On the proof path it is the quadrature form of the `Gz` door, the one a finite computation at each
`x` would feed. -/
theorem riemannHypothesis_of_quadrature (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∃ m : ℕ, 0 < m ∧ x ^ (1 / 2 - ε) ≤ m ∧
        s₀ * wavg (fun j : Fin m => x / (1 + ((j : ℕ) + 1 : ℝ) / m)) (fun _ => (1 : ℝ) / m) x Gz
          ≤ C * x ^ (1 / 2 + ε)) :
    _root_.RiemannHypothesis := by
  refine RH.riemann_hypothesis_of_zeta_ne_zero fun s hs =>
    zeta_ne_zero_of_quadrature s₀ hs₀ (1 / 2) (fun ε hε => ?_) s (by rw [max_self]; exact hs)
  obtain ⟨C, x₀, hC⟩ := hbound ε hε
  refine ⟨C, x₀, fun x hx => ?_⟩
  rw [show (1 : ℝ) - 1 / 2 - ε = 1 / 2 - ε by ring]
  exact hC x hx

end RH.GzBar

#print axioms RH.GzBar.gz_lipschitz
#print axioms RH.GzBar.sample_average_approx
#print axioms RH.GzBar.riemann_sum_approx
#print axioms RH.GzBar.tailMellin_rbar
#print axioms RH.GzBar.zeta_ne_zero_of_Gzbar_bound
#print axioms RH.GzBar.zeta_ne_zero_of_Gzbar_eps
#print axioms RH.GzBar.zetaLandauBarEps
#print axioms RH.GzBar.zetaLandauBar
#print axioms RH.GzBar.riemannHypothesis_of_Gzbar_bound
#print axioms RH.GzBar.zeta_ne_zero_of_quadrature
#print axioms RH.GzBar.riemannHypothesis_of_quadrature

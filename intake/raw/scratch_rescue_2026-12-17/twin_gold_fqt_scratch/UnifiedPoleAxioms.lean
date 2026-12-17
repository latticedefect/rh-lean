import PoleArgument
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# One statement in two coordinates: the pole argument and windowed Landau

The same statement appears on both sides of the function-field / number-field dictionary. A finite sum of exponentials
whose size is bounded forces every exponent that occurs below the bound.

* **The function-field coordinate** (Lichtman, after Claude–Alpöge; `pole_argument`). The eigenvalues are `α = q^ρ` and the
  extension degree is `s`. A bound `C (q^s)^θ` on `Σ c_i α_i^s` for every `s ≥ 1` gives `|α_i| ≤ q^θ`, that is
  `Re ρ_i ≤ θ` (`pole_argument_exponent`).
* **The number-field coordinate** (`x = q^s`). A bound `C y^θ` on `Σ c_i y^{ρ_i}` for `y` in windows `[Y, Y^{1+δ}]` beyond
  every point gives `Re ρ_i ≤ θ` (`windowed_pole`). This is the hypothesis shape of the record's windowed Landau step
  (`RH.WindowedLandau.lFunction_ne_zero_of_windows`, `plans_2026-11-21/windowed_landau`) and of Alpöge's `HasWindows`.
* **The dictionary** `(q^s)^ρ = (q^ρ)^s` (`dictionary`) says the two are one statement.
* **What the finite form lacks** is positivity. A one-sided bound does not suffice (`one_sided_fails`). The record's step
  takes a one-sided bound because Landau's theorem uses the nonnegativity of the coefficients of `−ζ′/ζ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinGoldFqt

open Complex

/-- **The dictionary.** For `q > 0`, `(q^s)^ρ = (q^ρ)^s`: the number-field point `x = q^s` raised to the exponent `ρ` is the
function-field eigenvalue `α = q^ρ` raised to the degree `s`. -/
theorem dictionary {q : ℝ} (hq : 0 < q) (s : ℕ) (ρ : ℂ) :
    (((q ^ s : ℝ)) : ℂ) ^ ρ = ((q : ℂ) ^ ρ) ^ s := by
  have hqs : (0 : ℝ) < q ^ s := pow_pos hq s
  rw [cpow_def_of_ne_zero (by exact_mod_cast hqs.ne'), cpow_def_of_ne_zero (by exact_mod_cast hq.ne'),
    ← Complex.ofReal_log hqs.le, ← Complex.ofReal_log hq.le, Real.log_pow, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **The function-field coordinate.** With eigenvalues `α_i = q^{ρ_i}` distinct and `q > 1`: if
`‖Σ_i c_i α_i^s‖ ≤ C (q^θ)^s` for every `s ≥ 1`, then `Re ρ_i ≤ θ` for every `i` with `c_i ≠ 0` (`pole_argument` with
`R = q^θ`). -/
theorem pole_argument_exponent {ι : Type*} [Fintype ι] (ρ c : ι → ℂ) {q : ℝ} (hq : 1 < q)
    (hα : Function.Injective fun i => (q : ℂ) ^ ρ i) {θ C : ℝ}
    (h : ∀ s : ℕ, 1 ≤ s → ‖∑ i, c i * ((q : ℂ) ^ ρ i) ^ s‖ ≤ C * (q ^ θ) ^ s) :
    ∀ i, c i ≠ 0 → (ρ i).re ≤ θ := by
  intro i hi
  have hq0 : 0 < q := zero_lt_one.trans hq
  have := pole_argument (fun i => (q : ℂ) ^ ρ i) c hα (Real.rpow_nonneg hq0.le θ) h i hi
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0] at this
  exact (Real.rpow_le_rpow_left_iff hq).1 this

/-- For injective `ρ` on a finite type there is `t > 0` with `i ↦ exp (t ρ_i)` injective. This is the step size that turns
the exponents `ρ_i` of `windowed_pole` into distinct eigenvalues `α_i = exp (t ρ_i)` for `annihilate`. -/
theorem exists_exp_injective {ι : Type*} [Fintype ι] (ρ : ι → ℂ) (hρ : Function.Injective ρ) :
    ∃ t : ℝ, 0 < t ∧ Function.Injective fun i => Complex.exp (t * ρ i) := by
  set S : ℝ := ∑ i, ∑ k, ‖ρ i - ρ k‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => norm_nonneg _
  have ht : (0 : ℝ) < 1 / (1 + S) := by positivity
  refine ⟨1 / (1 + S), ht, fun i k hik => hρ ?_⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hik
  have hle : ‖ρ i - ρ k‖ ≤ S :=
    calc ‖ρ i - ρ k‖ ≤ ∑ k', ‖ρ i - ρ k'‖ :=
          Finset.single_le_sum (f := fun k' => ‖ρ i - ρ k'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
      _ ≤ S := Finset.single_le_sum (f := fun i' => ∑ k', ‖ρ i' - ρ k'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hsmall : 1 / (1 + S) * ‖ρ i - ρ k‖ < 1 := by
    rw [one_div_mul_eq_div, div_lt_one (by positivity)]; linarith
  have h1 : ((1 / (1 + S) : ℝ) : ℂ) * (ρ i - ρ k) = n * (2 * Real.pi * I) := by rw [mul_sub, hn]; ring
  have h2 := congrArg norm h1
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_intCast,
    Complex.norm_I, Complex.norm_ofNat, mul_one, abs_of_pos Real.pi_pos] at h2
  have hn0 : n = 0 := by
    have h3 : |(n : ℝ)| * (2 * Real.pi) < 1 := h2 ▸ hsmall
    have h4 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_gt_three, abs_nonneg (n : ℝ)]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h4
    exact h4
  rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn
  exact mul_left_cancel₀ (by exact_mod_cast ht.ne') hn

/-- For `Y ≥ 0`, `(Y e^{tk})^ρ = Y^ρ (e^{tρ})^k`: the point `Y e^{tk}` of a window, raised to `ρ`, is `Y^ρ` times the `k`-th
power of the eigenvalue `exp (t ρ)`. This turns `G(Y e^{tk})` in `windowed_pole` into a power sum for `annihilate`. -/
theorem ofReal_mul_exp_cpow {Y : ℝ} (hY : 0 ≤ Y) (t : ℝ) (k : ℕ) (ρ : ℂ) :
    (((Y * Real.exp (t * k) : ℝ)) : ℂ) ^ ρ = (Y : ℂ) ^ ρ * Complex.exp (t * ρ) ^ k := by
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hY (Real.exp_pos _).le]
  congr 1
  rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- **The number-field coordinate, on windows.** If `G(y) = Σ_i c_i y^{ρ_i}` (distinct `ρ_i`) has `‖G(y)‖ ≤ C y^θ` for `y`
in windows `[Y, Y^{1+δ}]` beyond every point, then `Re ρ_i ≤ θ` for every `i` with `c_i ≠ 0`. The window hypothesis is the
record's windowed Landau hypothesis, with `‖·‖` in place of a one-sided bound and a finite sum in place of the explicit
formula. -/
theorem windowed_pole {ι : Type*} [Fintype ι] (ρ c : ι → ℂ) (hρ : Function.Injective ρ) {θ δ C : ℝ} (hδ : 0 < δ)
    (h : ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧ ∀ y ∈ Set.Icc Y (Y ^ (1 + δ)), ‖∑ i, c i * (y : ℂ) ^ ρ i‖ ≤ C * y ^ θ) :
    ∀ i, c i ≠ 0 → (ρ i).re ≤ θ := by
  classical
  intro j hcj
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨t, ht, hα⟩ := exists_exp_injective ρ hρ
  set Q : Polynomial ℂ := ∏ i ∈ Finset.univ.erase j,
    (Polynomial.X - Polynomial.C (Complex.exp (t * ρ i))) with hQdef
  have hQj : Q.eval (Complex.exp (t * ρ j)) ≠ 0 := by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 fun he => ?_
    exact (Finset.mem_erase.1 hi).1 (hα he).symm
  set A : ℝ := ‖c j‖ * ‖Q.eval (Complex.exp (t * ρ j))‖ with hAdef
  have hA : 0 < A := mul_pos (norm_pos_iff.2 hcj) (norm_pos_iff.2 hQj)
  set D : ℝ := ∑ k ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff k‖ * (C * Real.exp (t * k) ^ θ) with hDdef
  have hev : ∀ᶠ Y in Filter.atTop, D / A < Y ^ ((ρ j).re - θ) :=
    (tendsto_rpow_atTop (sub_pos.2 hlt)).eventually_gt_atTop (D / A)
  obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨Y, hYle, hY⟩ := h (max (max 1 (Real.exp (t * Q.natDegree / δ))) Y₁)
  have hY1 : 1 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hYle
  have hYexp : Real.exp (t * Q.natDegree / δ) ≤ Y :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hYle
  have hYY1 : Y₁ ≤ Y := le_trans (le_max_right _ _) hYle
  have hY0 : 0 < Y := by linarith
  have hmem : ∀ k ∈ Finset.range (Q.natDegree + 1), Y * Real.exp (t * k) ∈ Set.Icc Y (Y ^ (1 + δ)) := by
    intro k hk
    have hk' : (k : ℝ) ≤ Q.natDegree := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    constructor
    · exact le_mul_of_one_le_right hY0.le (Real.one_le_exp (by positivity))
    · rw [Real.rpow_add hY0, Real.rpow_one]
      refine mul_le_mul_of_nonneg_left ?_ hY0.le
      calc Real.exp (t * k) ≤ Real.exp (t * Q.natDegree) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hk' ht.le)
        _ = Real.exp (t * Q.natDegree / δ) ^ δ := by rw [← Real.exp_mul]; congr 1; field_simp
        _ ≤ Y ^ δ := Real.rpow_le_rpow (Real.exp_pos _).le hYexp hδ.le
  have hG : ∀ k : ℕ, ∑ i, c i * ((Y * Real.exp (t * k) : ℝ) : ℂ) ^ ρ i
      = ∑ i, (c i * (Y : ℂ) ^ ρ i) * Complex.exp (t * ρ i) ^ (0 + k) := by
    intro k; refine Finset.sum_congr rfl fun i _ => ?_
    rw [ofReal_mul_exp_cpow hY0.le, zero_add]; ring
  have key : A * Y ^ (ρ j).re ≤ D * Y ^ θ := by
    calc A * Y ^ (ρ j).re
        = ‖(c j * (Y : ℂ) ^ ρ j) * Complex.exp (t * ρ j) ^ 0 * Q.eval (Complex.exp (t * ρ j))‖ := by
          rw [hAdef, norm_mul, norm_mul, norm_mul, pow_zero, norm_one,
            Complex.norm_cpow_eq_rpow_re_of_pos hY0]; ring
      _ = ‖∑ k ∈ Finset.range (Q.natDegree + 1),
            Q.coeff k * ∑ i, (c i * (Y : ℂ) ^ ρ i) * Complex.exp (t * ρ i) ^ (0 + k)‖ := by
          rw [annihilate (fun i => Complex.exp (t * ρ i)) (fun i => c i * (Y : ℂ) ^ ρ i) j 0]
      _ = ‖∑ k ∈ Finset.range (Q.natDegree + 1),
            Q.coeff k * ∑ i, c i * ((Y * Real.exp (t * k) : ℝ) : ℂ) ^ ρ i‖ := by
          simp_rw [hG]
      _ ≤ ∑ k ∈ Finset.range (Q.natDegree + 1),
            ‖Q.coeff k‖ * ‖∑ i, c i * ((Y * Real.exp (t * k) : ℝ) : ℂ) ^ ρ i‖ :=
          (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
      _ ≤ ∑ k ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff k‖ * (C * (Y * Real.exp (t * k)) ^ θ) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hY _ (hmem k hk)) (norm_nonneg _)
      _ = D * Y ^ θ := by
          rw [hDdef, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by rw [Real.mul_rpow hY0.le (Real.exp_pos _).le]; ring
  have h1 := hY₁ Y hYY1
  rw [div_lt_iff₀ hA] at h1
  have h2 : Y ^ ((ρ j).re - θ) * Y ^ θ = Y ^ (ρ j).re := by rw [← Real.rpow_add hY0]; ring_nf
  have h3 : D * Y ^ θ < A * Y ^ (ρ j).re := by
    rw [← h2]
    have := Real.rpow_pos_of_pos hY0 θ
    nlinarith
  linarith

/-- **A one-sided bound is not enough for a finite sum.** `G(y) = −y²` satisfies `Re G(y) ≤ y⁰` for every `y ≥ 0`, yet its
exponent `2` exceeds `0`. The record's windowed Landau step gets by with a one-sided bound only through positivity. -/
theorem one_sided_fails :
    (∀ y : ℝ, 0 ≤ y → (-((y : ℂ) ^ (2 : ℂ))).re ≤ y ^ (0 : ℝ)) ∧ ¬ ((2 : ℂ).re ≤ 0) := by
  refine ⟨fun y _ => ?_, by norm_num⟩
  have : (y : ℂ) ^ (2 : ℂ) = ((y ^ 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
  rw [this, Real.rpow_zero, Complex.neg_re, Complex.ofReal_re]
  nlinarith [sq_nonneg y]

end RH.TwinGoldFqt
#print axioms RH.TwinGoldFqt.dictionary
#print axioms RH.TwinGoldFqt.pole_argument_exponent
#print axioms RH.TwinGoldFqt.exists_exp_injective
#print axioms RH.TwinGoldFqt.ofReal_mul_exp_cpow
#print axioms RH.TwinGoldFqt.windowed_pole
#print axioms RH.TwinGoldFqt.one_sided_fails

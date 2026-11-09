-- VENDORED from intake/raw/plans_2026-11-08/level_three/kernel_block/KernelBlock/Series.lean@9fa08b72 (whole file; commit 9fa08b72, the kernel check of the 70 x 70 block, module Series): the module laid out at Gate A as Plans.Nov08.Lvl3Series, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Finite Taylor sums with explicit remainders for the level-3 block entries

The entries of the 70 × 70 positivity certificate of level 3 are built from the moments
`∫_{[-a,a]} w^{2j} cos(τ w)` and `∫_{[-a,a]} w^{2j} cosh(w/2)`. This file reduces each of them to a
finite rational sum with an explicit remainder:

* `abs_cos_sub_taylor_le`: `|cos x - Σ_{n<N} (-1)^n x^{2n}/(2n)!| ≤ |x|^{2N}/(2N)!` for every real `x`;
* `cosh_sub_taylor`: `0 ≤ cosh x - Σ_{n<N} x^{2n}/(2n)! ≤ cosh x · x^{2N}/(2N)!`;
* `unitCos_moment`, `unitCosh_moment`: the moments `∫_{-1}^{1} u^{2j} cos(σu)` and
  `∫_{-1}^{1} u^{2j} cosh(βu)` as the termwise-integrated Taylor sums, with the remainders above
  integrated against `u^{2j}`;
* `integral_unit_pow_even`: `∫_{-1}^{1} u^{2m} = 2/(2m+1)`, the exact moments in those sums;
* `setIntegral_box_eq_scale`: `∫_{[-a,a]} f = a · ∫_{-1}^{1} f(a u)`, the scaling from the box
  `[-a,a]` of the block to the unit interval.
-/

namespace RH.LevelThree.KernelBlock

open Finset

/-- The Taylor polynomial of `cos` at `0` of degree `2N+1` (taken within `uIcc 0 x`) is the even
partial sum `Σ_{n ≤ N} (-1)^n x^{2n}/(2n)!`; it identifies the Lagrange form of Taylor's theorem
with the partial sums used for the cosine moments of the block. -/
theorem taylorWithinEval_cos (x : ℝ) (hx : (0 : ℝ) ≠ x) (N : ℕ) :
    taylorWithinEval Real.cos (2 * N + 1) (Set.uIcc 0 x) 0 x
      = ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℝ) := by
  have hd : ∀ k, iteratedDerivWithin k Real.cos (Set.uIcc 0 x) 0 = iteratedDeriv k Real.cos 0 :=
    fun k => iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      Real.contDiff_cos.contDiffAt Set.left_mem_uIcc
  induction N with
  | zero => simp [hd]
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by ring, taylorWithinEval_succ,
      taylorWithinEval_succ, ih, sum_range_succ _ (N + 1), hd, hd,
      show 2 * N + 1 + 1 = 2 * (N + 1) by ring, Real.iteratedDeriv_even_cos,
      Real.iteratedDeriv_odd_cos]
    simp
    rw [show (2 * (N + 1)).factorial = (2 * N + 1 + 1) * (2 * N + 1).factorial from
      Nat.factorial_succ _]
    push_cast
    field_simp

/-- Taylor's bound for `cos` on all of `ℝ`: `|cos x - Σ_{n<N} (-1)^n x^{2n}/(2n)!| ≤ |x|^{2N}/(2N)!`.
It is the pointwise remainder that the cosine moments of the block are integrated against. -/
theorem abs_cos_sub_taylor_le (x : ℝ) (N : ℕ) :
    |Real.cos x - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℝ)|
      ≤ |x| ^ (2 * N) / ((2 * N).factorial : ℝ) := by
  rcases N with _ | M
  · simpa using Real.abs_cos_le_one x
  rcases eq_or_ne x 0 with rfl | hx
  · simp [sum_range_succ']
  obtain ⟨x', -, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2 * M + 1) hx.symm
    Real.contDiff_cos.contDiffOn
  rw [taylorWithinEval_cos x hx.symm M] at h
  rw [h, show 2 * M + 1 + 1 = 2 * (M + 1) by ring, sub_zero, abs_div, abs_mul, abs_pow,
    Nat.abs_cast]
  gcongr
  exact mul_le_of_le_one_left (by positivity) (Real.abs_iteratedDeriv_cos_le_one _ _)

/-- The Taylor sandwich for `cosh`: `0 ≤ cosh x - Σ_{n<N} x^{2n}/(2n)! ≤ cosh x · x^{2N}/(2N)!`.
It is the pointwise remainder that the `cosh` moments of the block are integrated against. -/
theorem cosh_sub_taylor (x : ℝ) (N : ℕ) :
    0 ≤ Real.cosh x - ∑ n ∈ Finset.range N, x ^ (2 * n) / ((2 * n).factorial : ℝ) ∧
    Real.cosh x - ∑ n ∈ Finset.range N, x ^ (2 * n) / ((2 * n).factorial : ℝ)
      ≤ Real.cosh x * x ^ (2 * N) / ((2 * N).factorial : ℝ) := by
  set f : ℕ → ℝ := fun n => x ^ (2 * n) / ((2 * n).factorial : ℝ) with hf
  have hs : HasSum f (Real.cosh x) := Real.hasSum_cosh x
  have hnn : ∀ n, 0 ≤ f n := fun n => by
    simp only [hf]; rw [pow_mul]; positivity
  have htail : HasSum (fun n => f (n + N)) (Real.cosh x - ∑ n ∈ range N, f n) :=
    (hasSum_nat_add_iff' N).mpr hs
  refine ⟨htail.nonneg (fun n => hnn _), ?_⟩
  have hc : HasSum (fun n => x ^ (2 * N) / ((2 * N).factorial : ℝ) * f n)
      (x ^ (2 * N) / ((2 * N).factorial : ℝ) * Real.cosh x) := hs.mul_left _
  have hle := hasSum_le (fun n => ?_) htail hc
  · calc _ ≤ _ := hle
      _ = _ := by ring
  · simp only [hf]
    have h1 : ((2 * N).factorial : ℝ) * ((2 * n).factorial : ℝ)
        ≤ ((2 * (n + N)).factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (by
        rw [show 2 * (n + N) = 2 * N + 2 * n by ring]
        exact Nat.factorial_mul_factorial_dvd_factorial_add _ _)
    rw [div_mul_div_comm, ← pow_add, show 2 * N + 2 * n = 2 * (n + N) by ring]
    exact div_le_div_of_nonneg_left (by rw [pow_mul]; positivity) (by positivity) h1

/-- `∫_{-1}^{1} u^{2m} du = 2/(2m+1)`: the exact even moments of the unit interval, which are the
rational coefficients of the finite sums for the block entries. -/
theorem integral_unit_pow_even (m : ℕ) : ∫ u in (-1 : ℝ)..1, u ^ (2 * m) = 2 / (2 * m + 1) := by
  rw [integral_pow, Odd.neg_one_pow ⟨m, rfl⟩]
  push_cast
  ring

/-- `∫_{[-a,a]} f = a · ∫_{-1}^{1} f(a u)` for `a > 0`: the scaling that moves the block's moments on
`[-a,a]` to the unit interval, where `unitCos_moment` and `unitCosh_moment` apply. -/
theorem setIntegral_box_eq_scale {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ w in Set.Icc (-a) a, f w = a * ∫ u in (-1 : ℝ)..1, f (a * u) := by
  rw [intervalIntegral.integral_comp_mul_left (f := f) ha.ne',
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, mul_neg_one, mul_one]

/-- Termwise integration of an even Taylor sum against `u^{2j}` on `[-1,1]`:
`∫_{-1}^{1} u^{2j} Σ_{n<N} c_n (s u)^{2n}/(2n)! = Σ_{n<N} c_n s^{2n} · 2/((2n)!(2j+2n+1))`.
It gives the finite parts of `unitCos_moment` (`c_n = (-1)^n`) and `unitCosh_moment` (`c_n = 1`). -/
theorem integral_pow_mul_taylor (j N : ℕ) (s : ℝ) (c : ℕ → ℝ) :
    ∫ u in (-1 : ℝ)..1, u ^ (2 * j) *
        ∑ n ∈ range N, c n * (s * u) ^ (2 * n) / ((2 * n).factorial : ℝ)
      = ∑ n ∈ range N, c n * s ^ (2 * n) * (2 / (((2 * n).factorial : ℝ) * (2 * j + 2 * n + 1))) := by
  simp_rw [mul_sum]
  rw [intervalIntegral.integral_finsetSum
    (fun n _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine sum_congr rfl (fun n _ => ?_)
  have h : (fun u : ℝ => u ^ (2 * j) * (c n * (s * u) ^ (2 * n) / ((2 * n).factorial : ℝ)))
      = fun u => (c n * s ^ (2 * n) / ((2 * n).factorial : ℝ)) * u ^ (2 * (j + n)) := by
    funext u; rw [mul_pow, mul_add, pow_add]; ring
  rw [h, intervalIntegral.integral_const_mul, integral_unit_pow_even]
  push_cast
  field_simp

/-- The cosine moment of the unit interval as a finite sum with remainder:
`|∫_{-1}^{1} u^{2j} cos(σu) - Σ_{n<N} (-1)^n σ^{2n} · 2/((2n)!(2j+2n+1))| ≤ 2|σ|^{2N}/((2N)!(2j+2N+1))`.
After `setIntegral_box_eq_scale` it is the entry `ĉ_j(τ)` of the block (`σ = aτ`). -/
theorem unitCos_moment (j N : ℕ) (σ : ℝ) :
    |(∫ u in (-1 : ℝ)..1, u ^ (2 * j) * Real.cos (σ * u))
      - ∑ n ∈ Finset.range N,
          (-1 : ℝ) ^ n * σ ^ (2 * n) * (2 / (((2 * n).factorial : ℝ) * (2 * j + 2 * n + 1)))|
      ≤ 2 * |σ| ^ (2 * N) / (((2 * N).factorial : ℝ) * (2 * j + 2 * N + 1)) := by
  rw [← integral_pow_mul_taylor j N σ (fun n => (-1 : ℝ) ^ n), ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hpt : ∀ u : ℝ, |u ^ (2 * j) * Real.cos (σ * u) - u ^ (2 * j) *
      ∑ n ∈ range N, (-1 : ℝ) ^ n * (σ * u) ^ (2 * n) / ((2 * n).factorial : ℝ)|
      ≤ (|σ| ^ (2 * N) / ((2 * N).factorial : ℝ)) * u ^ (2 * (j + N)) := by
    intro u
    have h2 : 0 ≤ u ^ (2 * j) := by rw [pow_mul]; positivity
    rw [← mul_sub, abs_mul, abs_of_nonneg h2]
    calc u ^ (2 * j) * |Real.cos (σ * u) - _|
        ≤ u ^ (2 * j) * (|σ * u| ^ (2 * N) / ((2 * N).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_cos_sub_taylor_le (σ * u) N) h2
      _ = _ := by rw [abs_mul, mul_pow, (even_two_mul N).pow_abs u]; ring
  calc _ ≤ _ := intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ u in (-1 : ℝ)..1, (|σ| ^ (2 * N) / ((2 * N).factorial : ℝ)) * u ^ (2 * (j + N)) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) (fun u _ => hpt u)
    _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_unit_pow_even]
        push_cast
        field_simp

/-- The `cosh` moment of the unit interval as a finite sum with a one-sided remainder:
`0 ≤ ∫_{-1}^{1} u^{2j} cosh(βu) - Σ_{n<N} β^{2n} · 2/((2n)!(2j+2n+1)) ≤ 2 cosh β · β^{2N}/((2N)!(2j+2N+1))`.
After `setIntegral_box_eq_scale` it is the entry `M₀_j` of the block (`β = a/2`). -/
theorem unitCosh_moment (j N : ℕ) (β : ℝ) :
    0 ≤ (∫ u in (-1 : ℝ)..1, u ^ (2 * j) * Real.cosh (β * u))
        - ∑ n ∈ Finset.range N, β ^ (2 * n) * (2 / (((2 * n).factorial : ℝ) * (2 * j + 2 * n + 1))) ∧
    (∫ u in (-1 : ℝ)..1, u ^ (2 * j) * Real.cosh (β * u))
        - ∑ n ∈ Finset.range N, β ^ (2 * n) * (2 / (((2 * n).factorial : ℝ) * (2 * j + 2 * n + 1)))
      ≤ 2 * Real.cosh β * β ^ (2 * N) / (((2 * N).factorial : ℝ) * (2 * j + 2 * N + 1)) := by
  have hT := integral_pow_mul_taylor j N β (fun _ => 1)
  simp only [one_mul] at hT
  rw [← hT, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [← mul_sub]
  have hint : IntervalIntegrable (fun u : ℝ => u ^ (2 * j) * (Real.cosh (β * u) -
      ∑ n ∈ range N, (β * u) ^ (2 * n) / ((2 * n).factorial : ℝ))) MeasureTheory.volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine ⟨intervalIntegral.integral_nonneg (by norm_num) (fun u _ => ?_), ?_⟩
  · exact mul_nonneg (by rw [pow_mul]; positivity) (cosh_sub_taylor (β * u) N).1
  have hpt : ∀ u ∈ Set.Icc (-1 : ℝ) 1, u ^ (2 * j) * (Real.cosh (β * u) -
      ∑ n ∈ range N, (β * u) ^ (2 * n) / ((2 * n).factorial : ℝ))
      ≤ (Real.cosh β * β ^ (2 * N) / ((2 * N).factorial : ℝ)) * u ^ (2 * (j + N)) := by
    intro u hu
    have h2 : 0 ≤ u ^ (2 * j) := by rw [pow_mul]; positivity
    have hc : Real.cosh (β * u) ≤ Real.cosh β := by
      rw [Real.cosh_le_cosh, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg β) (abs_le.mpr hu)
    calc u ^ (2 * j) * (Real.cosh (β * u) - _)
        ≤ u ^ (2 * j) * (Real.cosh (β * u) * (β * u) ^ (2 * N) / ((2 * N).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (cosh_sub_taylor (β * u) N).2 h2
      _ ≤ u ^ (2 * j) * (Real.cosh β * (β * u) ^ (2 * N) / ((2 * N).factorial : ℝ)) := by
          gcongr
          rw [pow_mul]; positivity
      _ = _ := by rw [mul_pow]; ring
  calc _ ≤ ∫ u in (-1 : ℝ)..1,
        (Real.cosh β * β ^ (2 * N) / ((2 * N).factorial : ℝ)) * u ^ (2 * (j + N)) :=
        intervalIntegral.integral_mono_on (by norm_num) hint
          (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
    _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_unit_pow_even]
        push_cast
        field_simp

end RH.LevelThree.KernelBlock

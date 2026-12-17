-- MOVED from intake/raw/plans_2026-11-07/weil_positivity/WeilStepEnd.lean@b7e95cc6c (whole file, raw).
import Vendor.FLT.Definitions.Def_DualIsogenyAPI
import Mathlib

/-!
Scratch (work_weil/pos): the Weil step in genus one, stated on FLT's `DualEndData`.

If `φ + φ' = t` and `φ φ' = φ' φ = n`, then the norm of `a + b φ` is `a² + t a b + n b²`
(`DualEndData.intLinComb`).  Positivity of that norm at `(a, b) = (-t, 2)` is `t² ≤ 4 n`, and then
`|t| ≤ 2 √n`.  The second half: two `DualEndData` of the same `φ` differ by a relation
`(t - t') φ = n - n'`, so they agree as soon as no nonzero multiple of `φ` is an integer.
-/

namespace WeilPos.StepEnd -- MOVE: was `namespace WeilPos`; nested because four of its names are HasseElliptic's

open AddMonoid.End

variable {A : Type*} [AddCommGroup A] {φ : AddMonoid.End A}

/-- The norm of `-t + 2 φ` is `4 n - t²`. -/
theorem norm_intLinComb_neg_trace_two (D : DualEndData φ) :
    (D.intLinComb (-D.trace) 2).norm = 4 * D.norm - D.trace ^ 2 := by
  simp only [DualEndData.intLinComb_norm]; ring

/-- **The Weil step (algebraic form).**  Nonnegativity of the norm of `-t + 2 φ` gives `t² ≤ 4 n`. -/
theorem trace_sq_le_four_norm (D : DualEndData φ) (hpos : 0 ≤ (D.intLinComb (-D.trace) 2).norm) :
    D.trace ^ 2 ≤ 4 * D.norm := by
  rw [norm_intLinComb_neg_trace_two] at hpos; linarith

/-- Strict form: positivity of the norm of `-t + 2 φ` gives `t² < 4 n`. -/
theorem trace_sq_lt_four_norm (D : DualEndData φ) (hpos : 0 < (D.intLinComb (-D.trace) 2).norm) :
    D.trace ^ 2 < 4 * D.norm := by
  rw [norm_intLinComb_neg_trace_two] at hpos; linarith

/-- `t² ≤ 4 n` is `|t| ≤ 2 √n`. -/
theorem abs_le_two_sqrt_of_sq_le {t n : ℤ} (h : t ^ 2 ≤ 4 * n) :
    |(t : ℝ)| ≤ 2 * Real.sqrt n := by
  have hn : (0 : ℝ) ≤ n := by
    have : (0 : ℤ) ≤ n := by nlinarith [sq_nonneg t]
    exact_mod_cast this
  have h' : (t : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by exact_mod_cast h
  rw [show (2 : ℝ) * Real.sqrt n = Real.sqrt (4 * n) by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]]
  exact Real.abs_le_sqrt h'

/-- In the case `t² ≤ 4 n`, both complex roots of `X² - t X + n` have absolute value `√n`
(the Weil-number form of the bound). -/
theorem norm_root_eq_sqrt {t n : ℤ} (h : t ^ 2 ≤ 4 * n) {α : ℂ}
    (hα : α ^ 2 - (t : ℂ) * α + (n : ℂ) = 0) : ‖α‖ = Real.sqrt n := by
  -- write `α = x + i y`; the real and imaginary parts of the equation
  have hre := congrArg Complex.re hα
  have him := congrArg Complex.im hα
  simp only [pow_two, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.zero_im] at hre him
  set x := α.re
  set y := α.im
  have hn : (0 : ℝ) ≤ n := by
    have : (0 : ℤ) ≤ n := by nlinarith [sq_nonneg t]
    exact_mod_cast this
  have h' : (t : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by exact_mod_cast h
  -- `him : 2 x y - t y = 0`, so `y = 0` or `x = t / 2`
  have hsq : x ^ 2 + y ^ 2 = n := by
    have hy : y * (2 * x - t) = 0 := by linarith
    rcases mul_eq_zero.1 hy with hy0 | hx
    · -- real root: then `(2x - t)² = t² - 4n ≤ 0`, so `t² = 4n`, `x = t/2`
      have hy0' : y = 0 := hy0
      rw [hy0'] at hre
      have hreal : (2 * x - t) ^ 2 = t ^ 2 - 4 * n := by nlinarith
      have h0 : (2 * x - t) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      have hx : 2 * x = t := by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h0]
      rw [hy0']; nlinarith
    · have hx' : x = t / 2 := by linarith
      rw [hx'] at hre ⊢; nlinarith
  rw [← Real.sqrt_sq (norm_nonneg α), Complex.sq_norm, Complex.normSq_apply]
  congr 1
  nlinarith [hsq]

/-- Two `DualEndData` of the same `φ` satisfy `(t - t') φ = n - n'`. -/
theorem trace_sub_mul_eq (D D' : DualEndData φ) :
    ((D.trace - D'.trace : ℤ) : AddMonoid.End A) * φ = ((D.norm - D'.norm : ℤ) : AddMonoid.End A) := by
  have h1 : D.dual - D'.dual = ((D.trace - D'.trace : ℤ) : AddMonoid.End A) := by
    rw [D.dual_eq, D'.dual_eq]; push_cast; abel
  have h2 : φ * (D.dual - D'.dual) = ((D.norm - D'.norm : ℤ) : AddMonoid.End A) := by
    rw [mul_sub, D.mul_dual, D'.mul_dual]; push_cast; rfl
  rw [← h1, ← h2, h1]
  exact ((Int.cast_commute _ φ).eq)

/-- If no nonzero integer multiple of `φ` is an integer, and the integers act faithfully on `A`,
all `DualEndData` of `φ` have the same trace and norm. -/
theorem trace_norm_unique
    (hfaith : ∀ c : ℤ, ((c : AddMonoid.End A) = 0) → c = 0)
    (hirr : ∀ e c : ℤ, e ≠ 0 → (e : AddMonoid.End A) * φ ≠ (c : AddMonoid.End A))
    (D D' : DualEndData φ) : D.trace = D'.trace ∧ D.norm = D'.norm := by
  have h := trace_sub_mul_eq D D'
  by_cases hs : D.trace - D'.trace = 0
  · refine ⟨by linarith, ?_⟩
    rw [hs, Int.cast_zero, zero_mul] at h
    have := hfaith _ h.symm
    linarith
  · exact absurd h (hirr _ _ hs)

end WeilPos.StepEnd -- MOVE: was `end WeilPos`

#print axioms WeilPos.StepEnd.norm_intLinComb_neg_trace_two -- MOVE: namespace
#print axioms WeilPos.StepEnd.trace_sq_le_four_norm -- MOVE: namespace
#print axioms WeilPos.StepEnd.trace_sq_lt_four_norm -- MOVE: namespace
#print axioms WeilPos.StepEnd.abs_le_two_sqrt_of_sq_le -- MOVE: namespace
#print axioms WeilPos.StepEnd.norm_root_eq_sqrt -- MOVE: namespace
#print axioms WeilPos.StepEnd.trace_sub_mul_eq -- MOVE: namespace
#print axioms WeilPos.StepEnd.trace_norm_unique -- MOVE: namespace

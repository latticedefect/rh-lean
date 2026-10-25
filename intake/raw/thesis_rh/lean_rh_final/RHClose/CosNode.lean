import RHClose.NodeTransform
import RHClose.CertifiedConstants24
import RiemannHypothesis.TaylorTails
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Brick 4d: `cos(τ log 2)` at a rational node, in integers

The Taylor terms of `cos` at `x = P/Q` are `NodeTransform.tReal P Q m`, produced by the floored recurrence `tSeq`;
summing the list `tList` gives a value and an error count with `|cosPartial M (P/Q) − listVal/2^p| ≤ listErr/2^p`
(`cos_partial_encl`). At a node `τ = P/Q ≤ 45` the argument `τ log 2` is replaced by `τ ℓ₀`, `ℓ₀ = 693147180559945309417231/10²⁴`
(`CertifiedConstants24.log_two_bounds`), at cost `≤ 45·2/10²⁴` (`Real.abs_cos_sub_cos_le`), and the Taylor tail at
`|x| ≤ 32`, `M = 65` is `≤ 2·32^{130}/130!` (`TaylorTails.abs_cos_sub_cosPartial_le_of_abs_le`): **`cos_node_encl`**.
-/

namespace RHClose.CosNode

open Finset RHClose.NodeTransform RiemannHypothesis.TaylorTails
open scoped Nat

/-- Sum of the values in a recurrence list. -/
def listVal (l : List (ℤ × ℕ)) : ℤ := (l.map Prod.fst).sum

/-- Sum of the error counts. -/
def listErr (l : List (ℤ × ℕ)) : ℕ := (l.map Prod.snd).sum

theorem tListFrom_sums (p P Q : ℕ) : ∀ (k m : ℕ),
    listVal (tListFrom P Q k m (tSeq p P Q m)) = ∑ i ∈ range k, (tSeq p P Q (m + i)).1 ∧
      listErr (tListFrom P Q k m (tSeq p P Q m)) = ∑ i ∈ range k, (tSeq p P Q (m + i)).2
  | 0, m => by simp [tListFrom, listVal, listErr]
  | k + 1, m => by
    have ih := tListFrom_sums p P Q k (m + 1)
    have hstep : tStep P Q m (tSeq p P Q m) = tSeq p P Q (m + 1) := rfl
    simp only [tListFrom, listVal, listErr, List.map_cons, List.sum_cons, hstep] at ih ⊢
    rw [ih.1, ih.2, sum_range_succ', sum_range_succ']
    simp only [add_zero, show ∀ i, m + 1 + i = m + (i + 1) from fun i => by ring]
    constructor <;> ring

/-- **The Taylor polynomial of `cos` at `P/Q`, enclosed.** -/
theorem cos_partial_encl (p : ℕ) {P Q : ℕ} (hQ : 0 < Q) (M : ℕ) :
    |cosPartial M ((P : ℝ) / Q) - (listVal (tList p P Q M) : ℝ) / 2 ^ p| ≤ (listErr (tList p P Q M) : ℝ) / 2 ^ p := by
  obtain ⟨hv, he⟩ := tListFrom_sums p P Q M 0
  unfold tList
  rw [hv, he]
  simp only [zero_add]
  have hc : cosPartial M ((P : ℝ) / Q) = ∑ k ∈ range M, tReal P Q k := by
    unfold cosPartial tReal; rfl
  rw [hc]
  push_cast
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => tSeq_encl p hQ k)

/-- The lower end `ℓ₀` of `log 2`, times `10²⁴`. -/
def ell0 : ℕ := 693147180559945309417231

/-- The node value of `cos(τ log 2)` at `τ = P/Q`: the pipeline at `x = P ℓ₀/(Q 10²⁴)`, `M = 65`, scale `2^200`. -/
def cosV (P Q : ℕ) : ℤ := listVal (tList 200 (P * ell0) (Q * 10 ^ 24) 65)

def cosE (P Q : ℕ) : ℕ := listErr (tList 200 (P * ell0) (Q * 10 ^ 24) 65)

/-- **`cos(τ log 2)` at a rational node, enclosed.** -/
theorem cos_node_encl {P Q : ℕ} (hQ : 0 < Q) (hPQ : P ≤ 45 * Q) :
    |Real.cos ((P : ℝ) / Q * Real.log 2) - (cosV P Q : ℝ) / 2 ^ 200| ≤
      (cosE P Q : ℝ) / 2 ^ 200 + 2 * ((32 : ℝ) ^ (2 * 65) / ((2 * 65)! : ℝ)) + 45 * (2 / 10 ^ 24) := by
  obtain ⟨l1, l2⟩ := RHClose.CertifiedConstants24.log_two_bounds
  have hpipe := cos_partial_encl 200 (P := P * ell0) (Q := Q * 10 ^ 24) (Nat.mul_pos hQ (pow_pos (by norm_num) _)) 65
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hτ0 : (0 : ℝ) ≤ (P : ℝ) / Q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hτ45 : (P : ℝ) / Q ≤ 45 := by rw [div_le_iff₀ hQ']; exact_mod_cast hPQ
  set x0 : ℝ := ((P * ell0 : ℕ) : ℝ) / ((Q * 10 ^ 24 : ℕ) : ℝ)
  have hx0 : x0 = (P : ℝ) / Q * ((ell0 : ℝ) / 10 ^ 24) := by
    simp only [x0]; push_cast; field_simp; norm_num
  have hℓ : (ell0 : ℝ) / 10 ^ 24 = 693147180559945309417231 / 10 ^ 24 := by unfold ell0; push_cast; rfl
  -- Lipschitz in the argument
  have hlip : |Real.cos ((P : ℝ) / Q * Real.log 2) - Real.cos x0| ≤ 45 * (2 / 10 ^ 24) := by
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [hx0, hℓ, ← mul_sub, abs_mul, abs_of_nonneg hτ0]
    have hd : |Real.log 2 - 693147180559945309417231 / 10 ^ 24| ≤ 2 / 10 ^ 24 := by
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul hτ45 hd (abs_nonneg _) (by norm_num)
  -- the Taylor tail
  have hzb : |x0| ≤ 32 := by
    rw [hx0, hℓ]
    have h7 : (693147180559945309417231 / 10 ^ 24 : ℝ) ≤ 7 / 10 := by norm_num
    have h0 : (0 : ℝ) ≤ 693147180559945309417231 / 10 ^ 24 := by norm_num
    rw [abs_of_nonneg (mul_nonneg hτ0 h0)]
    calc (P : ℝ) / Q * (693147180559945309417231 / 10 ^ 24) ≤ 45 * (7 / 10) :=
          mul_le_mul hτ45 h7 h0 (by norm_num)
      _ ≤ 32 := by norm_num
  have hbJ : (32 : ℝ) ^ 2 ≤ ((2 * (65 : ℕ) + 1) * (2 * (65 : ℕ) + 2) : ℝ) / 2 := by norm_num
  have htail : |Real.cos x0 - cosPartial 65 x0| ≤ 2 * ((32 : ℝ) ^ (2 * 65) / ((2 * 65)! : ℝ)) :=
    abs_cos_sub_cosPartial_le_of_abs_le (z := x0) (b := 32) 65 hzb hbJ
  unfold cosV cosE
  have key : Real.cos ((P : ℝ) / Q * Real.log 2) - (listVal (tList 200 (P * ell0) (Q * 10 ^ 24) 65) : ℝ) / 2 ^ 200 =
      (Real.cos ((P : ℝ) / Q * Real.log 2) - Real.cos x0) + (Real.cos x0 - cosPartial 65 x0) +
        (cosPartial 65 x0 - (listVal (tList 200 (P * ell0) (Q * 10 ^ 24) 65) : ℝ) / 2 ^ 200) := by ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  linarith

end RHClose.CosNode

#print axioms RHClose.CosNode.cos_partial_encl
#print axioms RHClose.CosNode.cos_node_encl

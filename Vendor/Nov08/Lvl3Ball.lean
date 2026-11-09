-- VENDORED from intake/raw/plans_2026-11-08/level_three/kernel_block/KernelBlock/Ball.lean@9fa08b72 (whole file; commit 9fa08b72, the kernel check of the 70 x 70 block, module Ball): the module laid out at Gate A as Plans.Nov08.Lvl3Ball, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Ball — enclosures and the positivity certificate

The kernel knows the block's entries only up to a radius. Two pieces of algebra turn that into positivity of the form: the error
of a product of enclosed numbers (`ball_mul`, `ball_mul3`), and positivity of `dᵀBd` from a rational `LDLᵀ` with a
diagonally dominant remainder that absorbs the entry radii (`psd_of_cert`).
-/

namespace RH.LevelThree.KernelBlock

open Finset

theorem ball_mul {x y mx my rx ry : ℝ} (hx : |x - mx| ≤ rx) (hy : |y - my| ≤ ry) :
    |x * y - mx * my| ≤ |mx| * ry + |my| * rx + rx * ry := by
  have hrx : 0 ≤ rx := (abs_nonneg _).trans hx
  have hry : 0 ≤ ry := (abs_nonneg _).trans hy
  have e : x * y - mx * my = mx * (y - my) + my * (x - mx) + (x - mx) * (y - my) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hrx

/-- The triple-product enclosure: `|xyh − x₀y₀h₀| ≤ (|x₀|+e)(|y₀|+e')(|h₀|+r) − |x₀||y₀||h₀|`. -/
theorem ball_mul3 {x y h mx my mh ex ey rh : ℝ} (hx : |x - mx| ≤ ex) (hy : |y - my| ≤ ey) (hh : |h - mh| ≤ rh) :
    |x * y * h - mx * my * mh| ≤ (|mx| + ex) * (|my| + ey) * (|mh| + rh) - |mx| * |my| * |mh| := by
  have h1 := ball_mul hx hy
  have h2 := ball_mul (x := x * y) (y := h) (mx := mx * my) (my := mh) h1 hh
  rw [abs_mul mx my] at h2
  calc |x * y * h - mx * my * mh|
      ≤ |mx| * |my| * rh + |mh| * (|mx| * ey + |my| * ex + ex * ey) + (|mx| * ey + |my| * ex + ex * ey) * rh := h2
    _ = (|mx| + ex) * (|my| + ey) * (|mh| + rh) - |mx| * |my| * |mh| := by ring

/-- **Positivity from a certificate.** If `|B_{ik} − A_{ik}| ≤ R_{ik}`, `ρ_i ≥ (Σ_k R_{ik} + Σ_k R_{ki})/2`, `D ≥ 0`, and the
remainder `E = A − diag ρ − L D Lᵀ` satisfies `Σ_{k≠i} (|E_{ik}| + |E_{ki}|) ≤ 2 E_{ii}`, then `0 ≤ dᵀBd` for every `d`. -/
theorem psd_of_cert {n : ℕ} (B A R L : Fin n → Fin n → ℝ) (ρ D : Fin n → ℝ)
    (hBA : ∀ i k, |B i k - A i k| ≤ R i k)
    (hρ : ∀ i, (∑ k, R i k + ∑ k, R k i) / 2 ≤ ρ i)
    (hD : ∀ t, 0 ≤ D t)
    (hdd : ∀ i, ∑ k ∈ univ.erase i,
        (|A i k - (if i = k then ρ i else 0) - ∑ t, L i t * D t * L k t|
          + |A k i - (if k = i then ρ k else 0) - ∑ t, L k t * D t * L i t|)
        ≤ 2 * (A i i - ρ i - ∑ t, L i t * D t * L i t)) :
    ∀ d : Fin n → ℝ, 0 ≤ ∑ i, ∑ k, d i * d k * B i k := by
  intro d
  set E : Fin n → Fin n → ℝ := fun i k => A i k - (if i = k then ρ i else 0) - ∑ t, L i t * D t * L k t with hE
  -- the LDLᵀ part is a sum of squares
  have hldl : 0 ≤ ∑ i, ∑ k, d i * d k * ∑ t, L i t * D t * L k t := by
    have h : ∑ i, ∑ k, d i * d k * ∑ t, L i t * D t * L k t = ∑ t, D t * (∑ i, d i * L i t) ^ 2 := by
      have e1 : ∀ i k, d i * d k * ∑ t, L i t * D t * L k t = ∑ t, d i * d k * (L i t * D t * L k t) :=
        fun i k => by rw [Finset.mul_sum]
      simp_rw [e1]
      have e2 : ∀ i, ∑ k, ∑ t, d i * d k * (L i t * D t * L k t) = ∑ t, ∑ k, d i * d k * (L i t * D t * L k t) :=
        fun i => Finset.sum_comm
      simp_rw [e2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hD t) (sq_nonneg _)
  -- the remainder is positive by diagonal dominance
  have hdom : 0 ≤ ∑ i, ∑ k, d i * d k * E i k := by
    have hoff : ∀ i, ∑ k, d i * d k * E i k
        = d i ^ 2 * E i i + ∑ k ∈ univ.erase i, d i * d k * E i k := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    simp_rw [hoff]
    rw [Finset.sum_add_distrib]
    have hlow : ∀ i, ∑ k ∈ univ.erase i, d i * d k * E i k
        ≥ -∑ k ∈ univ.erase i, (d i ^ 2 + d k ^ 2) / 2 * |E i k| := by
      intro i
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : |d i * d k * E i k| ≤ (d i ^ 2 + d k ^ 2) / 2 * |E i k| := by
        rw [abs_mul, abs_mul]
        have : |d i| * |d k| ≤ (d i ^ 2 + d k ^ 2) / 2 := by
          nlinarith [sq_nonneg (|d i| - |d k|), sq_abs (d i), sq_abs (d k)]
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      linarith [neg_abs_le (d i * d k * E i k)]
    have hsum_low : ∑ i, ∑ k ∈ univ.erase i, d i * d k * E i k
        ≥ -∑ i, ∑ k ∈ univ.erase i, (d i ^ 2 + d k ^ 2) / 2 * |E i k| := by
      rw [ge_iff_le, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ => hlow i
    -- regroup Σ_i Σ_{k≠i} (d_i² + d_k²)/2 |E_ik| as Σ_i d_i² Σ_{k≠i} (|E_ik| + |E_ki|)/2
    have hregroup : ∑ i, ∑ k ∈ univ.erase i, (d i ^ 2 + d k ^ 2) / 2 * |E i k|
        = ∑ i, d i ^ 2 * (∑ k ∈ univ.erase i, (|E i k| + |E k i|) / 2) := by
      have hsplit : ∑ i, ∑ k ∈ univ.erase i, (d i ^ 2 + d k ^ 2) / 2 * |E i k|
          = ∑ i, ∑ k ∈ univ.erase i, d i ^ 2 / 2 * |E i k| + ∑ i, ∑ k ∈ univ.erase i, d k ^ 2 / 2 * |E i k| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hswap : ∑ i, ∑ k ∈ univ.erase i, d k ^ 2 / 2 * |E i k| = ∑ i, ∑ k ∈ univ.erase i, d i ^ 2 / 2 * |E k i| := by
        have h1 : ∀ i, ∑ k ∈ univ.erase i, d k ^ 2 / 2 * |E i k|
            = ∑ k, if k = i then 0 else d k ^ 2 / 2 * |E i k| := by
          intro i
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), if_pos rfl, add_zero]
          exact Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)]
        have h2 : ∀ i, ∑ k ∈ univ.erase i, d i ^ 2 / 2 * |E k i|
            = ∑ k, if i = k then 0 else d i ^ 2 / 2 * |E k i| := by
          intro i
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), if_pos rfl, add_zero]
          exact Finset.sum_congr rfl fun k hk => by rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hk))]
        simp_rw [h1, h2]
        rw [Finset.sum_comm]
      rw [hsplit, hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hdiag : ∀ i, d i ^ 2 * (∑ k ∈ univ.erase i, (|E i k| + |E k i|) / 2) ≤ d i ^ 2 * E i i := by
      intro i
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have := hdd i
      have hEii : E i i = A i i - ρ i - ∑ t, L i t * D t * L i t := by simp [hE]
      rw [hEii, ← Finset.sum_div]
      have e : ∑ k ∈ univ.erase i, (|E i k| + |E k i|)
          = ∑ k ∈ univ.erase i,
            (|A i k - (if i = k then ρ i else 0) - ∑ t, L i t * D t * L k t|
              + |A k i - (if k = i then ρ k else 0) - ∑ t, L k t * D t * L i t|) := rfl
      rw [e]
      linarith
    have : ∑ i, d i ^ 2 * E i i ≥ ∑ i, ∑ k ∈ univ.erase i, (d i ^ 2 + d k ^ 2) / 2 * |E i k| := by
      rw [hregroup, ge_iff_le]
      exact Finset.sum_le_sum fun i _ => hdiag i
    linarith
  -- the radii are absorbed by ρ
  have hrad : ∑ i, ∑ k, d i * d k * B i k ≥ ∑ i, ∑ k, d i * d k * A i k - ∑ i, d i ^ 2 * ρ i := by
    have hR0 : ∀ i k, 0 ≤ R i k := fun i k => (abs_nonneg _).trans (hBA i k)
    have h1 : ∑ i, ∑ k, d i * d k * (B i k - A i k) ≥ -∑ i, ∑ k, (d i ^ 2 + d k ^ 2) / 2 * R i k := by
      rw [ge_iff_le, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have : |d i * d k * (B i k - A i k)| ≤ (d i ^ 2 + d k ^ 2) / 2 * R i k := by
        rw [abs_mul, abs_mul]
        have hdd' : |d i| * |d k| ≤ (d i ^ 2 + d k ^ 2) / 2 := by
          nlinarith [sq_nonneg (|d i| - |d k|), sq_abs (d i), sq_abs (d k)]
        exact mul_le_mul hdd' (hBA i k) (abs_nonneg _) (by positivity)
      linarith [neg_abs_le (d i * d k * (B i k - A i k))]
    have h2 : ∑ i, ∑ k, (d i ^ 2 + d k ^ 2) / 2 * R i k = ∑ i, d i ^ 2 * ((∑ k, R i k + ∑ k, R k i) / 2) := by
      have hs : ∑ i, ∑ k, (d i ^ 2 + d k ^ 2) / 2 * R i k
          = ∑ i, ∑ k, d i ^ 2 / 2 * R i k + ∑ i, ∑ k, d k ^ 2 / 2 * R i k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hs, Finset.sum_comm (f := fun i k => d k ^ 2 / 2 * R i k), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have h3 : ∑ i, d i ^ 2 * ((∑ k, R i k + ∑ k, R k i) / 2) ≤ ∑ i, d i ^ 2 * ρ i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hρ i) (sq_nonneg _)
    have h4 : ∑ i, ∑ k, d i * d k * B i k
        = ∑ i, ∑ k, d i * d k * A i k + ∑ i, ∑ k, d i * d k * (B i k - A i k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h4]
    linarith
  -- dᵀAd = Σ ρ_i d_i² + dᵀ(LDLᵀ)d + dᵀEd
  have hA : ∑ i, ∑ k, d i * d k * A i k
      = ∑ i, d i ^ 2 * ρ i + ∑ i, ∑ k, d i * d k * ∑ t, L i t * D t * L k t + ∑ i, ∑ k, d i * d k * E i k := by
    have hE' : ∀ i k, A i k = (if i = k then ρ i else 0) + ∑ t, L i t * D t * L k t + E i k := by
      intro i k; simp only [hE]; ring
    have hdiagsum : ∀ i, ∑ k, d i * d k * (if i = k then ρ i else 0) = d i ^ 2 * ρ i := by
      intro i
      rw [Finset.sum_eq_single i (fun k _ hk => by rw [if_neg (Ne.symm hk), mul_zero]) (fun h => absurd (Finset.mem_univ i) h),
        if_pos rfl]
      ring
    simp_rw [hE', mul_add, Finset.sum_add_distrib, hdiagsum]
  linarith

end RH.LevelThree.KernelBlock

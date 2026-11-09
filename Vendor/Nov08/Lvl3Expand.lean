-- VENDORED from intake/raw/plans_2026-11-08/level_three/kernel_block/KernelBlock/Expand.lean@9fa08b72 (whole file; commit 9fa08b72, the kernel check of the 70 x 70 block, module Expand): the module laid out at Gate A as Plans.Nov08.Lvl3Expand, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Vendor.Nov08.Lvl3Defs
import Vendor.Nov08.Lvl3Series

/-!
# Expand — the Legendre transforms as finite sums with remainders

The block's entries are computed by the kernel from the Taylor coefficients of the transforms of the Legendre polynomials,
`Ĉ_i(σ) = Σ_n (−1)^n kc_{in} σ^{2n} + R` and `∫ q_i(u) cosh(βu) du = Σ_n kc_{in} β^{2n} + R'`, with
`kc_{in} = Σ_j legC i j · 2/((2n)!(2j+2n+1))` (`kc`) and remainders bounded through `Series.unitCos_moment`,
`Series.unitCosh_moment` (`cosQ_expand`, `coshQ_expand`).
-/

namespace RH.LevelThree.KernelBlock

open Finset

/-- `kc i n = Σ_j legC i j · 2/((2n)!(2j+2n+1))`: up to the sign `(−1)^n`, the coefficient of `σ^{2n}` in `Ĉ_i(σ)`. -/
def kc (i n : ℕ) : ℚ :=
  ∑ j ∈ range nJ, legC i j * (2 / (((2 * n).factorial : ℚ) * (2 * (j : ℚ) + 2 * n + 1)))

/-- `epsC i N = Σ_j |legC i j| · 2/((2N)!(2j+2N+1))`: the remainder constant of `Ĉ_i` at order `N`. -/
def epsC (i N : ℕ) : ℚ :=
  ∑ j ∈ range nJ, |legC i j| * (2 / (((2 * N).factorial : ℚ) * (2 * (j : ℚ) + 2 * N + 1)))

theorem legQ_integral_split (i : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ u in (-1 : ℝ)..1, legQ i u * g u
      = ∑ j ∈ range nJ, ((legC i j : ℚ) : ℝ) * ∫ u in (-1 : ℝ)..1, u ^ (2 * j) * g u := by
  unfold legQ
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  · intro j _
    exact ((continuous_const.mul (continuous_pow _)).mul hg).intervalIntegrable _ _

/-- **`Ĉ_i` to order `N`.** `|Ĉ_i(σ) − Σ_{n<N} (−1)^n kc_{in} σ^{2n}| ≤ epsC_i · |σ|^{2N}`. -/
theorem cosQ_expand (i N : ℕ) (σ : ℝ) :
    |cosQ i σ - ∑ n ∈ range N, (-1 : ℝ) ^ n * ((kc i n : ℚ) : ℝ) * σ ^ (2 * n)|
      ≤ ((epsC i N : ℚ) : ℝ) * |σ| ^ (2 * N) := by
  unfold cosQ
  rw [legQ_integral_split i (g := fun u => Real.cos (σ * u)) (by fun_prop)]
  have hsum : ∑ n ∈ range N, (-1 : ℝ) ^ n * ((kc i n : ℚ) : ℝ) * σ ^ (2 * n)
      = ∑ j ∈ range nJ, ((legC i j : ℚ) : ℝ) * ∑ n ∈ range N,
          (-1 : ℝ) ^ n * σ ^ (2 * n) * (2 / (((2 * n).factorial : ℝ) * (2 * j + 2 * n + 1))) := by
    unfold kc
    push_cast
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => by ring
  rw [hsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold epsC
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_sub, abs_mul]
  have h := unitCos_moment j N σ
  calc |((legC i j : ℚ) : ℝ)| * |(∫ u in (-1 : ℝ)..1, u ^ (2 * j) * Real.cos (σ * u)) - _|
      ≤ |((legC i j : ℚ) : ℝ)| * (2 * |σ| ^ (2 * N) / (((2 * N).factorial : ℝ) * (2 * j + 2 * N + 1))) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = |((legC i j : ℚ) : ℝ)| * (2 / (((2 * N).factorial : ℝ) * (2 * j + 2 * N + 1))) * |σ| ^ (2 * N) := by ring

/-- **`∫ q_i(u) cosh(βu)` to order `N`.** `|· − Σ_{n<N} kc_{in} β^{2n}| ≤ epsC_i · cosh β · β^{2N}`. -/
theorem coshQ_expand (i N : ℕ) (β : ℝ) :
    |coshQ i β - ∑ n ∈ range N, ((kc i n : ℚ) : ℝ) * β ^ (2 * n)|
      ≤ ((epsC i N : ℚ) : ℝ) * Real.cosh β * β ^ (2 * N) := by
  unfold coshQ
  rw [legQ_integral_split i (g := fun u => Real.cosh (β * u)) (by fun_prop)]
  have hsum : ∑ n ∈ range N, ((kc i n : ℚ) : ℝ) * β ^ (2 * n)
      = ∑ j ∈ range nJ, ((legC i j : ℚ) : ℝ) * ∑ n ∈ range N,
          β ^ (2 * n) * (2 / (((2 * n).factorial : ℝ) * (2 * j + 2 * n + 1))) := by
    unfold kc
    push_cast
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => by ring
  rw [hsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold epsC
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_sub, abs_mul]
  obtain ⟨h0, h1⟩ := unitCosh_moment j N β
  rw [abs_of_nonneg h0]
  calc |((legC i j : ℚ) : ℝ)| * ((∫ u in (-1 : ℝ)..1, u ^ (2 * j) * Real.cosh (β * u)) - _)
      ≤ |((legC i j : ℚ) : ℝ)| * (2 * Real.cosh β * β ^ (2 * N) / (((2 * N).factorial : ℝ) * (2 * j + 2 * N + 1))) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |((legC i j : ℚ) : ℝ)| * (2 / (((2 * N).factorial : ℝ) * (2 * j + 2 * N + 1))) * Real.cosh β * β ^ (2 * N) := by
        ring

end RH.LevelThree.KernelBlock

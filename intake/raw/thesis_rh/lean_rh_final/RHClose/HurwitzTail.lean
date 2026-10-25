import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Brick 4d: Hurwitz tails `Z_j(N) = ∑_{k≥0} (k + N + ¼)^{−j}`, bounded on both sides

The tail of `archKernel(τ) − archKernel(45)` beyond `n = N` is a power series in `(τ/2)²` whose coefficients are these
constants. With `y = k + N + ¼` and `m = j − 1 ≥ 1`:
* first order, every `j ≥ 2`: `1/(m y^m) − 1/(m (y+1)^m) ≤ y^{−j} ≤ 1/(m (y−1)^m) − 1/(m y^m)` (`step_lower`,
  `step_upper`: `b^m − a^m = ∑ᵢ bⁱa^{m−1−i}` for `b − a = 1`, Mathlib `geom_sum₂_mul`), hence
  `1/(m(N+¼)^m) ≤ Z_j(N) ≤ 1/(m(N−¾)^m)` (`zTail_bounds`);
* second order, `j = 3`: `1/(2u²) + 1/(2u³) ≤ Z₃(N) ≤ 1/(2(u−½)²)`, `u = N + ¼` (`zTail_three_bounds`), from the
  rational identities `F⁺(y) − F⁺(y+1) − y^{−3} = (y²/2 − 1/16)/(y³(y²−¼)²)` and
  `F⁻(y) − F⁻(y+1) − y^{−3} = −(2y+1)/(2y³(y+1)³)`.
With a finite head, `Z_j(N) = ∑_{k<L}(k+N+¼)^{−j} + Z_j(N+L)` (`zTail_split`), the width shrinks like `(N+L)^{−j}`
(first order) or `(N+L)^{−4}` (second order, `j = 3`).

Reuse: Mathlib `geom_sum₂_mul`, `Real.summable_one_div_nat_pow`, `Summable.sum_add_tsum_nat_add`,
`tsum_le_of_sum_range_le`. Shown search: Hurwitz-zeta tail bounds (`hurwitzZeta`, `zTail`, `sum_le_integral`) —
Mathlib's `NumberTheory/LSeries/HurwitzZeta*` gives values at negative integers, `Analysis/SumIntegralComparisons`
first-order sum–integral bounds for monotone functions; neither gives two-sided tails at a point.
-/

namespace RHClose.HurwitzTail

open Finset Filter Topology

noncomputable section

/-- `Z_j(N) = ∑_{k≥0} (k + N + ¼)^{−j}`. -/
def zTail (j N : ℕ) : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + N + 1 / 4) ^ j

theorem summable_z {j N : ℕ} (hj : 2 ≤ j) (hN : 1 ≤ N) :
    Summable fun k : ℕ => 1 / ((k : ℝ) + N + 1 / 4) ^ j := by
  have hs : Summable fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ j :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

/-- `b^m − a^m ≥ m a^{m−1}` and `≤ m b^{m−1}` when `b = a + 1`, `0 ≤ a`. -/
theorem pow_sub_pow_bounds {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    (m : ℝ) * a ^ (m - 1) ≤ (a + 1) ^ m - a ^ m ∧ (a + 1) ^ m - a ^ m ≤ (m : ℝ) * (a + 1) ^ (m - 1) := by
  have hgeom := geom_sum₂_mul (a + 1) a m
  rw [show a + 1 - a = 1 by ring, mul_one] at hgeom
  rw [← hgeom]
  constructor
  · calc (m : ℝ) * a ^ (m - 1) = ∑ i ∈ range m, a ^ i * a ^ (m - 1 - i) := by
          rw [sum_congr rfl fun i hi => (by rw [← pow_add]; congr 1; have := mem_range.mp hi; omega :
            a ^ i * a ^ (m - 1 - i) = a ^ (m - 1)), sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ range m, (a + 1) ^ i * a ^ (m - 1 - i) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha (by linarith) i)
            (by positivity)
  · calc ∑ i ∈ range m, (a + 1) ^ i * a ^ (m - 1 - i)
        ≤ ∑ i ∈ range m, (a + 1) ^ i * (a + 1) ^ (m - 1 - i) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (by linarith) _)
            (by positivity)
      _ = (m : ℝ) * (a + 1) ^ (m - 1) := by
          rw [sum_congr rfl fun i hi => (by rw [← pow_add]; congr 1; have := mem_range.mp hi; omega :
            (a + 1) ^ i * (a + 1) ^ (m - 1 - i) = (a + 1) ^ (m - 1)), sum_const, card_range, nsmul_eq_mul]

/-- **Upper step**: `y^{−(m+1)} ≤ (1/(y−1)^m − 1/y^m)/m` for `y > 1`, `m ≥ 1`. -/
theorem step_upper {y : ℝ} (hy : 1 < y) {m : ℕ} (hm : 1 ≤ m) :
    1 / y ^ (m + 1) ≤ (1 / (y - 1) ^ m - 1 / y ^ m) / m := by
  set a := y - 1
  have ha : 0 < a := by simp only [a]; linarith
  have hya : y = a + 1 := by simp only [a]; ring
  rw [hya]
  obtain ⟨h1, -⟩ := pow_sub_pow_bounds ha.le m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpa : 0 < a ^ m := by positivity
  have hpb : 0 < (a + 1) ^ m := by positivity
  rw [div_sub_div _ _ hpa.ne' hpb.ne', one_mul, mul_one, div_div, le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  -- `m aᵐ bᵐ ≤ (bᵐ − aᵐ) b^{m+1}` with `b = a + 1`
  have hkey : (m : ℝ) * a ^ m ≤ ((a + 1) ^ m - a ^ m) * (a + 1) := by
    have hm1 : a ^ m = a ^ (m - 1) * a := by rw [← pow_succ]; congr 1; omega
    rw [hm1]
    nlinarith [pow_nonneg ha.le (m - 1)]
  calc a ^ m * (a + 1) ^ m * (m : ℝ) = (m * a ^ m) * (a + 1) ^ m := by ring
    _ ≤ (((a + 1) ^ m - a ^ m) * (a + 1)) * (a + 1) ^ m := mul_le_mul_of_nonneg_right hkey hpb.le
    _ = ((a + 1) ^ m - a ^ m) * (a + 1) ^ (m + 1) := by rw [pow_succ]; ring

/-- **Lower step**: `(1/y^m − 1/(y+1)^m)/m ≤ y^{−(m+1)}` for `y > 0`, `m ≥ 1`. -/
theorem step_lower {y : ℝ} (hy : 0 < y) {m : ℕ} (hm : 1 ≤ m) :
    (1 / y ^ m - 1 / (y + 1) ^ m) / m ≤ 1 / y ^ (m + 1) := by
  obtain ⟨-, h2⟩ := pow_sub_pow_bounds hy.le m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpa : 0 < y ^ m := by positivity
  have hpb : 0 < (y + 1) ^ m := by positivity
  rw [div_sub_div _ _ hpa.ne' hpb.ne', one_mul, mul_one, div_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  -- `((y+1)^m − y^m) y^{m+1} ≤ m y^m (y+1)^m`
  have hkey : ((y + 1) ^ m - y ^ m) * y ≤ (m : ℝ) * (y + 1) ^ m := by
    have hm1 : (y + 1) ^ m = (y + 1) ^ (m - 1) * (y + 1) := by rw [← pow_succ]; congr 1; omega
    have : ((y + 1) ^ m - y ^ m) * y ≤ (m : ℝ) * (y + 1) ^ (m - 1) * y :=
      mul_le_mul_of_nonneg_right h2 hy.le
    rw [hm1]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ y + 1) (m - 1)]
  calc ((y + 1) ^ m - y ^ m) * y ^ (m + 1) = (((y + 1) ^ m - y ^ m) * y) * y ^ m := by rw [pow_succ]; ring
    _ ≤ ((m : ℝ) * (y + 1) ^ m) * y ^ m := mul_le_mul_of_nonneg_right hkey hpa.le
    _ = y ^ m * (y + 1) ^ m * (m : ℝ) := by ring

theorem zTail_split {j N : ℕ} (hj : 2 ≤ j) (hN : 1 ≤ N) (L : ℕ) :
    zTail j N = ∑ k ∈ range L, 1 / ((k : ℝ) + N + 1 / 4) ^ j + zTail j (N + L) := by
  unfold zTail
  rw [← (summable_z hj hN).sum_add_tsum_nat_add L]
  congr 1
  refine tsum_congr fun k => ?_
  push_cast; ring_nf

/-- **First-order bounds**, every `j = m + 1 ≥ 2`, `N ≥ 1`. -/
theorem zTail_bounds {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    1 / ((m : ℝ) * ((N : ℝ) + 1 / 4) ^ m) ≤ zTail (m + 1) N ∧
      zTail (m + 1) N ≤ 1 / ((m : ℝ) * ((N : ℝ) - 3 / 4) ^ m) := by
  have hs := summable_z (j := m + 1) (by omega) hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set G : ℕ → ℝ := fun k => 1 / ((m : ℝ) * ((k : ℝ) + N + 1 / 4) ^ m)
  set F : ℕ → ℝ := fun k => 1 / ((m : ℝ) * ((k : ℝ) + N - 3 / 4) ^ m)
  constructor
  · -- lower: partial sums dominate `G 0 − G K`, and `G K → 0`
    have hstep : ∀ k : ℕ, G k - G (k + 1) ≤ 1 / ((k : ℝ) + N + 1 / 4) ^ (m + 1) := by
      intro k
      have h := step_lower (y := (k : ℝ) + N + 1 / 4) (by positivity) hm
      simp only [G]; push_cast
      rw [show (k : ℝ) + 1 + N + 1 / 4 = (k : ℝ) + N + 1 / 4 + 1 by ring]
      calc 1 / ((m : ℝ) * ((k : ℝ) + N + 1 / 4) ^ m) - 1 / ((m : ℝ) * ((k : ℝ) + N + 1 / 4 + 1) ^ m)
          = (1 / ((k : ℝ) + N + 1 / 4) ^ m - 1 / ((k : ℝ) + N + 1 / 4 + 1) ^ m) / m := by
            field_simp
        _ ≤ _ := h
    have hpart : ∀ K : ℕ, G 0 - G K ≤ ∑ k ∈ range K, 1 / ((k : ℝ) + N + 1 / 4) ^ (m + 1) := by
      intro K
      rw [← Finset.sum_range_sub' G K]
      exact sum_le_sum fun k _ => hstep k
    have hG : Tendsto G atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (m : ℝ) * ((k : ℝ) + N + 1 / 4) ^ m) atTop atTop := by
        refine Tendsto.const_mul_atTop hm' ?_
        exact (tendsto_pow_atTop (by omega)).comp
          (tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
      have e : G = fun k : ℕ => ((m : ℝ) * ((k : ℝ) + N + 1 / 4) ^ m)⁻¹ := funext fun k => by simp only [G, one_div]
      rw [e]; exact h1.inv_tendsto_atTop
    have hlim : Tendsto (fun K => G 0 - G K) atTop (𝓝 (G 0)) := by simpa using hG.const_sub (G 0)
    have h0 : G 0 = 1 / ((m : ℝ) * ((N : ℝ) + 1 / 4) ^ m) := by simp [G]
    rw [← h0]
    exact le_of_tendsto_of_tendsto' hlim hs.hasSum.tendsto_sum_nat hpart
  · -- upper: telescoping against `F`, `F ≥ 0`
    have hstep : ∀ k : ℕ, 1 / ((k : ℝ) + N + 1 / 4) ^ (m + 1) ≤ F k - F (k + 1) := by
      intro k
      have hy : (1 : ℝ) < (k : ℝ) + N + 1 / 4 := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
      have h := step_upper hy hm
      simp only [F]; push_cast
      rw [show (k : ℝ) + 1 + N - 3 / 4 = (k : ℝ) + N + 1 / 4 by ring,
        show (k : ℝ) + N - 3 / 4 = (k : ℝ) + N + 1 / 4 - 1 by ring]
      calc 1 / ((k : ℝ) + N + 1 / 4) ^ (m + 1) ≤ _ := h
        _ = 1 / ((m : ℝ) * ((k : ℝ) + N + 1 / 4 - 1) ^ m) - 1 / ((m : ℝ) * ((k : ℝ) + N + 1 / 4) ^ m) := by
            field_simp
    refine Real.tsum_le_of_sum_range_le (fun k => by positivity) fun K => ?_
    calc ∑ k ∈ range K, 1 / ((k : ℝ) + N + 1 / 4) ^ (m + 1) ≤ ∑ k ∈ range K, (F k - F (k + 1)) :=
          sum_le_sum fun k _ => hstep k
      _ = F 0 - F K := Finset.sum_range_sub' F K
      _ ≤ F 0 := by
          have : 0 ≤ F K := by
            simp only [F]
            have h0 : (0 : ℝ) < (K : ℝ) + N - 3 / 4 := by linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
            have : (0 : ℝ) < (m : ℝ) * ((K : ℝ) + N - 3 / 4) ^ m := by positivity
            exact (one_div_pos.mpr this).le
          linarith
      _ = 1 / ((m : ℝ) * ((N : ℝ) - 3 / 4) ^ m) := by simp [F]

/-- Telescoping upper bound for a nonnegative series. -/
theorem tsum_le_of_telescope {f F : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hF : ∀ k, 0 ≤ F k)
    (hstep : ∀ k, f k ≤ F k - F (k + 1)) : ∑' k, f k ≤ F 0 := by
  refine Real.tsum_le_of_sum_range_le hf fun K => ?_
  calc ∑ k ∈ range K, f k ≤ ∑ k ∈ range K, (F k - F (k + 1)) := sum_le_sum fun k _ => hstep k
    _ = F 0 - F K := Finset.sum_range_sub' F K
    _ ≤ F 0 := by linarith [hF K]

/-- Telescoping lower bound for a summable series. -/
theorem le_tsum_of_telescope {f G : ℕ → ℝ} (hs : Summable f) (hstep : ∀ k, G k - G (k + 1) ≤ f k)
    (hG : Tendsto G atTop (𝓝 0)) : G 0 ≤ ∑' k, f k := by
  have hpart : ∀ K : ℕ, G 0 - G K ≤ ∑ k ∈ range K, f k := by
    intro K
    rw [← Finset.sum_range_sub' G K]
    exact sum_le_sum fun k _ => hstep k
  have hlim : Tendsto (fun K => G 0 - G K) atTop (𝓝 (G 0)) := by simpa using hG.const_sub (G 0)
  exact le_of_tendsto_of_tendsto' hlim hs.hasSum.tendsto_sum_nat hpart

/-- **Second-order bounds for `j = 3`**: `1/(2u²) + 1/(2u³) ≤ Z₃(N) ≤ 1/(2(u−½)²)`, `u = N + ¼`. -/
theorem zTail_three_bounds {N : ℕ} (hN : 1 ≤ N) :
    1 / (2 * ((N : ℝ) + 1 / 4) ^ 2) + 1 / (2 * ((N : ℝ) + 1 / 4) ^ 3) ≤ zTail 3 N ∧
      zTail 3 N ≤ 1 / (2 * ((N : ℝ) - 1 / 4) ^ 2) := by
  have hs := summable_z (j := 3) (by omega) hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · set G : ℕ → ℝ := fun k => 1 / (2 * ((k : ℝ) + N + 1 / 4) ^ 2) + 1 / (2 * ((k : ℝ) + N + 1 / 4) ^ 3)
    have hstep : ∀ k : ℕ, G k - G (k + 1) ≤ 1 / ((k : ℝ) + N + 1 / 4) ^ 3 := by
      intro k
      set y : ℝ := (k : ℝ) + N + 1 / 4
      have hy : 0 < y := by positivity
      simp only [G]; push_cast
      rw [show (k : ℝ) + 1 + N + 1 / 4 = y + 1 by simp only [y]; ring]
      have key : 1 / (2 * y ^ 2) + 1 / (2 * y ^ 3) - (1 / (2 * (y + 1) ^ 2) + 1 / (2 * (y + 1) ^ 3)) -
          1 / y ^ 3 = -(2 * y + 1) / (2 * y ^ 3 * (y + 1) ^ 3) := by
        field_simp; ring
      have : -(2 * y + 1) / (2 * y ^ 3 * (y + 1) ^ 3) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith
    have hG : Tendsto G atTop (𝓝 0) := by
      have hy : Tendsto (fun k : ℕ => (k : ℝ) + N + 1 / 4) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun k : ℕ => 1 / (2 * ((k : ℝ) + N + 1 / 4) ^ 2)) atTop (𝓝 0) := by
        have := (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) ((tendsto_pow_atTop (n := 2) (by norm_num)).comp hy)).inv_tendsto_atTop
        refine Tendsto.congr (fun k => ?_) this
        simp only [Pi.inv_apply, Function.comp_apply, one_div]
      have h3 : Tendsto (fun k : ℕ => 1 / (2 * ((k : ℝ) + N + 1 / 4) ^ 3)) atTop (𝓝 0) := by
        have := (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) ((tendsto_pow_atTop (n := 3) (by norm_num)).comp hy)).inv_tendsto_atTop
        refine Tendsto.congr (fun k => ?_) this
        simp only [Pi.inv_apply, Function.comp_apply, one_div]
      have := h2.add h3
      rw [add_zero] at this
      exact this
    have h := le_tsum_of_telescope hs hstep hG
    simpa [G, zTail] using h
  · set F : ℕ → ℝ := fun k => 1 / (2 * ((k : ℝ) + N - 1 / 4) ^ 2)
    have hstep : ∀ k : ℕ, 1 / ((k : ℝ) + N + 1 / 4) ^ 3 ≤ F k - F (k + 1) := by
      intro k
      set a : ℝ := (k : ℝ) + N - 1 / 4
      have ha : 3 / 4 ≤ a := by simp only [a]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
      simp only [F]; push_cast
      rw [show (k : ℝ) + 1 + N - 1 / 4 = a + 1 by simp only [a]; ring,
        show (k : ℝ) + N + 1 / 4 = a + 1 / 2 by simp only [a]; ring]
      have e : 1 / (2 * a ^ 2) - 1 / (2 * (a + 1) ^ 2) = (2 * a + 1) / (2 * a ^ 2 * (a + 1) ^ 2) := by
        have h0 : a ≠ 0 := by linarith
        have h1 : a + 1 ≠ 0 := by linarith
        field_simp; ring
      rw [e, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have d : (2 * a + 1) * (a + 1 / 2) ^ 3 - 2 * a ^ 2 * (a + 1) ^ 2 = ((a + 1 / 2) ^ 2 + a * (a + 1)) / 2 := by
        ring
      have : 0 ≤ ((a + 1 / 2) ^ 2 + a * (a + 1)) / 2 := by positivity
      linarith
    have hF : ∀ k, 0 ≤ F k := fun k => by
      simp only [F]
      have : (0 : ℝ) < (k : ℝ) + N - 1 / 4 := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
      positivity
    have h := tsum_le_of_telescope (fun k => by positivity) hF hstep
    simpa [F, zTail] using h

end
end RHClose.HurwitzTail

#print axioms RHClose.HurwitzTail.step_upper
#print axioms RHClose.HurwitzTail.step_lower
#print axioms RHClose.HurwitzTail.zTail_split
#print axioms RHClose.HurwitzTail.zTail_bounds
#print axioms RHClose.HurwitzTail.zTail_three_bounds

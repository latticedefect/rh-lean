-- MOVED from intake/raw/plans_2026-11-22/hecke_touch/FrontWave.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov21.GeometricClock.GeometricClock

/-!
# The compression riding the light front

A clock `w` on the unit circle, `w ≠ 1`, has the sharp partial sums `Σ_{n ≤ M} wⁿ/n`. Their front stops dead at `M`, and
summing by parts once leaves a boundary term of size `1/M` there: the sharp front rings. The de la Vallée Poussin sum keeps
weight `1` up to `m` and lets the weight fall linearly to `0` at the front `2m`. It is the sharp sum averaged over a cycle of
fronts `M = m, …, 2m − 1`. Its doubling step has no boundary term at the front, so it can be summed by parts twice. The step
is at most `3/(m² |1 − w|²)`, so the smoothed sums converge along the doublings at that rate.

On a finite family of clocks, a page of the tower or a level of `RH.GeometricClock`, the step is at most `3/m²` times
`Σ_j 1/|1 − w_j|²`. Every clock stays on the circle: the smoothing changes only the front, not the point.
-/

set_option autoImplicit false

namespace RH.FrontWave

open Finset Filter Topology RH.GeometricClock

/-! ## 1. Summing by parts against a clock -/

/-- The first difference `d (n + 1) − d n`. -/
def fd (d : ℕ → ℂ) (n : ℕ) : ℂ := d (n + 1) - d n

/-- **Summing by parts once**: if `d 0 = 0` and `d K = 0`, then
`(1 − w) Σ_{n ≤ K} d n wⁿ = Σ_{n < K} (d (n + 1) − d n) w^{n+1}`. -/
theorem sum_by_parts (d : ℕ → ℂ) (w : ℂ) (K : ℕ) (h0 : d 0 = 0) (hK : d K = 0) :
    (1 - w) * ∑ n ∈ range (K + 1), d n * w ^ n = ∑ n ∈ range K, fd d n * w ^ (n + 1) := by
  have e1 : ∑ n ∈ range K, d (n + 1) * w ^ (n + 1) = ∑ n ∈ range (K + 1), d n * w ^ n := by
    rw [Finset.sum_range_succ' (fun n => d n * w ^ n)]; simp [h0]
  have e2 : ∑ n ∈ range K, d n * w ^ (n + 1) = ∑ n ∈ range (K + 1), d n * w ^ (n + 1) := by
    rw [Finset.sum_range_succ]; simp [hK]
  simp only [fd, sub_mul, Finset.sum_sub_distrib, e1, e2]
  rw [one_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by ring

/-- **Summing by parts twice**: if `d` vanishes at `0, 1, K + 1, K + 2`, then
`(1 − w)² Σ_{n ≤ K+2} d n wⁿ = w Σ_{n ≤ K} Δ²d n · w^{n+1}`. -/
theorem sum_by_parts_twice (d : ℕ → ℂ) (w : ℂ) (K : ℕ) (h0 : d 0 = 0) (h1 : d 1 = 0) (hK1 : d (K + 1) = 0)
    (hK2 : d (K + 2) = 0) :
    (1 - w) ^ 2 * ∑ n ∈ range (K + 3), d n * w ^ n = w * ∑ n ∈ range (K + 1), fd (fd d) n * w ^ (n + 1) := by
  have s1 := sum_by_parts d w (K + 2) h0 hK2
  have e0 : fd d 0 = 0 := by simp [fd, h0, h1]
  have eK : fd d (K + 1) = 0 := by simp [fd, hK1, hK2]
  have s2 := sum_by_parts (fd d) w (K + 1) e0 eK
  have hw : ∑ n ∈ range (K + 2), fd d n * w ^ (n + 1) = w * ∑ n ∈ range (K + 2), fd d n * w ^ n := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [pow_two, mul_assoc, s1, hw, ← s2]
  ring

/-- **The twice-summed bound**: for `|w| = 1`, `w ≠ 1` and `d` as above,
`|Σ_{n ≤ K+2} d n wⁿ| ≤ Σ_{n ≤ K} |Δ²d n| / |1 − w|²`. -/
theorem norm_sum_le_twice (d : ℕ → ℂ) (w : ℂ) (hw : ‖w‖ = 1) (hw1 : w ≠ 1) (K : ℕ) (h0 : d 0 = 0) (h1 : d 1 = 0)
    (hK1 : d (K + 1) = 0) (hK2 : d (K + 2) = 0) :
    ‖∑ n ∈ range (K + 3), d n * w ^ n‖ ≤ (∑ n ∈ range (K + 1), ‖fd (fd d) n‖) / ‖1 - w‖ ^ 2 := by
  have hpos : 0 < ‖1 - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hw1))
  have e := congrArg norm (sum_by_parts_twice d w K h0 h1 hK1 hK2)
  rw [norm_mul, norm_mul, norm_pow, hw, one_mul] at e
  rw [le_div_iff₀ (by positivity), mul_comm, e]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [norm_mul, norm_pow, hw, one_pow, mul_one]

/-! ## 2. The sharp front and the smoothed front -/

/-- The sharp partial sum `Σ_{1 ≤ n ≤ M} wⁿ/n` (the `n = 0` term is `0`). -/
noncomputable def sharp (M : ℕ) (w : ℂ) : ℂ := ∑ n ∈ range (M + 1), w ^ n / n

/-- The weight of the smoothed front at `2m`: `1` up to `m`, then falling linearly to `0` at `2m`. -/
noncomputable def vpw (m n : ℕ) : ℝ := if n ≤ m then 1 else if n ≤ 2 * m then ((2 * m : ℕ) - (n : ℝ)) / m else 0

/-- **The smoothed front**: `Σ_{n ≤ 2m} vpw m n · wⁿ/n`, the de la Vallée Poussin sum of the clock. -/
noncomputable def vp (m : ℕ) (w : ℂ) : ℂ := ∑ n ∈ range (2 * m + 1), (vpw m n : ℂ) * w ^ n / n

/-- **The smoothed front is the sharp front averaged over a cycle**: `vp m = (1/m) Σ_{m ≤ M < 2m} sharp M`. On the
light-front picture: the front cycling over `m, …, 2m − 1` instead of stopping at one place. -/
theorem vp_eq_average_sharp (m : ℕ) (hm : 1 ≤ m) (w : ℂ) :
    vp m w = (1 / (m : ℂ)) * ∑ M ∈ Finset.Ico m (2 * m), sharp M w := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hs : ∀ M ∈ Finset.Ico m (2 * m), sharp M w =
      ∑ n ∈ range (2 * m + 1), if n ≤ M then w ^ n / n else 0 := by
    intro M hM
    rw [Finset.mem_Ico] at hM
    unfold sharp
    rw [← Finset.sum_filter]
    congr 1
    ext n; simp only [mem_range, mem_filter]; omega
  rw [Finset.sum_congr rfl hs, Finset.sum_comm, Finset.mul_sum]
  unfold vp
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.Ico_filter_le, Nat.card_Ico]
  rw [mem_range] at hn
  unfold vpw
  split_ifs with h1 h2
  · rw [max_eq_left h1, show 2 * m - m = m by omega]; push_cast; field_simp
  · rw [max_eq_right (by omega), Nat.cast_sub (by omega)]; push_cast; field_simp
  · omega

/-- The weights' difference between the fronts at `4m` and at `2m`, over `n`. -/
noncomputable def dm (m n : ℕ) : ℂ := ((vpw (2 * m) n - vpw m n : ℝ) : ℂ) / n

/-- The real weights' difference `(vpw (2m) n − vpw m n)/n`, of which `dm m n` is the cast; its second differences bound
the doubling step. -/
noncomputable def dmr (m n : ℕ) : ℝ := (vpw (2 * m) n - vpw m n) / n

/-- `dm m n` is the cast of the real `dmr m n`. -/
theorem dm_eq_dmr (m n : ℕ) : dm m n = (dmr m n : ℂ) := by
  unfold dm dmr; push_cast; ring

/-- `dmr m k = 0` for `k ≤ m`: both fronts keep weight `1` there. -/
theorem dmr_low {m k : ℕ} (h : k ≤ m) : dmr m k = 0 := by
  unfold dmr vpw; simp only [if_pos h, if_pos (show k ≤ 2 * m by omega)]; ring

/-- `dmr m k = 1/m − 1/k` for `m ≤ k ≤ 2m`. -/
theorem dmr_mid {m k : ℕ} (hm : 1 ≤ m) (h1 : m ≤ k) (h2 : k ≤ 2 * m) : dmr m k = 1 / m - 1 / k := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold dmr vpw
  rw [if_pos h2]
  rcases Nat.eq_or_lt_of_le h1 with h | h
  · subst h; rw [if_pos le_rfl]; ring
  · rw [if_neg (by omega), if_pos h2]; push_cast; field_simp; ring

/-- `dmr m k = 2/k − 1/(2m)` for `2m ≤ k ≤ 4m`. -/
theorem dmr_up {m k : ℕ} (hm : 1 ≤ m) (h1 : 2 * m ≤ k) (h2 : k ≤ 4 * m) : dmr m k = 2 / k - 1 / (2 * m) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold dmr vpw
  simp only [if_neg (show ¬ k ≤ m by omega)]
  rcases Nat.eq_or_lt_of_le h1 with h | h
  · subst h; simp only [if_pos le_rfl]; push_cast; field_simp; ring
  · simp only [if_neg (show ¬ k ≤ 2 * m by omega), if_pos (show k ≤ 2 * (2 * m) by omega)]
    push_cast; field_simp; ring

/-- `dmr m k = 0` for `k ≥ 4m`: both fronts have weight `0` there. -/
theorem dmr_high {m k : ℕ} (hm : 1 ≤ m) (h : 4 * m ≤ k) : dmr m k = 0 := by
  unfold dmr vpw
  simp only [if_neg (show ¬ k ≤ m by omega), if_neg (show ¬ k ≤ 2 * m by omega)]
  rcases Nat.eq_or_lt_of_le h with h' | h'
  · subst h'; simp only [if_pos (show 4 * m ≤ 2 * (2 * m) by omega)]; push_cast; ring
  · simp only [if_neg (show ¬ k ≤ 2 * (2 * m) by omega)]; ring

/-- The second difference `dmr m (n+2) − 2 dmr m (n+1) + dmr m n` is `≥ 0` at every `n ≤ 4m` outside `[m, 2m)`. -/
theorem dmr_d2_nonneg (m n : ℕ) (hm : 1 ≤ m) (hn : n ≤ 4 * m) (h : n < m ∨ 2 * m ≤ n) :
    0 ≤ dmr m (n + 2) - 2 * dmr m (n + 1) + dmr m n := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rcases h with h | h
  · rcases Nat.lt_or_ge (n + 1) m with h' | h'
    · rw [dmr_low (by omega), dmr_low (by omega), dmr_low (by omega)]; norm_num
    · rw [dmr_mid hm (by omega) (by omega), dmr_low (by omega), dmr_low (by omega)]
      have e : ((n + 2 : ℕ) : ℝ) = m + 1 := by rw [show n + 2 = m + 1 by omega]; push_cast; ring
      rw [e]
      have : 1 / ((m : ℝ) + 1) ≤ 1 / m := one_div_le_one_div_of_le hm0 (by linarith)
      linarith
  · rcases Nat.lt_or_ge (n + 2) (4 * m + 1) with h' | h'
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have e : dmr m (n + 2) - 2 * dmr m (n + 1) + dmr m n = 4 / ((n : ℝ) * (n + 1) * (n + 2)) := by
        rw [dmr_up hm (by omega) (by omega), dmr_up hm (by omega) (by omega), dmr_up hm (by omega) (by omega)]
        push_cast
        field_simp
        ring
      rw [e]; positivity
    · rcases Nat.lt_or_ge n (4 * m) with h'' | h''
      · rw [dmr_high hm (by omega), dmr_high hm (by omega), dmr_up hm (by omega) (by omega)]
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hle : (n : ℝ) ≤ 4 * m := by exact_mod_cast hn
        have : 1 / (2 * (m : ℝ)) ≤ 2 / n := by
          rw [div_le_div_iff₀ (by positivity) hn0]; linarith
        linarith
      · rw [dmr_high hm (by omega), dmr_high hm (by omega), dmr_high hm (by omega)]; norm_num

/-- The second difference `dmr m (n+2) − 2 dmr m (n+1) + dmr m n` is `≤ 0` at every `n` in `[m, 2m)`. -/
theorem dmr_d2_nonpos (m n : ℕ) (hm : 1 ≤ m) (h1 : m ≤ n) (h2 : n < 2 * m) :
    dmr m (n + 2) - 2 * dmr m (n + 1) + dmr m n ≤ 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases Nat.lt_or_ge (n + 2) (2 * m + 1) with h' | h'
  · have e : dmr m (n + 2) - 2 * dmr m (n + 1) + dmr m n = -(2 / ((n : ℝ) * (n + 1) * (n + 2))) := by
      rw [dmr_mid hm (by omega) (by omega), dmr_mid hm (by omega) (by omega), dmr_mid hm (by omega) (by omega)]
      push_cast
      field_simp
      ring
    rw [e, neg_nonpos]; positivity
  · have hm2 : (2 : ℝ) * m = n + 1 := by exact_mod_cast (show 2 * m = n + 1 by omega)
    have e : dmr m (n + 2) - 2 * dmr m (n + 1) + dmr m n =
        -((3 * (n : ℝ) + 2) / ((n : ℝ) * (n + 1) * (n + 2))) := by
      rw [dmr_up hm (by omega) (by omega), dmr_mid hm (by omega) (by omega), dmr_mid hm (by omega) (by omega)]
      push_cast
      have hm' : (m : ℝ) = (n + 1) / 2 := by linarith
      rw [hm']
      field_simp
      ring
    rw [e, neg_nonpos]; positivity

/-- **The doubling step of the smoothed front, summed by parts twice**: `Σ_{n ≤ 4m} |Δ² dm n|
= 2 (1/(m(m+1)) + 1/m − 2/(2m+1))`, which is less than `3/m²`. -/
theorem dm_second_diff_le (m : ℕ) (hm : 1 ≤ m) :
    ∑ n ∈ range (4 * m + 1), ‖fd (fd (dm m)) n‖ ≤ 3 / (m : ℝ) ^ 2 := by
  set D : ℕ → ℝ := fun k => dmr m (k + 1) - dmr m k with hD
  have hy : ∀ n, D (n + 1) - D n = dmr m (n + 2) - 2 * dmr m (n + 1) + dmr m n := fun n => by
    simp only [hD]; ring
  have hx : ∀ n ∈ range (4 * m + 1), ‖fd (fd (dm m)) n‖ =
      (D (n + 1) - D n) - 2 * (if n ∈ Ico m (2 * m) then D (n + 1) - D n else 0) := by
    intro n hn
    have e : fd (fd (dm m)) n = ((D (n + 1) - D n : ℝ) : ℂ) := by
      simp only [fd, dm_eq_dmr, hD]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    rw [mem_range] at hn
    split_ifs with h
    · rw [mem_Ico] at h
      rw [abs_of_nonpos (by rw [hy]; exact dmr_d2_nonpos m n hm h.1 h.2)]; ring
    · rw [mem_Ico] at h
      rw [abs_of_nonneg (by rw [hy]; exact dmr_d2_nonneg m n hm (by omega) (by omega))]; ring
  rw [Finset.sum_congr rfl hx, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr (fun k hk => by rw [mem_Ico] at hk; rw [mem_range]; omega),
    Finset.sum_range_sub, Finset.sum_Ico_eq_sub _ (by omega), Finset.sum_range_sub, Finset.sum_range_sub]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hA : D (4 * m + 1) = 0 := by
    simp only [hD]; rw [dmr_high hm (by omega), dmr_high hm (by omega)]; ring
  have hB : D 0 = 0 := by simp only [hD]; rw [dmr_low (by omega), dmr_low (by omega)]; ring
  have hC : D m = 1 / m - 1 / (m + 1) := by
    simp only [hD]; rw [dmr_mid hm (by omega) (by omega), dmr_low le_rfl]; push_cast; ring
  have hE : D (2 * m) = 2 / (2 * m + 1) - 1 / (2 * m) - (1 / m - 1 / (2 * m)) := by
    simp only [hD]; rw [dmr_up hm (by omega) (by omega), dmr_mid hm (by omega) le_rfl]; push_cast; ring
  calc D (4 * m + 1) - D 0 - 2 * (D (2 * m) - D 0 - (D m - D 0))
      = (6 * (m : ℝ) ^ 2 + 4 * m) / ((m : ℝ) ^ 2 * ((2 * m + 1) * (m + 1))) := by
        rw [hA, hB, hC, hE]; field_simp; ring
    _ ≤ 3 / (m : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos hm0 2, pow_pos hm0 3]

theorem vpw_eq_zero {m n : ℕ} (h : 2 * m < n) : vpw m n = 0 := by
  unfold vpw; rw [if_neg (by omega), if_neg (by omega)]

theorem vp_extend (m : ℕ) (w : ℂ) (M : ℕ) (hM : 2 * m + 1 ≤ M) :
    vp m w = ∑ n ∈ range M, (vpw m n : ℂ) * w ^ n / n := by
  unfold vp
  apply Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
  intro n _ hn
  rw [Finset.mem_range, not_lt] at hn
  rw [vpw_eq_zero (by omega)]; simp

theorem vp_doubling_eq (m : ℕ) (w : ℂ) :
    vp (2 * m) w - vp m w = ∑ n ∈ range (4 * m + 3), dm m n * w ^ n := by
  rw [vp_extend (2 * m) w (4 * m + 3) (by omega), vp_extend m w (4 * m + 3) (by omega), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold dm; push_cast; ring

/-- **The smoothed front's doubling step**: `|vp (2m) w − vp m w| ≤ 3/(m² |1 − w|²)` for every clock on the circle other
than `1`. On the light-front picture: with the front smoothed, no boundary term rings at the front. -/
theorem vp_doubling (m : ℕ) (hm : 1 ≤ m) (w : ℂ) (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    ‖vp (2 * m) w - vp m w‖ ≤ 3 / ((m : ℝ) ^ 2 * ‖1 - w‖ ^ 2) := by
  have hpos : 0 < ‖1 - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hw1))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have z0 : dm m 0 = 0 := by simp [dm]
  have z1 : dm m 1 = 0 := by
    unfold dm vpw; rw [if_pos (by omega), if_pos (by omega)]; simp
  have zA : dm m (4 * m + 1) = 0 := by unfold dm; rw [vpw_eq_zero (by omega), vpw_eq_zero (by omega)]; simp
  have zB : dm m (4 * m + 2) = 0 := by unfold dm; rw [vpw_eq_zero (by omega), vpw_eq_zero (by omega)]; simp
  rw [vp_doubling_eq]
  refine (norm_sum_le_twice (dm m) w hw hw1 (4 * m) z0 z1 zA zB).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := dm_second_diff_le m hm
  rw [le_div_iff₀ (by positivity)] at this
  nlinarith [sq_nonneg ‖1 - w‖]

/-- **The smoothed front converges along the doublings, at rate `4/(m² |1 − w|²)`**: for every clock on the circle other
than `1` and every start `m ≥ 1`, the sums `vp (2ᵏ m) w` have a limit `L` with `|vp (2ᵏ m) w − L| ≤ 4/((2ᵏ m)² |1 − w|²)`. -/
theorem vp_tendsto (m : ℕ) (hm : 1 ≤ m) (w : ℂ) (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    ∃ L : ℂ, Tendsto (fun k : ℕ => vp (2 ^ k * m) w) atTop (𝓝 L) ∧
      ∀ k : ℕ, ‖vp (2 ^ k * m) w - L‖ ≤ 4 / (((2 ^ k * m : ℕ) : ℝ) ^ 2 * ‖1 - w‖ ^ 2) := by
  have hpos : 0 < ‖1 - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hw1))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set C : ℝ := 3 / ((m : ℝ) ^ 2 * ‖1 - w‖ ^ 2) with hC
  have hcast : ∀ k : ℕ, (((2 ^ k * m : ℕ) : ℝ)) ^ 2 = (4 : ℝ) ^ k * (m : ℝ) ^ 2 := fun k => by
    push_cast; rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have step : ∀ k : ℕ, dist (vp (2 ^ k * m) w) (vp (2 ^ (k + 1) * m) w) ≤ C * (1 / 4 : ℝ) ^ k := by
    intro k
    have h1 : 1 ≤ 2 ^ k * m := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h := vp_doubling (2 ^ k * m) h1 w hw hw1
    rw [dist_comm, dist_eq_norm, show 2 ^ (k + 1) * m = 2 * (2 ^ k * m) by ring]
    refine h.trans (le_of_eq ?_)
    rw [hcast, hC, one_div, inv_pow]
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  have hcs := cauchySeq_of_le_geometric (1 / 4 : ℝ) C (by norm_num) step
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨L, hL, fun k => ?_⟩
  have hd := dist_le_of_le_geometric_of_tendsto (1 / 4 : ℝ) C (by norm_num) step hL k
  rw [dist_eq_norm] at hd
  refine hd.trans (le_of_eq ?_)
  rw [hcast, hC, one_div, inv_pow]
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  field_simp
  ring

/-! ## 3. A finite family of clocks: a page, a level -/

/-- **A page's smoothed front**: for a finite family of clocks on the circle, none equal to `1`, the doubling step of the
summed smoothed fronts is at most `3/m² · Σ_j 1/|1 − w_j|²`. On the tower: every page's clock sum, smoothed at the front,
converges at rate `1/m²`. -/
theorem page_front_wave {ι : Type*} (s : Finset ι) (w : ι → ℂ) (hw : ∀ j ∈ s, ‖w j‖ = 1 ∧ w j ≠ 1) (m : ℕ)
    (hm : 1 ≤ m) :
    ‖∑ j ∈ s, (vp (2 * m) (w j) - vp m (w j))‖ ≤ 3 / (m : ℝ) ^ 2 * ∑ j ∈ s, 1 / ‖1 - w j‖ ^ 2 := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have := vp_doubling m hm (w j) (hw j hj).1 (hw j hj).2
  have hpos : 0 < ‖1 - w j‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm (hw j hj).2))
  calc ‖vp (2 * m) (w j) - vp m (w j)‖ ≤ 3 / ((m : ℝ) ^ 2 * ‖1 - w j‖ ^ 2) := this
    _ = 3 / (m : ℝ) ^ 2 * (1 / ‖1 - w j‖ ^ 2) := by field_simp

/-- **Deep RH at a level, smoothed at the front, with a rate**: in the setting of `RH.GeometricClock.level_deepRH`
(eigenvalues with `λ² ≤ 4ℓ`, a point `u` of the critical circle that is not a zero), both Satake clocks `a_j u`, `b_j u`
lie on the unit circle, and the smoothed fronts' doubling step is at most
`3/m² · Σ_j (1/|1 − a_j u|² + 1/|1 − b_j u|²)`. -/
theorem level_front_wave {ι : Type*} (s : Finset ι) (lam : ι → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hram : ∀ j ∈ s, lam j ^ 2 ≤ 4 * ℓ) {u : ℂ} (hu : ‖u‖ = (Real.sqrt ℓ)⁻¹)
    (hA : ∀ j ∈ s, satA (lam j) ℓ * u ≠ 1) (hB : ∀ j ∈ s, satB (lam j) ℓ * u ≠ 1) (m : ℕ) (hm : 1 ≤ m) :
    ‖∑ j ∈ s, ((vp (2 * m) (satA (lam j) ℓ * u) - vp m (satA (lam j) ℓ * u)) +
        (vp (2 * m) (satB (lam j) ℓ * u) - vp m (satB (lam j) ℓ * u)))‖ ≤
      3 / (m : ℝ) ^ 2 * ∑ j ∈ s, (1 / ‖1 - satA (lam j) ℓ * u‖ ^ 2 + 1 / ‖1 - satB (lam j) ℓ * u‖ ^ 2) := by
  have hsq : Real.sqrt ℓ ≠ 0 := (Real.sqrt_pos.mpr hℓ).ne'
  have onA : ∀ j ∈ s, ‖satA (lam j) ℓ * u‖ = 1 := fun j hj => by
    rw [norm_mul, (ramanujan_on_circle (hram j hj)).1, hu, mul_inv_cancel₀ hsq]
  have onB : ∀ j ∈ s, ‖satB (lam j) ℓ * u‖ = 1 := fun j hj => by
    rw [norm_mul, (ramanujan_on_circle (hram j hj)).2, hu, mul_inv_cancel₀ hsq]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have h1 := vp_doubling m hm _ (onA j hj) (hA j hj)
  have h2 := vp_doubling m hm _ (onB j hj) (hB j hj)
  have p1 : 0 < ‖1 - satA (lam j) ℓ * u‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm (hA j hj)))
  have p2 : 0 < ‖1 - satB (lam j) ℓ * u‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm (hB j hj)))
  refine (norm_add_le _ _).trans ?_
  rw [mul_add]
  refine add_le_add (h1.trans (le_of_eq ?_)) (h2.trans (le_of_eq ?_)) <;> field_simp

end RH.FrontWave

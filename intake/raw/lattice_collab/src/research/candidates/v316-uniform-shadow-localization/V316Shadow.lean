import V316Sawtooth
import V313Zones
import ProjectedKernel

/-!
V316 (T1), (T2): finite valley variation of the actual projected kernel
`V298.ktilde`, the exact summation-by-parts formula for its multiples sums, the
diagonal removal `harmonicG = T_q - 1_{q ∈ I} a_q`, the finite harmonicG bound at a
discrete minimizing node, and the uniform bound `|harmonicG x w q| ≤ 4 M0 / √x`.

Objects are imported unchanged: `V282.blk x w = Ico ⌈x⌉₊ ⌈w * x⌉₊`, `V298.ktilde`,
`V298.M0`, `V313.harmonicG`. No signed arithmetic estimate is asserted.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace DesertTargetAudit.V316

/-! ### Elementary guards for `x ≥ 256`, `w = 2 ∨ w = 4` -/

theorem two_width_bounds {w : ℝ} (hw : w = 2 ∨ w = 4) : 2 ≤ w ∧ w ≤ 4 := by
  rcases hw with rfl | rfl <;> norm_num

theorem ceil_ge_256 {x : ℝ} (hx : 256 ≤ x) : 256 ≤ ⌈x⌉₊ := by
  have h : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  exact_mod_cast hx.trans h

theorem ceil_add_two_lt {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    ⌈x⌉₊ + 2 < ⌈w * x⌉₊ := by
  have hw2 := (two_width_bounds hw).1
  have hu : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hwx : 2 * x ≤ w * x := mul_le_mul_of_nonneg_right hw2 (by linarith)
  apply Nat.lt_ceil.mpr
  push_cast
  linarith

/-- `L + 2 ≤ R` with `R = B - 1` (natural subtraction). -/
theorem ceil_add_two_le_top {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    ⌈x⌉₊ + 2 ≤ ⌈w * x⌉₊ - 1 := by
  have := ceil_add_two_lt hx hw
  omega

theorem three_le_card {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    3 ≤ (V282.blk x w).card := by
  rw [V312.card_blk]
  have := ceil_add_two_lt hx hw
  omega

theorem left_mem {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    ⌈x⌉₊ ∈ V282.blk x w := by
  rw [V312.mem_blk_iff]
  have := ceil_add_two_lt hx hw
  omega

theorem right_mem {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    ⌈w * x⌉₊ - 1 ∈ V282.blk x w := by
  rw [V312.mem_blk_iff]
  have := ceil_add_two_lt hx hw
  omega

/-- `R < w x`; in particular an integral `w x` is excluded from the block. -/
theorem top_lt {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    ((⌈w * x⌉₊ - 1 : ℕ) : ℝ) < w * x := by
  have hB := ceil_add_two_lt hx hw
  have hw2 := (two_width_bounds hw).1
  have hwx0 : 0 ≤ w * x := mul_nonneg (by linarith) (by linarith)
  have h1 : (⌈w * x⌉₊ : ℝ) < w * x + 1 := Nat.ceil_lt_add_one hwx0
  rw [Nat.cast_sub (by omega : 1 ≤ ⌈w * x⌉₊), Nat.cast_one]
  linarith

/-- `N = R / 2 < 2 x`. -/
theorem senderTop_lt {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    (((⌈w * x⌉₊ - 1) / 2 : ℕ) : ℝ) < 2 * x := by
  have h := top_lt hx hw
  have hw4 := (two_width_bounds hw).2
  have hdiv : (((⌈w * x⌉₊ - 1) / 2 : ℕ) : ℝ) ≤ ((⌈w * x⌉₊ - 1 : ℕ) : ℝ) / 2 :=
    Nat.cast_div_le
  have h4 : w * x ≤ 4 * x := mul_le_mul_of_nonneg_right hw4 (by linarith)
  linarith

/-! ### Discrete minimizing node and the valley shape -/

/-- A discrete minimizing node of `ktilde` on the nonempty block. -/
theorem exists_min_node {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    ∃ k ∈ V282.blk x w, ∀ n ∈ V282.blk x w, V298.ktilde x w k ≤ V298.ktilde x w n :=
  Finset.exists_min_image _ _ ⟨⌈x⌉₊, left_mem hx hw⟩

/-- Every minimizing value is negative (V312 interior negative sample). -/
theorem min_node_neg {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {k : ℕ}
    (hmin : ∀ n ∈ V282.blk x w, V298.ktilde x w k ≤ V298.ktilde x w n) :
    V298.ktilde x w k < 0 := by
  have hw16 : w ≤ 16 := by linarith [(two_width_bounds hw).2]
  obtain ⟨_, _, m, hm, hneg⟩ :=
    V312.ktilde_endpoints_pos (by linarith) hw16 (three_le_card hx hw)
  have hm' := Finset.mem_Ioo.mp hm
  have hmI : m ∈ V282.blk x w := by
    rw [V312.mem_blk_iff]
    omega
  exact lt_of_le_of_lt (hmin m hmI) hneg

/-- Weak decrease on `[L, k]`. -/
theorem valley_left {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {k : ℕ}
    (hk : k ∈ V282.blk x w)
    (hmin : ∀ n ∈ V282.blk x w, V298.ktilde x w k ≤ V298.ktilde x w n)
    {n : ℕ} (hLn : ⌈x⌉₊ ≤ n) (hnk : n < k) :
    V298.ktilde x w (n + 1) ≤ V298.ktilde x w n := by
  have hw16 : w ≤ 16 := by linarith [(two_width_bounds hw).2]
  have hkI := (V312.mem_blk_iff x w k).mp hk
  have hle := V312.ktilde_le_max (by linarith) hw16 hLn (Nat.le_succ n)
    (show n + 1 ≤ k by omega) (show k ≤ ⌈w * x⌉₊ - 1 by omega)
  have h2 : V298.ktilde x w k ≤ V298.ktilde x w n :=
    hmin n ((V312.mem_blk_iff x w n).mpr ⟨hLn, by omega⟩)
  rw [max_eq_left h2] at hle
  exact hle

/-- Weak increase on `[k, R]`. -/
theorem valley_right {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {k : ℕ}
    (hk : k ∈ V282.blk x w)
    (hmin : ∀ n ∈ V282.blk x w, V298.ktilde x w k ≤ V298.ktilde x w n)
    {n : ℕ} (hkn : k ≤ n) (hnR : n + 1 ≤ ⌈w * x⌉₊ - 1) :
    V298.ktilde x w n ≤ V298.ktilde x w (n + 1) := by
  have hw16 : w ≤ 16 := by linarith [(two_width_bounds hw).2]
  have hkI := (V312.mem_blk_iff x w k).mp hk
  have hle := V312.ktilde_le_max (by linarith) hw16 hkI.1 hkn (Nat.le_succ n) hnR
  have h1 : V298.ktilde x w k ≤ V298.ktilde x w (n + 1) :=
    hmin (n + 1) ((V312.mem_blk_iff x w (n + 1)).mpr ⟨by omega, by omega⟩)
  rw [max_eq_right h1] at hle
  exact hle

/-- Discrete kernel variation `∑_{n ∈ Ico(L,R)} |a_{n+1} - a_n| = a_L + a_R - 2 a_k`
at every minimizing node `k` (ties and zero samples allowed). -/
theorem kernel_variation_eq {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {k : ℕ}
    (hk : k ∈ V282.blk x w)
    (hmin : ∀ n ∈ V282.blk x w, V298.ktilde x w k ≤ V298.ktilde x w n) :
    ∑ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 1),
        |V298.ktilde x w (n + 1) - V298.ktilde x w n| =
      V298.ktilde x w ⌈x⌉₊ + V298.ktilde x w (⌈w * x⌉₊ - 1) -
        2 * V298.ktilde x w k := by
  have hkI := (V312.mem_blk_iff x w k).mp hk
  have hkR : k ≤ ⌈w * x⌉₊ - 1 := by omega
  rw [← Finset.sum_Ico_consecutive _ hkI.1 hkR]
  have hleft : ∑ n ∈ Finset.Ico ⌈x⌉₊ k,
      |V298.ktilde x w (n + 1) - V298.ktilde x w n| =
      -∑ n ∈ Finset.Ico ⌈x⌉₊ k, (V298.ktilde x w (n + 1) - V298.ktilde x w n) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_Ico.mp hn
    exact abs_of_nonpos (sub_nonpos.mpr (valley_left hx hw hk hmin hn'.1 hn'.2))
  have hright : ∑ n ∈ Finset.Ico k (⌈w * x⌉₊ - 1),
      |V298.ktilde x w (n + 1) - V298.ktilde x w n| =
      ∑ n ∈ Finset.Ico k (⌈w * x⌉₊ - 1), (V298.ktilde x w (n + 1) - V298.ktilde x w n) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_Ico.mp hn
    exact abs_of_nonneg (sub_nonneg.mpr (valley_right hx hw hk hmin hn'.1 (by omega)))
  rw [hleft, hright, Finset.sum_Ico_sub (V298.ktilde x w) hkI.1,
    Finset.sum_Ico_sub (V298.ktilde x w) hkR]
  ring

/-! ### Multiples sums: summation by parts and diagonal removal -/

/-- Exact summation by parts of `T_q = ∑_{n ∈ I, q ∣ n} a_n` with the centered
sawtooth, both boundary terms and the interior sum; uses only the zero mean of
`ktilde` on a nonempty block. -/
theorem multiples_sum_eq_abel {x w : ℝ} (hx : 0 < x) (hne : (V282.blk x w).Nonempty)
    {q : ℕ} (hq : 1 ≤ q) :
    ∑ n ∈ (V282.blk x w).filter (fun n => q ∣ n), V298.ktilde x w n =
      sawtooth q (⌈w * x⌉₊ - 1) * V298.ktilde x w (⌈w * x⌉₊ - 1) -
        sawtooth q (⌈x⌉₊ - 1) * V298.ktilde x w ⌈x⌉₊ +
        ∑ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 1),
          sawtooth q n * (V298.ktilde x w n - V298.ktilde x w (n + 1)) := by
  have hL := Nat.ceil_pos.mpr hx
  have hlt := V312.ceil_lt_ceil_of_nonempty hne
  have hstep : ∀ n ∈ V282.blk x w,
      (if q ∣ n then V298.ktilde x w n else 0) =
        (sawtooth q n - sawtooth q (n - 1)) * V298.ktilde x w n +
          (1 / (q : ℝ)) * V298.ktilde x w n := by
    intro n hn
    have hn1 : 1 ≤ n := by
      have := ((V312.mem_blk_iff x w n).mp hn).1
      omega
    rw [sawtooth_sub_pred hq hn1]
    split_ifs <;> ring
  rw [Finset.sum_filter, Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
    ← Finset.mul_sum, V298.ktilde_sum_zero w hx, mul_zero, add_zero,
    V312.blk_eq_Icc_of_nonempty hne]
  exact abel_Icc (sawtooth q) (V298.ktilde x w) (by omega)

/-- Exact diagonal removal `A(q) = T_q - 1_{q ∈ I} a_q` (`q ≥ 1`, `L ≥ 1`). -/
theorem harmonicG_eq_multiples_sub_diag (x w : ℝ) (hL : 1 ≤ ⌈x⌉₊) {q : ℕ} (hq : 1 ≤ q) :
    V313.harmonicG x w q =
      (∑ n ∈ (V282.blk x w).filter (fun n => q ∣ n), V298.ktilde x w n) -
        (if q ∈ V282.blk x w then V298.ktilde x w q else 0) := by
  rw [V313.harmonicG_eq_sum_window x w hq,
    ← V313.sum_Ico_filter_dvd_two_mul_le ⌈x⌉₊ ⌈w * x⌉₊ hq (V298.ktilde x w)]
  change ∑ n ∈ (V282.blk x w).filter (fun n => q ∣ n ∧ 2 * q ≤ n), V298.ktilde x w n = _
  rw [Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_ite_eq' (V282.blk x w) q (V298.ktilde x w), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := hL.trans ((V312.mem_blk_iff x w n).mp hn).1
  by_cases hnq : n = q
  · rw [hnq]
    have h2 : ¬ 2 * q ≤ q := by omega
    simp [h2]
  · by_cases hdvd : q ∣ n
    · obtain ⟨c, hc⟩ := hdvd
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hc
        omega
      have hc1 : c ≠ 1 := by
        rintro rfl
        rw [mul_one] at hc
        exact hnq hc
      have h2 : 2 * q ≤ n := by
        have hc2 : 2 ≤ c := by omega
        have hmul := Nat.mul_le_mul_left q hc2
        rw [hc]
        linarith
      have hd : q ∣ n := ⟨c, hc⟩
      simp [hd, h2, hnq]
    · simp [hdvd, hnq]

/-- `A(0) = 0`, since `L > 0` excludes the receiver `0`. -/
theorem harmonicG_zero {x : ℝ} (w : ℝ) (hx : 0 < x) : V313.harmonicG x w 0 = 0 := by
  unfold V313.harmonicG
  apply Finset.sum_eq_zero
  intro j hj
  have h := (Finset.mem_filter.mp hj).2
  rw [zero_mul, V312.mem_blk_iff] at h
  have hL := Nat.ceil_pos.mpr hx
  exact absurd h.1 (by omega)

/-- `A(1) = 0`, from the zero mean of `ktilde` and `L > 1`. -/
theorem harmonicG_one {x : ℝ} (w : ℝ) (hx : 1 < x) : V313.harmonicG x w 1 = 0 := by
  have hx0 : 0 < x := by linarith
  have hL : 2 ≤ ⌈x⌉₊ := Nat.add_one_le_ceil_iff.mpr (by simpa using hx)
  rw [harmonicG_eq_multiples_sub_diag x w (by omega) le_rfl]
  have h1 : (1 : ℕ) ∉ V282.blk x w := by
    rw [V312.mem_blk_iff]
    omega
  rw [if_neg h1, Finset.filter_true_of_mem (fun n _ => one_dvd n),
    V298.ktilde_sum_zero w hx0, sub_zero]

/-! ### (T1) finite harmonicG bound at a discrete minimizing node -/

/-- `|T_q| ≤ (1 - 1/q) (a_L + a_R - a_k)` at a minimizing node. -/
theorem multiples_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {k : ℕ}
    (hk : k ∈ V282.blk x w)
    (hmin : ∀ n ∈ V282.blk x w, V298.ktilde x w k ≤ V298.ktilde x w n)
    {q : ℕ} (hq : 1 ≤ q) :
    |∑ n ∈ (V282.blk x w).filter (fun n => q ∣ n), V298.ktilde x w n| ≤
      (1 - 1 / (q : ℝ)) *
        (V298.ktilde x w ⌈x⌉₊ + V298.ktilde x w (⌈w * x⌉₊ - 1) - V298.ktilde x w k) := by
  have hx0 : 0 < x := by linarith
  have hw16 : w ≤ 16 := by linarith [(two_width_bounds hw).2]
  obtain ⟨hpL, hpR, -⟩ := V312.ktilde_endpoints_pos hx0 hw16 (three_le_card hx hw)
  have hne : (V282.blk x w).Nonempty := ⟨⌈x⌉₊, left_mem hx hw⟩
  set c : ℝ := ((q - 1 : ℕ) : ℝ) / (2 * (q : ℝ))
  have hs : ∀ n, |sawtooth q n| ≤ c := sawtooth_abs_le hq
  have h2c : 2 * c = 1 - 1 / (q : ℝ) := two_mul_sawtooth_bound hq
  have hvar := kernel_variation_eq hx hw hk hmin
  rw [multiples_sum_eq_abel hx0 hne hq]
  have hint : |∑ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 1),
        sawtooth q n * (V298.ktilde x w n - V298.ktilde x w (n + 1))| ≤
      c * (V298.ktilde x w ⌈x⌉₊ + V298.ktilde x w (⌈w * x⌉₊ - 1) -
        2 * V298.ktilde x w k) := by
    rw [← hvar, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro n _
    rw [abs_mul, abs_sub_comm (V298.ktilde x w n)]
    exact mul_le_mul_of_nonneg_right (hs n) (abs_nonneg _)
  have hR : |sawtooth q (⌈w * x⌉₊ - 1) * V298.ktilde x w (⌈w * x⌉₊ - 1)| ≤
      c * V298.ktilde x w (⌈w * x⌉₊ - 1) := by
    rw [abs_mul, abs_of_pos hpR]
    exact mul_le_mul_of_nonneg_right (hs _) hpR.le
  have hLb : |sawtooth q (⌈x⌉₊ - 1) * V298.ktilde x w ⌈x⌉₊| ≤
      c * V298.ktilde x w ⌈x⌉₊ := by
    rw [abs_mul, abs_of_pos hpL]
    exact mul_le_mul_of_nonneg_right (hs _) hpL.le
  have htri := abs_add_le
    (sawtooth q (⌈w * x⌉₊ - 1) * V298.ktilde x w (⌈w * x⌉₊ - 1) -
      sawtooth q (⌈x⌉₊ - 1) * V298.ktilde x w ⌈x⌉₊)
    (∑ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 1),
      sawtooth q n * (V298.ktilde x w n - V298.ktilde x w (n + 1)))
  have hsub := abs_sub
    (sawtooth q (⌈w * x⌉₊ - 1) * V298.ktilde x w (⌈w * x⌉₊ - 1))
    (sawtooth q (⌈x⌉₊ - 1) * V298.ktilde x w ⌈x⌉₊)
  rw [← h2c]
  linarith

/-- **(T1)** For every discrete minimizing node `k` of `ktilde` on the actual block and
every natural `q ≥ 1`:
`|harmonicG x w q| ≤ (1 - 1/q) (a_L + a_R + |a_k|) + 1_{q ∈ I} |a_q|`. -/
theorem harmonicG_abs_le_valley {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {k : ℕ} (hk : k ∈ V282.blk x w)
    (hmin : ∀ n ∈ V282.blk x w, V298.ktilde x w k ≤ V298.ktilde x w n)
    {q : ℕ} (hq : 1 ≤ q) :
    |V313.harmonicG x w q| ≤
      (1 - 1 / (q : ℝ)) *
          (V298.ktilde x w ⌈x⌉₊ + V298.ktilde x w (⌈w * x⌉₊ - 1) +
            |V298.ktilde x w k|) +
        (if q ∈ V282.blk x w then |V298.ktilde x w q| else 0) := by
  have hL1 : 1 ≤ ⌈x⌉₊ := by have := ceil_ge_256 hx; omega
  have hq0 : 0 ≤ 1 - 1 / (q : ℝ) := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : 1 / (q : ℝ) ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < q)).mpr this
    linarith
  have hT := multiples_abs_le hx hw hk hmin hq
  have hdiag : |(if q ∈ V282.blk x w then V298.ktilde x w q else 0)| ≤
      (if q ∈ V282.blk x w then |V298.ktilde x w q| else 0) := by
    split_ifs <;> simp
  have hkabs : -V298.ktilde x w k ≤ |V298.ktilde x w k| := neg_le_abs _
  rw [harmonicG_eq_multiples_sub_diag x w hL1 hq]
  calc
    _ ≤ |∑ n ∈ (V282.blk x w).filter (fun n => q ∣ n), V298.ktilde x w n| +
          |(if q ∈ V282.blk x w then V298.ktilde x w q else 0)| := abs_sub _ _
    _ ≤ (1 - 1 / (q : ℝ)) *
          (V298.ktilde x w ⌈x⌉₊ + V298.ktilde x w (⌈w * x⌉₊ - 1) - V298.ktilde x w k) +
        (if q ∈ V282.blk x w then |V298.ktilde x w q| else 0) := add_le_add hT hdiag
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (by linarith) hq0) le_rfl

/-! ### (T2) uniform bound with the existing constant `M0` -/

/-- **(T2)** `∀ q : ℕ, |harmonicG x w q| ≤ 4 M0 / √x` for real `x ≥ 256`, `w = 2 ∨ w = 4`.
The diagonal term is retained (needed at width four, every prime power). -/
theorem harmonicG_abs_le_uniform {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) (q : ℕ) :
    |V313.harmonicG x w q| ≤ 4 * V298.M0 / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hM := V298.M0_nonneg
  have hMs : 0 ≤ V298.M0 / Real.sqrt x := div_nonneg hM hs.le
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · rw [harmonicG_zero w hx0, abs_zero]
    exact div_nonneg (by linarith) hs.le
  have hq : 1 ≤ q := hq0
  obtain ⟨k, hk, hmin⟩ := exists_min_node hx hw
  have h1 := harmonicG_abs_le_valley hx hw hk hmin hq
  have hLm := V298.ktilde_abs_le hx hw (left_mem hx hw)
  have hRm := V298.ktilde_abs_le hx hw (right_mem hx hw)
  have hkm := V298.ktilde_abs_le hx hw hk
  have hdiag : (if q ∈ V282.blk x w then |V298.ktilde x w q| else 0) ≤
      V298.M0 / Real.sqrt x := by
    split_ifs with h
    · exact V298.ktilde_abs_le hx hw h
    · exact hMs
  have hX : V298.ktilde x w ⌈x⌉₊ + V298.ktilde x w (⌈w * x⌉₊ - 1) +
      |V298.ktilde x w k| ≤ 3 * (V298.M0 / Real.sqrt x) := by
    have := le_abs_self (V298.ktilde x w ⌈x⌉₊)
    have := le_abs_self (V298.ktilde x w (⌈w * x⌉₊ - 1))
    linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqi : 0 ≤ 1 / (q : ℝ) := by positivity
  have hqf : 1 / (q : ℝ) ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < q)).mpr hq1
  have hf0 : 0 ≤ 1 - 1 / (q : ℝ) := by linarith
  have hstep : (1 - 1 / (q : ℝ)) *
      (V298.ktilde x w ⌈x⌉₊ + V298.ktilde x w (⌈w * x⌉₊ - 1) + |V298.ktilde x w k|) ≤
      3 * (V298.M0 / Real.sqrt x) := by
    calc
      _ ≤ (1 - 1 / (q : ℝ)) * (3 * (V298.M0 / Real.sqrt x)) :=
        mul_le_mul_of_nonneg_left hX hf0
      _ ≤ 1 * (3 * (V298.M0 / Real.sqrt x)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith [hMs])
      _ = _ := one_mul _
  calc
    _ ≤ _ := h1
    _ ≤ 3 * (V298.M0 / Real.sqrt x) + V298.M0 / Real.sqrt x := add_le_add hstep hdiag
    _ = 4 * V298.M0 / Real.sqrt x := by ring

end DesertTargetAudit.V316

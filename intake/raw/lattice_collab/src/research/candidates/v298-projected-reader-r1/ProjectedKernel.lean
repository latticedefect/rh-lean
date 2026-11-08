import ProjectedReader
import ProjectedVariance
import FullConvolutionBound

/-! Finite bounds for the literal ordinary-log projected reader. -/
noncomputable section
open Finset
namespace DesertTargetAudit.V298

theorem log_four_nonneg : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)

theorem log_four_le_two : Real.log (4 : ℝ) ≤ 2 := by
  have h := V295.log_le_sqrt (by norm_num : (0 : ℝ) < 4)
  norm_num at h
  exact h

theorem B0_nonneg : 0 ≤ B0 := by
  unfold B0
  exact div_nonneg (mul_nonneg (by norm_num) log_four_nonneg) (sq_nonneg _)
theorem M0_nonneg : 0 ≤ M0 := by
  unfold M0
  exact add_nonneg (by norm_num) (mul_nonneg B0_nonneg log_four_nonneg)
theorem J0_nonneg : 0 ≤ J0 := by
  unfold J0
  exact add_nonneg (by norm_num) B0_nonneg
theorem C0_nonneg : 0 ≤ C0 := by
  unfold C0
  exact add_nonneg (mul_nonneg (by norm_num) M0_nonneg)
    (mul_nonneg (by norm_num) J0_nonneg)
theorem twoM0_le_C0 : 2 * M0 ≤ C0 := by unfold C0; linarith [J0_nonneg]

theorem block_log_bounds {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {n : ℕ} (hn : n ∈ V282.blk x w) :
    Real.log x ≤ Real.log n ∧ Real.log n ≤ Real.log x + Real.log 4 := by
  have hx0 : 0 < x := by linarith
  have hb := (V282.mem_blk x 4 n).mp (V291.block_subset_four hx0.le hw hn)
  have hn0 : 0 < (n : ℝ) := hx0.trans_le hb.1
  refine ⟨Real.log_le_log hx0 hb.1, ?_⟩
  have hh := Real.log_le_log hn0 hb.2.le
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hx0.ne'] at hh
  linarith

theorem block_log_nonneg_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {n : ℕ} (hn : n ∈ V282.blk x w) :
    0 ≤ Real.log n ∧ Real.log n ≤ Real.log (4 * x) := by
  have hx0 : 0 < x := by linarith
  have h := block_log_bounds hx hw hn
  refine ⟨le_trans (Real.log_nonneg (by linarith)) h.1, ?_⟩
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hx0.ne']
  linarith

theorem block_log_span {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {i j : ℕ} (hi : i ∈ V282.blk x w) (hj : j ∈ V282.blk x w) :
    Real.log j - Real.log i ≤ Real.log 4 := by
  have h₁ := block_log_bounds hx hw hi
  have h₂ := block_log_bounds hx hw hj
  linarith

theorem logMean_bounds {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    Real.log x ≤ logMean x w ∧ logMean x w ≤ Real.log x + Real.log 4 := by
  have hx0 : 0 < x := by linarith
  have hw2 : 2 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have hm : ⌈x⌉₊ ∈ V282.blk x w := by
    apply (V282.mem_blk x w _).mpr
    have hu := Nat.ceil_lt_add_one hx0.le
    have hl := mul_le_mul_of_nonneg_right hw2 hx0.le
    exact ⟨Nat.le_ceil x, by linarith⟩
  have hc : 0 < ((V282.blk x w).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hm⟩
  unfold logMean
  constructor
  · apply (le_div_iff₀ hc).mpr
    have h := Finset.sum_le_sum (s := V282.blk x w)
      (fun n hn => (block_log_bounds hx hw hn).1)
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using h
  · apply (div_le_iff₀ hc).mpr
    have h := Finset.sum_le_sum (s := V282.blk x w)
      (fun n hn => (block_log_bounds hx hw hn).2)
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using h

theorem ell_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {n : ℕ} (hn : n ∈ V282.blk x w) : |ell x w n| ≤ Real.log 4 := by
  have hn' := block_log_bounds hx hw hn
  have hm := logMean_bounds hx hw
  rw [abs_le]
  dsimp [ell]
  constructor <;> linarith

theorem kW_abs_le_eight {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {n : ℕ} (hn : n ∈ V282.blk x w) : |V282.kW x w n| ≤ 8 / Real.sqrt x := by
  exact (V291.kW_abs_le (by linarith) hw hn).trans
    (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg x))

theorem b_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |b x w| ≤ B0 / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hγ : 0 < Real.log (7 / 5 : ℝ) := Real.log_pos (by norm_num)
  have hv := variance_pos hx hw
  have hcard : ((V282.blk x w).card : ℝ) ≤ 4 * x := by
    have h := V291.block_card_le_seven_halves (by linarith : 128 ≤ x) hw
    linarith
  have he : (∑ n ∈ V282.blk x w, V282.kW x w n * Real.log n) =
      ∑ n ∈ V282.blk x w, V282.kW x w n * (Real.log n - Real.log x) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      V282.kW_sum_zero x w hx0, zero_mul, sub_zero]
  have hn : |∑ n ∈ V282.blk x w, V282.kW x w n * Real.log n| ≤
      32 * x * Real.log 4 / Real.sqrt x := by
    rw [he]
    calc
      _ ≤ ∑ n ∈ V282.blk x w, |V282.kW x w n * (Real.log n - Real.log x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ V282.blk x w, (8 / Real.sqrt x) * Real.log 4 := by
        apply Finset.sum_le_sum
        intro n hn
        have hb := block_log_bounds hx hw hn
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hb.1)]
        exact mul_le_mul (kW_abs_le_eight hx hw hn) (by linarith)
          (sub_nonneg.mpr hb.1) (by positivity)
      _ = ((V282.blk x w).card : ℝ) * ((8 / Real.sqrt x) * Real.log 4) := by simp
      _ ≤ (4 * x) * ((8 / Real.sqrt x) * Real.log 4) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) log_four_nonneg)
      _ = _ := by ring
  rw [b, abs_div, abs_of_pos hv]
  apply (div_le_iff₀ hv).mpr
  calc
    _ ≤ 32 * x * Real.log 4 / Real.sqrt x := hn
    _ = (B0 / Real.sqrt x) * (x * (Real.log (7 / 5 : ℝ))^2 / 256) := by
      unfold B0
      field_simp [hγ.ne', hs.ne']
      ring
    _ ≤ (B0 / Real.sqrt x) * variance x w :=
      mul_le_mul_of_nonneg_left (variance_lower hx hw) (div_nonneg B0_nonneg hs.le)

theorem ktilde_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {n : ℕ} (hn : n ∈ V282.blk x w) : |ktilde x w n| ≤ M0 / Real.sqrt x := by
  calc
    _ ≤ |V282.kW x w n| + |b x w * ell x w n| := abs_sub _ _
    _ ≤ 8 / Real.sqrt x + (B0 / Real.sqrt x) * Real.log 4 := by
      rw [abs_mul]
      exact add_le_add (kW_abs_le_eight hx hw hn)
        (mul_le_mul (b_abs_le hx hw) (ell_abs_le hx hw hn)
          (abs_nonneg _) (div_nonneg B0_nonneg (Real.sqrt_nonneg x)))
    _ = _ := by unfold M0; ring

theorem progression_log_monotone {x w : ℝ} (hx : 256 ≤ x)
    {d l u : ℕ} (hmem : ∀ m ∈ Icc l u, d * m ∈ V282.blk x w) :
    MonotoneOn (fun m : ℕ => Real.log (d * m : ℕ)) (Set.Icc l u) := by
  intro i hi j _ hij
  apply Real.log_le_log (V282.pos_of_mem_blk (by linarith) (hmem i (mem_Icc.mpr hi)))
  exact_mod_cast Nat.mul_le_mul_left d hij

theorem progression_log_variation {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {d l u : ℕ} (hlu : l ≤ u)
    (hmem : ∀ m ∈ Icc l u, d * m ∈ V282.blk x w) :
    (∑ m ∈ Ico l u, |Real.log (d * (m + 1) : ℕ) - Real.log (d * m : ℕ)|) ≤ Real.log 4 := by
  have hm := progression_log_monotone hx hmem
  have he : ∀ m ∈ Ico l u,
      |Real.log (d * (m + 1) : ℕ) - Real.log (d * m : ℕ)| =
        Real.log (d * (m + 1) : ℕ) - Real.log (d * m : ℕ) := by
    intro m h
    have hh := mem_Ico.mp h
    exact abs_of_nonneg (sub_nonneg.mpr (hm ⟨hh.1, hh.2.le⟩ ⟨by omega, by omega⟩ (by omega)))
  rw [Finset.sum_congr rfl he,
    Finset.sum_Ico_sub (fun m : ℕ => Real.log (d * m : ℕ)) hlu]
  exact block_log_span hx hw (hmem l (mem_Icc.mpr ⟨le_rfl, hlu⟩))
    (hmem u (mem_Icc.mpr ⟨hlu, le_rfl⟩))

theorem ktilde_variation_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {d l u : ℕ} (_hd : 0 < d) (hlu : l ≤ u)
    (hmem : ∀ m ∈ Icc l u, d * m ∈ V282.blk x w) :
    (∑ m ∈ Ico l u, |ktilde x w (d * (m + 1)) - ktilde x w (d * m)|) ≤
      3 * J0 / Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hf : AntitoneOn (fun m => V282.kW x w (d * m)) (Set.Icc l u) := by
    intro i hi j hj hij
    exact V295.kW_antitone (by linarith) hw (hmem i (mem_Icc.mpr hi))
      (hmem j (mem_Icc.mpr hj)) (Nat.mul_le_mul_left d hij)
  have hv : (∑ m ∈ Ico l u, |V282.kW x w (d * (m + 1)) - V282.kW x w (d * m)|) ≤
      16 / Real.sqrt x := by
    rw [V295.antitone_variation _ hlu hf]
    have hl := (abs_le.mp (kW_abs_le_eight hx hw (hmem l (mem_Icc.mpr ⟨le_rfl, hlu⟩)))).2
    have hu := (abs_le.mp (kW_abs_le_eight hx hw (hmem u (mem_Icc.mpr ⟨hlu, le_rfl⟩)))).1
    calc
      _ ≤ 8 / Real.sqrt x + 8 / Real.sqrt x := by linarith
      _ = _ := by ring
  calc
    _ ≤ ∑ m ∈ Ico l u,
        (|V282.kW x w (d * (m + 1)) - V282.kW x w (d * m)| +
          |b x w| * |Real.log (d * (m + 1) : ℕ) - Real.log (d * m : ℕ)|) := by
      apply Finset.sum_le_sum
      intro m _
      have he : ktilde x w (d * (m + 1)) - ktilde x w (d * m) =
          (V282.kW x w (d * (m + 1)) - V282.kW x w (d * m)) -
            b x w * (Real.log (d * (m + 1) : ℕ) - Real.log (d * m : ℕ)) := by
        dsimp [ktilde, ell]
        ring
      rw [he, ← abs_mul]
      exact abs_sub _ _
    _ = (∑ m ∈ Ico l u, |V282.kW x w (d * (m + 1)) - V282.kW x w (d * m)|) +
        |b x w| * (∑ m ∈ Ico l u, |Real.log (d * (m + 1) : ℕ) - Real.log (d * m : ℕ)|) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 16 / Real.sqrt x + (B0 / Real.sqrt x) * Real.log 4 := by
      exact add_le_add hv (mul_le_mul (b_abs_le hx hw)
        (progression_log_variation hx hw hlu hmem)
        (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (div_nonneg B0_nonneg hs.le))
    _ ≤ 16 / Real.sqrt x + (B0 / Real.sqrt x) * 2 := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left log_four_le_two
        (div_nonneg B0_nonneg hs.le))
    _ ≤ 3 * J0 / Real.sqrt x := by
      rw [show 16 / Real.sqrt x + B0 / Real.sqrt x * 2 = (16 + 2 * B0) / Real.sqrt x by ring]
      apply div_le_div_of_nonneg_right _ hs.le
      unfold J0
      linarith [B0_nonneg]

theorem ktilde_log_variation_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {d l u : ℕ} (hd : 0 < d) (hlu : l ≤ u)
    (hmem : ∀ m ∈ Icc l u, d * m ∈ V282.blk x w) :
    (∑ m ∈ Ico l u, |ktilde x w (d * (m + 1)) * Real.log (d * (m + 1) : ℕ) -
      ktilde x w (d * m) * Real.log (d * m : ℕ)|) ≤
      (3 * J0 * Real.log (4 * x) + M0 * Real.log 4) / Real.sqrt x := by
  have hL : 0 ≤ Real.log (4 * x) := Real.log_nonneg (by linarith)
  have hκ : 0 ≤ M0 / Real.sqrt x := div_nonneg M0_nonneg (Real.sqrt_nonneg x)
  calc
    _ ≤ ∑ m ∈ Ico l u,
        (|ktilde x w (d * (m + 1)) - ktilde x w (d * m)| * Real.log (4 * x) +
          (M0 / Real.sqrt x) * |Real.log (d * (m + 1) : ℕ) - Real.log (d * m : ℕ)|) := by
      apply Finset.sum_le_sum
      intro m hm
      have hh := mem_Ico.mp hm
      have hm0 := hmem m (mem_Icc.mpr ⟨hh.1, hh.2.le⟩)
      have hm1 := hmem (m + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      have hl := block_log_nonneg_le hx hw hm0
      calc
        _ = |(ktilde x w (d * (m + 1)) - ktilde x w (d * m)) * Real.log (d * m : ℕ) +
            ktilde x w (d * (m + 1)) * (Real.log (d * (m + 1) : ℕ) - Real.log (d * m : ℕ))| := by
          congr 1
          ring
        _ ≤ |(ktilde x w (d * (m + 1)) - ktilde x w (d * m)) * Real.log (d * m : ℕ)| +
            |ktilde x w (d * (m + 1)) * (Real.log (d * (m + 1) : ℕ) - Real.log (d * m : ℕ))| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul, abs_mul, abs_of_nonneg hl.1]
          exact add_le_add (mul_le_mul_of_nonneg_left hl.2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (ktilde_abs_le hx hw hm1) (abs_nonneg _))
    _ = (∑ m ∈ Ico l u, |ktilde x w (d * (m + 1)) - ktilde x w (d * m)|) * Real.log (4 * x) +
        (M0 / Real.sqrt x) * (∑ m ∈ Ico l u, |Real.log (d * (m + 1) : ℕ) - Real.log (d * m : ℕ)|) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (3 * J0 / Real.sqrt x) * Real.log (4 * x) + (M0 / Real.sqrt x) * Real.log 4 :=
      add_le_add (mul_le_mul_of_nonneg_right (ktilde_variation_le hx hw hd hlu hmem) hL)
        (mul_le_mul_of_nonneg_left (progression_log_variation hx hw hlu hmem) hκ)
    _ = _ := by ring

end DesertTargetAudit.V298

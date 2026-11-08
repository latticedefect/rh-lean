import FullConvolutionAbel
import DeterminantTransfer

/-! Estimates on the original V282 kernel and exact ceiling intervals. -/
noncomputable section
open Finset ArithmeticFunction
namespace DesertTargetAudit.V295

theorem kW_antitone {x w : ℝ} (hx : 0 < x) (hw : w = 2 ∨ w = 4)
    {i j : ℕ} (hi : i ∈ V282.blk x w) (hj : j ∈ V282.blk x w) (hij : i ≤ j) :
    V282.kW x w j ≤ V282.kW x w i := by
  let A := ∑ n ∈ V282.blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))
  let H := ∑ n ∈ V282.blk x w, (1 : ℝ) / n
  have hH : 0 ≤ H := Finset.sum_nonneg fun n _ => by positivity
  have hA : Real.sqrt x * H ≤ A := by
    dsimp [H, A]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hn0 := V282.pos_of_mem_blk hx hn
    rw [V282.rpow_neg_half hn0, mul_one_div]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (V282.mem_blk x w n |>.mp hn).1) hn0.le
  have hi0 := V282.pos_of_mem_blk hx hi
  have hj0 := V282.pos_of_mem_blk hx hj
  have hi4 := (V282.mem_blk x 4 i).mp (V291.block_subset_four hx.le hw hi)
  have hj4 := (V282.mem_blk x 4 j).mp (V291.block_subset_four hx.le hw hj)
  have hbi : Real.sqrt (i : ℝ) ≤ 2 * Real.sqrt x := by
    calc
      _ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt hi4.2.le
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hbj : Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt x := by
    calc
      _ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt hj4.2.le
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hsi := Real.sqrt_nonneg (i : ℝ)
  have hsj := Real.sqrt_nonneg (j : ℝ)
  have hbc : Real.sqrt (i : ℝ) * Real.sqrt (j : ℝ) ≤
      Real.sqrt x * (Real.sqrt (i : ℝ) + Real.sqrt (j : ℝ)) := by
    nlinarith [mul_nonneg hsi (sub_nonneg.mpr hbj), mul_nonneg hsj (sub_nonneg.mpr hbi)]
  have hfac : 0 ≤ A * (Real.sqrt (i : ℝ) + Real.sqrt (j : ℝ)) -
      H * Real.sqrt (i : ℝ) * Real.sqrt (j : ℝ) := by
    have hp := mul_le_mul_of_nonneg_right hA (add_nonneg hsi hsj)
    have hq := mul_le_mul_of_nonneg_left hbc hH
    nlinarith
  have horder : Real.sqrt (i : ℝ) ≤ Real.sqrt (j : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hij)
  have hprod := mul_nonneg (sub_nonneg.mpr horder) hfac
  ring_nf at hprod
  simp only [Real.sq_sqrt hi0.le, Real.sq_sqrt hj0.le] at hprod
  change (A - Real.sqrt j * H) / j ≤ (A - Real.sqrt i * H) / i
  apply (div_le_div_iff₀ hj0 hi0).mpr
  nlinarith [Real.sq_sqrt hi0.le, Real.sq_sqrt hj0.le]

theorem dilation_mem {x w : ℝ} {d m : ℕ} (hd : 0 < d) :
    m ∈ Ico ⌈x / (d : ℝ)⌉₊ ⌈w * x / (d : ℝ)⌉₊ ↔ d * m ∈ V282.blk x w := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil, V282.mem_blk,
    div_le_iff₀ hd', lt_div_iff₀ hd', Nat.cast_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

theorem range_prefix (f : ArithmeticFunction ℝ) (N : ℕ) :
    (∑ i ∈ range (N + 1), f i) = prefixSum f N := by
  unfold prefixSum
  rw [Nat.floor_natCast, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (by omega)]
  simp

theorem prefix_range_abs_le (f : ArithmeticFunction ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ T : ℝ, 0 ≤ T → |prefixSum f T| ≤ B) (N : ℕ) :
    |∑ i ∈ range N, f i| ≤ B := by
  cases N with
  | zero => simpa using hB
  | succ N => simpa only [Nat.succ_eq_add_one, range_prefix] using hF N (Nat.cast_nonneg N)

theorem dilation_kernel_bound {x w : ℝ} (hx : 128 ≤ x) (hw : w = 2 ∨ w = 4)
    {d : ℕ} (hd : 0 < d) (f : ArithmeticFunction ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ T : ℝ, 0 ≤ T → |prefixSum f T| ≤ B) :
    |∑ m ∈ Ico ⌈x / (d : ℝ)⌉₊ ⌈w * x / (d : ℝ)⌉₊, V282.kW x w (d * m) * f m| ≤
      4 * B * (7 / Real.sqrt x) := by
  apply abel_antitone_abs_le _ _ hB (by positivity)
  · intro j _
    exact prefix_range_abs_le f hB hF j
  · intro i hi j hj hij
    rcases hi with ⟨him, hin⟩
    rcases hj with ⟨hjm, hjn⟩
    by_cases hempty : ⌈x / (d : ℝ)⌉₊ < ⌈w * x / (d : ℝ)⌉₊
    · apply kW_antitone (by linarith) hw
      · exact (dilation_mem hd).mp (mem_Ico.mpr ⟨him, by omega⟩)
      · exact (dilation_mem hd).mp (mem_Ico.mpr ⟨hjm, by omega⟩)
      · exact Nat.mul_le_mul_left d hij
    · have hceil : 0 < ⌈x / (d : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
      exfalso
      omega
  · intro i hi
    exact V291.kW_abs_le hx hw ((dilation_mem hd).mp hi)

def discrepancy (d n : ℕ) : ℝ :=
  if n = 0 then 0 else (if d ∣ n then 1 else 0) - 1 / (d : ℝ)

theorem discrepancy_prefix (d N : ℕ) :
    (∑ n ∈ range (N + 1), discrepancy d n) = (N / d : ℕ) - (N : ℝ) / d := by
  rw [Finset.sum_range_succ']
  simp only [discrepancy, Nat.add_one_ne_zero, ↓reduceIte, Finset.sum_sub_distrib,
    Finset.sum_const, card_range, nsmul_eq_mul, mul_one_div, add_zero]
  have hc : (∑ n ∈ range N, (if d ∣ n + 1 then (1 : ℝ) else 0)) =
      (((range N).filter (fun n => d ∣ n + 1)).card : ℝ) := by simp
  rw [hc, Nat.card_multiples]

theorem discrepancy_prefix_abs_le {d : ℕ} (_hd : 0 < d) (N : ℕ) :
    |∑ n ∈ range N, discrepancy d n| ≤ 1 := by
  cases N with
  | zero => simp
  | succ N =>
    rw [discrepancy_prefix]
    have hfloor : ⌊(N : ℝ) / (d : ℝ)⌋₊ = N / d := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
    rw [← hfloor, nat_floor_eq_sub_fract (by positivity)]
    have hfr := Int.fract_nonneg ((N : ℝ) / d)
    have hfr1 := Int.fract_lt_one ((N : ℝ) / d)
    rw [show (N : ℝ) / d - Int.fract ((N : ℝ) / d) - (N : ℝ) / d =
      -Int.fract ((N : ℝ) / d) by ring, abs_neg, abs_of_nonneg hfr]
    exact hfr1.le

theorem progression_kernel_bound {x w : ℝ} (hx : 128 ≤ x) (hw : w = 2 ∨ w = 4)
    {d : ℕ} (hd : 0 < d) :
    |∑ n ∈ (V282.blk x w).filter (fun n => d ∣ n), V282.kW x w n| ≤
      4 * (7 / Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have hid : (∑ n ∈ V282.blk x w, V282.kW x w n * discrepancy d n) =
      ∑ n ∈ (V282.blk x w).filter (fun n => d ∣ n), V282.kW x w n := by
    have he : ∀ n ∈ V282.blk x w, V282.kW x w n * discrepancy d n =
        (if d ∣ n then V282.kW x w n else 0) - V282.kW x w n * (1 / (d : ℝ)) := by
      intro n hn
      have hn0 : n ≠ 0 := by exact_mod_cast (V282.pos_of_mem_blk hx0 hn).ne'
      simp only [discrepancy, if_neg hn0]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib, ← Finset.sum_mul,
      V282.kW_sum_zero x w hx0, zero_mul, sub_zero]
    simp only [Finset.sum_filter]
  rw [← hid]
  have hb := abel_antitone_abs_le (V282.kW x w) (discrepancy d)
    (m := ⌈x⌉₊) (n := ⌈w * x⌉₊) (B := 1) (κ := 7 / Real.sqrt x)
    (by norm_num) (by positivity) (fun j _ => discrepancy_prefix_abs_le hd j)
  have hf : AntitoneOn (V282.kW x w) (Set.Icc ⌈x⌉₊ (⌈w * x⌉₊ - 1)) := by
    intro i hi j hj hij
    rcases hi with ⟨him, hin⟩
    rcases hj with ⟨hjm, hjn⟩
    have hwx : 0 < w * x := by rcases hw with rfl | rfl <;> positivity
    have hc : 0 < ⌈w * x⌉₊ := Nat.ceil_pos.mpr hwx
    exact kW_antitone hx0 hw (mem_Ico.mpr ⟨him, by omega⟩)
      (mem_Ico.mpr ⟨hjm, by omega⟩) hij
  simpa only [mul_one] using hb hf (fun i hi => V291.kW_abs_le hx hw hi)

theorem log_kernel_bound {x w : ℝ} (hx : 128 ≤ x) (hw : w = 2 ∨ w = 4)
    (f : ArithmeticFunction ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ T : ℝ, 0 ≤ T → |prefixSum f T| ≤ B) :
    |∑ n ∈ V282.blk x w, (V282.kW x w n * Real.log n) * f n| ≤
      B * (7 / Real.sqrt x) * (4 * Real.log (4 * x) + Real.log 4) := by
  let m := ⌈x⌉₊
  let n := ⌈w * x⌉₊
  let κ := 7 / Real.sqrt x
  let L := Real.log (4 * x)
  have hx0 : 0 < x := by linarith
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  by_cases hmn : m < n
  · have hmem : ∀ i ∈ Icc m (n - 1), i ∈ V282.blk x w := by
      intro i hi
      rcases mem_Icc.mp hi with ⟨him, hin⟩
      exact mem_Ico.mpr ⟨him, by omega⟩
    have hf : AntitoneOn (V282.kW x w) (Set.Icc m (n - 1)) := by
      intro i hi j hj hij
      exact kW_antitone hx0 hw (hmem i (mem_Icc.mpr hi)) (hmem j (mem_Icc.mpr hj)) hij
    have hl : MonotoneOn (fun i : ℕ => Real.log i) (Set.Icc m (n - 1)) := by
      intro i hi j _ hij
      exact Real.log_le_log (V282.pos_of_mem_blk hx0 (hmem i (mem_Icc.mpr hi))) (by exact_mod_cast hij)
    have hfb : ∀ i ∈ Icc m (n - 1), |V282.kW x w i| ≤ κ :=
      fun i hi => V291.kW_abs_le hx hw (hmem i hi)
    have hlb : ∀ i ∈ Icc m (n - 1), 0 ≤ Real.log i ∧ Real.log i ≤ L := by
      intro i hi
      have hb := (V282.mem_blk x 4 i).mp (V291.block_subset_four hx0.le hw (hmem i hi))
      exact ⟨Real.log_nonneg (by linarith), Real.log_le_log (by linarith) hb.2.le⟩
    have hmm : m ∈ Icc m (n - 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hnn : n - 1 ∈ Icc m (n - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hspan : Real.log (n - 1 : ℕ) - Real.log m ≤ Real.log 4 := by
      have hm0 := V282.pos_of_mem_blk hx0 (hmem m hmm)
      have hn0 := V282.pos_of_mem_blk hx0 (hmem (n - 1) hnn)
      have hmb := (V282.mem_blk x w m).mp (hmem m hmm)
      have hnb := (V282.mem_blk x 4 (n - 1)).mp (V291.block_subset_four hx0.le hw (hmem (n - 1) hnn))
      rw [← Real.log_div hn0.ne' hm0.ne']
      apply Real.log_le_log (div_pos hn0 hm0)
      apply (div_le_iff₀ hm0).mpr
      linarith
    have hv := product_variation (V282.kW x w) (fun i : ℕ => Real.log i)
      (by omega : m ≤ n - 1) hκ hL hf hl hfb hlb hspan
    have hb := abel_abs_le (fun i => V282.kW x w i * Real.log i) f hmn
      (fun j _ => prefix_range_abs_le f hB hF j)
    have he : ∀ i ∈ Icc m (n - 1), |V282.kW x w i * Real.log i| ≤ κ * L := by
      intro i hi
      rw [abs_mul, abs_of_nonneg (hlb i hi).1]
      exact mul_le_mul (hfb i hi) (hlb i hi).2 (hlb i hi).1 hκ
    have hc : |V282.kW x w (n - 1) * Real.log (n - 1 : ℕ)| +
        |V282.kW x w m * Real.log m| +
        (∑ i ∈ Ico m (n - 1), |V282.kW x w (i + 1) * Real.log (i + 1 : ℕ) - V282.kW x w i * Real.log i|) ≤
        κ * (4 * L + Real.log 4) := by
      have hm := he m hmm
      have hn := he (n - 1) hnn
      linarith
    exact hb.trans ((mul_le_mul_of_nonneg_left hc hB).trans_eq (by dsimp [κ, L]; ring))
  · have he : V282.blk x w = ∅ := Ico_eq_empty_of_le (by omega)
    rw [he, sum_empty, abs_zero]
    exact mul_nonneg (mul_nonneg hB hκ) (add_nonneg (mul_nonneg (by norm_num) hL) (Real.log_nonneg (by norm_num)))

end DesertTargetAudit.V295

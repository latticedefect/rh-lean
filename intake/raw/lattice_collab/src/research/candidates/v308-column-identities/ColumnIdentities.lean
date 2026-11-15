import TransferTail
import ProjectedCombined

/-!
V308 ColumnIdentities (source candidate; structural identities and the already
proved V298 bounds rearranged; no new estimate).

No estimate on any signed reader is claimed in this file, SC1 is not claimed, the
(CI) estimate is not claimed and no RH node moves. Over the pinned V282/V295/V298
declarations (`V282.blk`, `V282.f`, `V295.E`, `V295.Q`, `V295.h`, `V295.r`,
`V295.muAF`, `V298.ktilde`, `V298.Dtilde`, `V298.B = Λ * P`, `V298.lowerColumn`,
`V298.fullWeighted`, `V298.dilatedProjected`) and the frozen V307 `TransferTail`
(`conv_reindex`, `B_one`, `tailColumn`) it records:

* `blockTop x w = ⌈w x⌉₊ - 1` and the face-free column reader
  `columnReader x w d = Σ_{1 ≤ s ≤ blockTop, d s ∈ blk} B(s) ktilde(d s)`;
* `reader_eq_columns` (`0 < x`): `Dtilde x w f = Σ_{d ≤ blockTop} h(d) columnReader d`;
* `dense_eq_fullWeighted` (`0 < x`): the `d ≤ E x` part equals `V298.fullWeighted`;
* `sparse_eq_neg_lower` (`256 ≤ x`): the `E x < d ≤ blockTop` part equals
  `-Σ_{q ∈ Icc 2 Q} Λ(q) lowerColumn q`;
* `dense_abs_le` (`256 ≤ x`, `w ∈ {2,4}`): `|dense| ≤ 13 C0 (1 + log 4x)`, a
  restatement of the proved `V298.fullWeighted_abs_le`;
* bridges `columnReader_eq_dilatedProjected_B` (`0 < x`, `0 < d`) and
  `columnReader_eq_zero_of_gt_half` (`blockTop / 2 < d`);
* `columnReader_abs_le` (`256 ≤ x`, `w ∈ {2,4}`, every `d`):
  `|columnReader d| ≤ 13 C0 (1 + log 4x) / √x` from the proved `U/V/R` bounds;
* `r_le`, `h_le` and `sparse_squareful_tail_abs_le` (`256 ≤ x`, `w ∈ {2,4}`):
  the `h - h_le ⌈x^{1/4}⌉₊` sparse tail is bounded by `26 C0 (1 + log 4x)`.

Every quantity is a finite sum over the literal block; nothing is discarded. The
one-sided sparse estimate (the V305 premise) is not addressed here.
-/

noncomputable section
open Finset ArithmeticFunction

namespace DesertTargetAudit.V308

/-- Top index of the literal block `blk x w = Ico ⌈x⌉₊ ⌈w x⌉₊`: `N = ⌈w x⌉₊ - 1`. -/
def blockTop (x w : ℝ) : ℕ := ⌈w * x⌉₊ - 1

/-- Generic `f`-weighted column `Σ_{1 ≤ s ≤ N, d s ∈ blk} f(s) ktilde(d s)`. -/
def column (x w : ℝ) (f : ArithmeticFunction ℝ) (d : ℕ) : ℝ :=
  ∑ s ∈ (Icc 1 (blockTop x w)).filter (fun s => d * s ∈ V282.blk x w),
    f s * V298.ktilde x w (d * s)

/-- The face-free column reader `G(d) = Σ_{1 ≤ s ≤ N, d s ∈ blk} B(s) ktilde(d s)`. -/
def columnReader (x w : ℝ) (d : ℕ) : ℝ :=
  ∑ s ∈ (Icc 1 (blockTop x w)).filter (fun s => d * s ∈ V282.blk x w),
    V298.B s * V298.ktilde x w (d * s)

theorem columnReader_eq_column (x w : ℝ) (d : ℕ) :
    columnReader x w d = column x w V298.B d := rfl

theorem zero_not_mem_blk {x w : ℝ} (hx : 0 < x) : 0 ∉ V282.blk x w := by
  intro h
  have hpos := V282.pos_of_mem_blk hx h
  simp at hpos

theorem le_blockTop_of_mem_blk {x w : ℝ} {n : ℕ} (hn : n ∈ V282.blk x w) :
    n ≤ blockTop x w := by
  have hlt := Nat.lt_ceil.mpr ((V282.mem_blk x w n).mp hn).2
  unfold blockTop
  omega

/-- `(blockTop x w : ℝ) ≤ w x` whenever `0 ≤ w x`. -/
theorem blockTop_cast_le {x w : ℝ} (h : 0 ≤ w * x) : (blockTop x w : ℝ) ≤ w * x := by
  rcases Nat.eq_zero_or_pos ⌈w * x⌉₊ with h0 | hpos
  · have : blockTop x w = 0 := by unfold blockTop; omega
    rw [this, Nat.cast_zero]
    exact h
  · have hlt : blockTop x w < ⌈w * x⌉₊ := by unfold blockTop; omega
    exact (Nat.lt_ceil.mp hlt).le

/-- Exact factor-pair reindexing of the projected reader of a Dirichlet
convolution into `a`-weighted columns (every term retained). -/
theorem Dtilde_mul_eq_columns {x w : ℝ} (hx : 0 < x) (a f : ArithmeticFunction ℝ) :
    V298.Dtilde x w (fun n => (a * f) n) =
      ∑ d ∈ Icc 1 (blockTop x w), a d * column x w f d := by
  unfold V298.Dtilde
  rw [V307.conv_reindex (V298.ktilde x w) a f (V282.blk x w) (blockTop x w)
    (zero_not_mem_blk hx) (fun n hn => le_blockTop_of_mem_blk hn)]
  apply Finset.sum_congr rfl
  intro d _
  unfold column
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Face-free column identity `D = Σ_{d ≤ N} h(d) G(d)` for every real `x > 0`
and every real width `w`. The `-1` of `f = Λ - 1` is removed exactly by the
zero mean of `ktilde`. -/
theorem reader_eq_columns {x w : ℝ} (hx : 0 < x) :
    V298.Dtilde x w V282.f =
      ∑ d ∈ Icc 1 (blockTop x w), V295.h d * columnReader x w d := by
  rw [V298.Dtilde_f_eq_vonMangoldt w hx, V307.vonMangoldt_eq_h_mul_B]
  exact Dtilde_mul_eq_columns hx V295.h V298.B

theorem column_eq_zero_of_gt_top {x w : ℝ} (f : ArithmeticFunction ℝ) {d : ℕ}
    (hd : blockTop x w < d) : column x w f d = 0 := by
  unfold column
  apply Finset.sum_eq_zero
  intro s hs
  exfalso
  simp only [Finset.mem_filter, Finset.mem_Icc] at hs
  have h1 := le_blockTop_of_mem_blk hs.2
  have h2 : d ≤ d * s := Nat.le_mul_of_pos_right d (by omega)
  omega

theorem filter_eq_progression {x w : ℝ} (hx : 0 < x) {d : ℕ} (hd : 0 < d) :
    (Icc 1 (blockTop x w)).filter (fun s => d * s ∈ V282.blk x w) =
      V298.progression x w d := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_Icc, V298.progression]
  rw [V295.dilation_mem hd]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩
    · rcases Nat.eq_zero_or_pos s with hs | hs
      · exfalso
        rw [hs, mul_zero] at h
        exact zero_not_mem_blk hx h
      · exact hs
    · have h1 := le_blockTop_of_mem_blk h
      have h2 : s ≤ d * s := Nat.le_mul_of_pos_left s hd
      omega

theorem column_eq_dilatedProjected {x w : ℝ} (hx : 0 < x) (f : ArithmeticFunction ℝ)
    {d : ℕ} (hd : 0 < d) : column x w f d = V298.dilatedProjected x w f d := by
  unfold column V298.dilatedProjected
  rw [filter_eq_progression hx hd]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Bridge to the V298 dilated projected reader. -/
theorem columnReader_eq_dilatedProjected_B {x w : ℝ} (hx : 0 < x) {d : ℕ} (hd : 0 < d) :
    columnReader x w d = V298.dilatedProjected x w V298.B d :=
  column_eq_dilatedProjected hx V298.B hd

theorem column_eq_zero_of_gt_half {x w : ℝ} {f : ArithmeticFunction ℝ} (hf : f 1 = 0)
    {d : ℕ} (hd : blockTop x w / 2 < d) : column x w f d = 0 := by
  unfold column
  apply Finset.sum_eq_zero
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_Icc] at hs
  obtain ⟨⟨hs1, _⟩, hmem⟩ := hs
  have hN := le_blockTop_of_mem_blk hmem
  by_cases h1 : s = 1
  · rw [h1, hf, zero_mul]
  · exfalso
    have hs2 : 2 ≤ s := by omega
    have : d * 2 ≤ d * s := Nat.mul_le_mul_left d hs2
    omega

/-- Columns above half the block vanish because `B 1 = 0`. -/
theorem columnReader_eq_zero_of_gt_half {x w : ℝ} {d : ℕ} (hd : blockTop x w / 2 < d) :
    columnReader x w d = 0 :=
  column_eq_zero_of_gt_half V307.B_one hd

/-- Splitting `Σ_{1 ≤ d ≤ N}` at a cutoff `E` when terms above `N` vanish. -/
theorem sum_Icc_split (F : ℕ → ℝ) {N E : ℕ} (hF : ∀ d, N < d → F d = 0) :
    ∑ d ∈ Icc 1 N, F d = ∑ d ∈ Icc 1 E, F d + ∑ d ∈ Icc (E + 1) N, F d := by
  by_cases hEN : E ≤ N
  · have h1 : Icc 1 N = Ioc 0 N := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have h2 : Icc 1 E = Ioc 0 E := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have h3 : Icc (E + 1) N = Ioc E N := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [h1, h2, h3, Finset.sum_Ioc_consecutive F (Nat.zero_le E) hEN]
  · push_neg at hEN
    rw [Finset.Icc_eq_empty (show ¬ (E + 1 ≤ N) by omega), Finset.sum_empty, add_zero]
    apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hEN.le)
    intro d hd hd'
    simp only [Finset.mem_Icc] at hd hd'
    exact hF d (by omega)

/-- `Σ_{1 ≤ s ≤ N} F s = F 1 + Σ_{2 ≤ s ≤ Q} F s` when `F` vanishes above `N` and,
for `s ≥ 2`, above `Q`. -/
theorem sum_Icc_one_split (F : ℕ → ℝ) {N Q : ℕ} (hN : ∀ s, N < s → F s = 0)
    (hQ : ∀ s, 2 ≤ s → Q < s → F s = 0) :
    ∑ s ∈ Icc 1 N, F s = F 1 + ∑ s ∈ Icc 2 Q, F s := by
  have h1 : ∑ s ∈ Icc 1 N, F s = ∑ s ∈ Icc 1 (max N Q), F s := by
    apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (le_max_left _ _))
    intro s hs hs'
    simp only [Finset.mem_Icc] at hs hs'
    exact hN s (by omega)
  have h2 : ∑ s ∈ Icc 2 Q, F s = ∑ s ∈ Icc 2 (max N Q), F s := by
    apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (le_max_right _ _))
    intro s hs hs'
    simp only [Finset.mem_Icc] at hs hs'
    exact hQ s (by omega) (by omega)
  rw [h1, h2]
  rcases Nat.eq_zero_or_pos (max N Q) with h0 | hpos
  · rw [h0, Finset.Icc_eq_empty (show ¬ (1 : ℕ) ≤ 0 by omega),
      Finset.Icc_eq_empty (show ¬ (2 : ℕ) ≤ 0 by omega), Finset.sum_empty,
      hN 1 (by omega), add_zero]
  · have herase : (Icc 1 (max N Q)).erase 1 = Icc 2 (max N Q) := by
      ext s
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [← herase, Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hpos⟩)]

/-- The `d ≤ E x` columns assemble exactly to `V298.fullWeighted` (`h_E * B = Λ * P_E`);
indices `d > N` contribute empty columns. -/
theorem dense_eq_fullWeighted {x w : ℝ} (hx : 0 < x) :
    (∑ d ∈ Icc 1 (V295.E x), V295.h d * columnReader x w d) = V298.fullWeighted x w := by
  have hfw : V298.fullWeighted x w =
      ∑ d ∈ Icc 1 (blockTop x w), V298.h_E (V295.E x) d * columnReader x w d := by
    unfold V298.fullWeighted
    rw [V298.lambda_P_E_eq_h_E_B]
    exact Dtilde_mul_eq_columns hx (V298.h_E (V295.E x)) V298.B
  rw [hfw]
  have hL : ∑ d ∈ Icc 1 (min (blockTop x w) (V295.E x)), V295.h d * columnReader x w d =
      ∑ d ∈ Icc 1 (V295.E x), V295.h d * columnReader x w d := by
    apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (min_le_right _ _))
    intro d hd hd'
    simp only [Finset.mem_Icc] at hd hd'
    rw [columnReader_eq_column, column_eq_zero_of_gt_top _ (by omega), mul_zero]
  have hR : ∑ d ∈ Icc 1 (min (blockTop x w) (V295.E x)), V298.h_E (V295.E x) d * columnReader x w d =
      ∑ d ∈ Icc 1 (blockTop x w), V298.h_E (V295.E x) d * columnReader x w d := by
    apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (min_le_left _ _))
    intro d hd hd'
    simp only [Finset.mem_Icc] at hd hd'
    rw [V298.h_E_apply, if_neg (by omega), zero_mul]
  rw [← hL, ← hR]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [Finset.mem_Icc] at hd
  rw [V298.h_E_apply, if_pos (by omega)]

/-- The sparse columns `E x < d ≤ N` are exactly minus the Λ-weighted lower-column
sum of the V298 descent. -/
theorem sparse_eq_neg_lower {x w : ℝ} (hx : 256 ≤ x) :
    (∑ d ∈ Icc (V295.E x + 1) (blockTop x w), V295.h d * columnReader x w d) =
      -(∑ q ∈ Icc 2 (V295.Q x w), vonMangoldt q * V298.lowerColumn x w q) := by
  have hx0 : 0 < x := by linarith
  have hsplit : ∑ d ∈ Icc 1 (blockTop x w), V295.h d * columnReader x w d =
      ∑ d ∈ Icc 1 (V295.E x), V295.h d * columnReader x w d +
        ∑ d ∈ Icc (V295.E x + 1) (blockTop x w), V295.h d * columnReader x w d :=
    sum_Icc_split _ (fun d hd => by
      rw [columnReader_eq_column, column_eq_zero_of_gt_top _ hd, mul_zero])
  have hD := reader_eq_columns (w := w) hx0
  have hdesc := V298.exact_descent_centered w hx
  have hdense := dense_eq_fullWeighted (w := w) hx0
  linarith

/-- The dense sum is bounded by the proved `V298.fullWeighted_abs_le`; this bounds
the assembled dense sum, not its columns individually. -/
theorem dense_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |∑ d ∈ Icc 1 (V295.E x), V295.h d * columnReader x w d| ≤
      13 * V298.C0 * (1 + Real.log (4 * x)) := by
  rw [dense_eq_fullWeighted (by linarith)]
  exact V298.fullWeighted_abs_le hx hw

theorem log_le_of_le_top {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {d : ℕ}
    (hd1 : 1 ≤ d) (hdN : d ≤ blockTop x w) :
    0 ≤ Real.log d ∧ Real.log d ≤ Real.log (4 * x) := by
  have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hwx : w * x ≤ 4 * x := by rcases hw with rfl | rfl <;> nlinarith
  have hwx0 : 0 ≤ w * x := by rcases hw with rfl | rfl <;> positivity
  have hdR : (d : ℝ) ≤ 4 * x := by
    have h1 : (d : ℝ) ≤ blockTop x w := by exact_mod_cast hdN
    linarith [blockTop_cast_le hwx0]
  exact ⟨Real.log_nonneg hd1R, Real.log_le_log (by linarith) hdR⟩

/-- Uniform column bound from the proved `U`, `V`, `R` bounds and the two zero
moments; columns with `d = 0` or `d > N` are empty. -/
theorem columnReader_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) (d : ℕ) :
    |columnReader x w d| ≤ 13 * V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log (4 * x) := Real.log_nonneg (by linarith)
  have hC := V298.C0_nonneg
  have hM := V298.M0_nonneg
  have hlog4 := V298.log_four_nonneg
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hbound : 0 ≤ 13 * V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x := by positivity
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0
    have hz : columnReader x w 0 = 0 := by
      unfold columnReader
      apply Finset.sum_eq_zero
      intro s hs
      exfalso
      simp only [Finset.mem_filter, zero_mul] at hs
      exact zero_not_mem_blk hx0 hs.2
    rw [hz, abs_zero]
    exact hbound
  by_cases hdN : blockTop x w < d
  · rw [columnReader_eq_column, column_eq_zero_of_gt_top _ hdN, abs_zero]
    exact hbound
  push_neg at hdN
  have hlogz : V298.Dtilde x w (fun n => Real.log n) = 0 := V298.ktilde_log_moment hx hw
  have hform : columnReader x w d =
      V295.a * (V298.V x w d + (V298.M3 - Real.log d) * V298.U x w d) + V298.R x w d := by
    rw [columnReader_eq_dilatedProjected_B hx0 hd0, V298.dilated_B_exact hx0 hd0,
      V298.Dtilde_const w 1 hx0, hlogz]
    ring
  rw [hform]
  have hlog := log_le_of_le_top hx hw hd0 hdN
  have hsub : |V298.M3 - Real.log d| ≤ 2 + Real.log (4 * x) := by
    calc
      _ ≤ |V298.M3| + |Real.log d| := abs_sub _ _
      _ = V298.M3 + Real.log d := by rw [abs_of_nonneg V298.M3_nonneg, abs_of_nonneg hlog.1]
      _ ≤ 2 + Real.log (4 * x) := add_le_add V298.M3_le_two hlog.2
  have hU := V298.U_abs_le hx hw hd0
  have hV := V298.V_abs_le hx hw hd0
  have hR := V298.R_abs_le hx hw hd0
  have hinside : |V298.V x w d + (V298.M3 - Real.log d) * V298.U x w d| ≤
      (V298.C0 * Real.log (4 * x) + V298.M0 * Real.log 4) / Real.sqrt x +
        (2 + Real.log (4 * x)) * (V298.C0 / Real.sqrt x) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add hV (mul_le_mul hsub hU (abs_nonneg _) (by linarith))
  have hpos : 0 ≤ (V298.C0 * Real.log (4 * x) + V298.M0 * Real.log 4) / Real.sqrt x +
      (2 + Real.log (4 * x)) * (V298.C0 / Real.sqrt x) := by positivity
  have hmc : V298.M0 * Real.log 4 ≤ V298.C0 :=
    (mul_le_mul_of_nonneg_left V298.log_four_le_two hM).trans (by nlinarith [V298.twoM0_le_C0])
  calc
    _ ≤ |V295.a * (V298.V x w d + (V298.M3 - Real.log d) * V298.U x w d)| + |V298.R x w d| :=
      abs_add_le _ _
    _ = V295.a * |V298.V x w d + (V298.M3 - Real.log d) * V298.U x w d| + |V298.R x w d| := by
      rw [abs_mul, abs_of_nonneg V298.a_nonneg]
    _ ≤ V295.a * ((V298.C0 * Real.log (4 * x) + V298.M0 * Real.log 4) / Real.sqrt x +
          (2 + Real.log (4 * x)) * (V298.C0 / Real.sqrt x)) +
        V298.C0 * (10 + 5 * Real.log (4 * x)) / Real.sqrt x :=
      add_le_add (mul_le_mul_of_nonneg_left hinside V298.a_nonneg) hR
    _ ≤ ((V298.C0 * Real.log (4 * x) + V298.M0 * Real.log 4) / Real.sqrt x +
          (2 + Real.log (4 * x)) * (V298.C0 / Real.sqrt x)) +
        V298.C0 * (10 + 5 * Real.log (4 * x)) / Real.sqrt x :=
      add_le_add ((mul_le_mul_of_nonneg_right V298.a_le_one hpos).trans_eq (one_mul _)) le_rfl
    _ = (V298.C0 * (12 + 7 * Real.log (4 * x)) + V298.M0 * Real.log 4) / Real.sqrt x := by
      ring
    _ ≤ 13 * V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x := by
      apply div_le_div_of_nonneg_right _ hs.le
      nlinarith [mul_nonneg hC hL]

/-- Swapping the factor-pair double sum over the strict tail `E x < d ≤ N`:
`Σ_{E < d ≤ N} h(d) column_f(d) = Σ_{1 ≤ s ≤ N} f(s) T_s` with the V307 tail columns. -/
theorem tail_sum_swap {x w : ℝ} (f : ArithmeticFunction ℝ) :
    ∑ d ∈ Icc (V295.E x + 1) (blockTop x w), V295.h d * column x w f d =
      ∑ s ∈ Icc 1 (blockTop x w), f s * V307.tailColumn x w s := by
  unfold column V307.tailColumn
  simp only [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have hset : Icc (V295.E x + 1) (blockTop x w) = Ico (V295.E x + 1) ⌈w * x⌉₊ := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_Ico, blockTop]
    omega
  rw [hset]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_comm d s]
  split_ifs <;> ring

theorem tailColumn_eq_zero_of_gt_top {x w : ℝ} {s : ℕ} (hs : blockTop x w < s) :
    V307.tailColumn x w s = 0 := by
  unfold V307.tailColumn
  apply Finset.sum_eq_zero
  intro d hd
  simp only [Finset.mem_filter, Finset.mem_Ico] at hd
  exfalso
  have h1 := le_blockTop_of_mem_blk hd.2
  have h2 : s ≤ s * d := Nat.le_mul_of_pos_right s (by omega)
  omega

theorem tailColumn_eq_zero_of_gt_Q {x w : ℝ} {s : ℕ} (hs1 : 1 ≤ s)
    (hs : V295.Q x w < s) : V307.tailColumn x w s = 0 := by
  unfold V307.tailColumn
  apply Finset.sum_eq_zero
  intro d hd
  simp only [Finset.mem_filter, Finset.mem_Ico] at hd
  exfalso
  have hb := (V295.lower_support_bounds hs1 (by omega : V295.E x < d) hd.2).2
  omega

theorem E_lt_ceil {x : ℝ} (hx : 1 < x) : V295.E x < ⌈x⌉₊ := by
  have h1 := V295.E_le_sqrt x
  have h2 : Real.sqrt x < x := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have h3 := Nat.le_ceil x
  have : (V295.E x : ℝ) < (⌈x⌉₊ : ℝ) := by linarith
  exact_mod_cast this

/-- For `x > 1` every block index exceeds `E x`, so the `s = 1` tail column is the
full `h`-reader. -/
theorem tailColumn_one {x w : ℝ} (hx : 1 < x) :
    V307.tailColumn x w 1 = V298.Dtilde x w V295.h := by
  unfold V307.tailColumn V298.Dtilde
  have hE := E_lt_ceil hx
  have hset : (Ico (V295.E x + 1) ⌈w * x⌉₊).filter (fun d => 1 * d ∈ V282.blk x w) =
      V282.blk x w := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ico, one_mul]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      have hd : ⌈x⌉₊ ≤ d ∧ d < ⌈w * x⌉₊ := Finset.mem_Ico.mp h
      exact ⟨⟨by omega, hd.2⟩, h⟩
  rw [hset]
  apply Finset.sum_congr rfl
  intro d _
  rw [one_mul]
  ring

/-- `r` cut off at `M`: `r_le M b = 1 / b²` for `1 ≤ b ≤ M`, else `0`. -/
def r_le (M : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun b => if b = 0 ∨ M < b then 0 else V295.r b, by simp⟩

/-- `h_le M = μ * r_le M`: the squareful-cutoff version of `h = μ * r`. -/
def h_le (M : ℕ) : ArithmeticFunction ℝ := V295.muAF * r_le M

theorem r_le_apply (M b : ℕ) : r_le M b = if b = 0 ∨ M < b then 0 else V295.r b := rfl

theorem h_sub_h_le (M : ℕ) : V295.h - h_le M = V295.muAF * (V295.r - r_le M) := by
  rw [V295.h, h_le, mul_sub]

theorem sum_inv_cube_le_aux {M : ℕ} (hM : 1 ≤ M) {N : ℕ} (hN : M ≤ N) :
    ∑ b ∈ Icc (M + 1) N, 1 / (b : ℝ) ^ 3 ≤
      1 / (2 * (M : ℝ) ^ 2) - 1 / (2 * (N : ℝ) ^ 2) := by
  induction N, hN using Nat.le_induction with
  | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hM.trans hn)
    have key : 1 / ((n + 1 : ℕ) : ℝ) ^ 3 ≤
        1 / (2 * (n : ℝ) ^ 2) - 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 ≤ 2 * ((n : ℝ) + 1) ^ 2 * (3 * (n : ℝ) + 1) := by positivity
      nlinarith [hpos]
    linarith

/-- Telescoping tail bound `Σ_{M < b ≤ N} b⁻³ ≤ 1 / (2 M²)` for `M ≥ 1`. -/
theorem sum_inv_cube_le {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ b ∈ Icc (M + 1) N, 1 / (b : ℝ) ^ 3 ≤ 1 / (2 * (M : ℝ) ^ 2) := by
  by_cases hN : M ≤ N
  · have h := sum_inv_cube_le_aux hM hN
    have : 0 ≤ 1 / (2 * (N : ℝ) ^ 2) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- Unconditional squareful reduction: the `h - h_le ⌈x^{1/4}⌉₊` part of the sparse
column sum is bounded by `26 C0 (1 + log 4x)`. It uses only `|μ| ≤ 1`, the uniform
column bound and the telescoping `b⁻³` tail. -/
theorem sparse_squareful_tail_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |∑ d ∈ Icc (V295.E x + 1) (blockTop x w),
        (V295.h d - h_le ⌈Real.sqrt (Real.sqrt x)⌉₊ d) * columnReader x w d| ≤
      26 * V298.C0 * (1 + Real.log (4 * x)) := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log (4 * x) := Real.log_nonneg (by linarith)
  have hC := V298.C0_nonneg
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hKb : 0 ≤ 13 * V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x := by positivity
  have hwx : w * x ≤ 4 * x := by rcases hw with rfl | rfl <;> nlinarith
  have hwx0 : 0 ≤ w * x := by rcases hw with rfl | rfl <;> positivity
  have hN4 : (blockTop x w : ℝ) ≤ 4 * x := (blockTop_cast_le hwx0).trans hwx
  have hM1 : 1 ≤ ⌈Real.sqrt (Real.sqrt x)⌉₊ :=
    Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hs)
  have hM2 : Real.sqrt x ≤ (⌈Real.sqrt (Real.sqrt x)⌉₊ : ℝ) ^ 2 := by
    have h1 := Nat.le_ceil (Real.sqrt (Real.sqrt x))
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (Real.sqrt_nonneg x)] at h2
  have hA0 : 0 ∉ Icc (V295.E x + 1) (blockTop x w) := by
    intro h
    have := (Finset.mem_Icc.mp h).1
    omega
  have hAN : ∀ n ∈ Icc (V295.E x + 1) (blockTop x w), n ≤ blockTop x w :=
    fun n hn => (Finset.mem_Icc.mp hn).2
  have hconv : ∑ d ∈ Icc (V295.E x + 1) (blockTop x w),
      (V295.h d - h_le ⌈Real.sqrt (Real.sqrt x)⌉₊ d) * columnReader x w d =
      ∑ b ∈ Icc 1 (blockTop x w), (V295.r - r_le ⌈Real.sqrt (Real.sqrt x)⌉₊) b *
        ∑ a ∈ (Icc 1 (blockTop x w)).filter
          (fun a => b * a ∈ Icc (V295.E x + 1) (blockTop x w)),
          columnReader x w (b * a) * V295.muAF a := by
    have h1 : ∀ d ∈ Icc (V295.E x + 1) (blockTop x w),
        (V295.h d - h_le ⌈Real.sqrt (Real.sqrt x)⌉₊ d) * columnReader x w d =
          columnReader x w d * ((V295.r - r_le ⌈Real.sqrt (Real.sqrt x)⌉₊) * V295.muAF) d := by
      intro d _
      rw [mul_comm (V295.r - r_le _), ← h_sub_h_le, V307.af_sub_apply]
      ring
    rw [Finset.sum_congr rfl h1]
    exact V307.conv_reindex (columnReader x w) (V295.r - r_le _) V295.muAF _ _ hA0 hAN
  have hinner : ∀ b ∈ Icc 1 (blockTop x w),
      |∑ a ∈ (Icc 1 (blockTop x w)).filter
          (fun a => b * a ∈ Icc (V295.E x + 1) (blockTop x w)),
          columnReader x w (b * a) * V295.muAF a| ≤
        ((blockTop x w : ℝ) / b) * (13 * V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x) := by
    intro b hb
    have hb1 : 0 < b := (Finset.mem_Icc.mp hb).1
    calc
      _ ≤ ∑ a ∈ (Icc 1 (blockTop x w)).filter
            (fun a => b * a ∈ Icc (V295.E x + 1) (blockTop x w)),
            |columnReader x w (b * a) * V295.muAF a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ (Icc 1 (blockTop x w)).filter
            (fun a => b * a ∈ Icc (V295.E x + 1) (blockTop x w)),
            13 * V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        calc
          _ ≤ 13 * V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x * 1 :=
            mul_le_mul (columnReader_abs_le hx hw (b * a)) (V295.muAF_abs_le_one a)
              (abs_nonneg _) hKb
          _ = _ := mul_one _
      _ = (((Icc 1 (blockTop x w)).filter
            (fun a => b * a ∈ Icc (V295.E x + 1) (blockTop x w))).card : ℝ) *
            (13 * V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((blockTop x w / b : ℕ) : ℝ) * (13 * V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x) := by
        apply mul_le_mul_of_nonneg_right _ hKb
        have hsub : (Icc 1 (blockTop x w)).filter
            (fun a => b * a ∈ Icc (V295.E x + 1) (blockTop x w)) ⊆ Icc 1 (blockTop x w / b) := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
          refine ⟨ha.1.1, ?_⟩
          rw [Nat.le_div_iff_mul_le hb1, mul_comm]
          exact ha.2.2
        have hc := Finset.card_le_card hsub
        rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
        exact_mod_cast hc
      _ ≤ _ := mul_le_mul_of_nonneg_right Nat.cast_div_le hKb
  have hterm : ∀ b ∈ Icc 1 (blockTop x w),
      |(V295.r - r_le ⌈Real.sqrt (Real.sqrt x)⌉₊) b *
        ∑ a ∈ (Icc 1 (blockTop x w)).filter
          (fun a => b * a ∈ Icc (V295.E x + 1) (blockTop x w)),
          columnReader x w (b * a) * V295.muAF a| ≤
        if ⌈Real.sqrt (Real.sqrt x)⌉₊ < b then
          (blockTop x w : ℝ) * (13 * V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x) *
            (1 / (b : ℝ) ^ 3)
        else 0 := by
    intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb1
    rw [abs_mul, V307.af_sub_apply, r_le_apply, V295.r_apply]
    by_cases hMb : ⌈Real.sqrt (Real.sqrt x)⌉₊ < b
    · rw [if_pos (Or.inr hMb : b = 0 ∨ ⌈Real.sqrt (Real.sqrt x)⌉₊ < b), sub_zero, if_pos hMb,
        abs_of_nonneg (by positivity)]
      calc
        _ ≤ 1 / (b : ℝ) ^ 2 * (((blockTop x w : ℝ) / b) *
              (13 * V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x)) :=
          mul_le_mul_of_nonneg_left (hinner b hb) (by positivity)
        _ = _ := by ring
    · rw [if_neg (by omega : ¬ (b = 0 ∨ ⌈Real.sqrt (Real.sqrt x)⌉₊ < b)), sub_self, abs_zero,
        zero_mul, if_neg hMb]
  have hfilter : (Icc 1 (blockTop x w)).filter (fun b => ⌈Real.sqrt (Real.sqrt x)⌉₊ < b) =
      Icc (⌈Real.sqrt (Real.sqrt x)⌉₊ + 1) (blockTop x w) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hinv : 1 / (2 * (⌈Real.sqrt (Real.sqrt x)⌉₊ : ℝ) ^ 2) ≤ 1 / (2 * Real.sqrt x) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  calc
    _ = |∑ b ∈ Icc 1 (blockTop x w), (V295.r - r_le ⌈Real.sqrt (Real.sqrt x)⌉₊) b *
          ∑ a ∈ (Icc 1 (blockTop x w)).filter
            (fun a => b * a ∈ Icc (V295.E x + 1) (blockTop x w)),
            columnReader x w (b * a) * V295.muAF a| := by rw [hconv]
    _ ≤ ∑ b ∈ Icc 1 (blockTop x w), |(V295.r - r_le ⌈Real.sqrt (Real.sqrt x)⌉₊) b *
          ∑ a ∈ (Icc 1 (blockTop x w)).filter
            (fun a => b * a ∈ Icc (V295.E x + 1) (blockTop x w)),
            columnReader x w (b * a) * V295.muAF a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ Icc 1 (blockTop x w),
          (if ⌈Real.sqrt (Real.sqrt x)⌉₊ < b then
            (blockTop x w : ℝ) * (13 * V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x) *
              (1 / (b : ℝ) ^ 3)
          else 0) := Finset.sum_le_sum hterm
    _ = ∑ b ∈ (Icc 1 (blockTop x w)).filter (fun b => ⌈Real.sqrt (Real.sqrt x)⌉₊ < b),
          (blockTop x w : ℝ) * (13 * V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x) *
            (1 / (b : ℝ) ^ 3) := (Finset.sum_filter _ _).symm
    _ = ∑ b ∈ Icc (⌈Real.sqrt (Real.sqrt x)⌉₊ + 1) (blockTop x w),
          (blockTop x w : ℝ) * (13 * V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x) *
            (1 / (b : ℝ) ^ 3) := by rw [hfilter]
    _ = (blockTop x w : ℝ) * (13 * V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x) *
          ∑ b ∈ Icc (⌈Real.sqrt (Real.sqrt x)⌉₊ + 1) (blockTop x w), 1 / (b : ℝ) ^ 3 := by
      rw [Finset.mul_sum]
    _ ≤ (blockTop x w : ℝ) * (13 * V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x) *
          (1 / (2 * (⌈Real.sqrt (Real.sqrt x)⌉₊ : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (sum_inv_cube_le hM1 _) (by positivity)
    _ ≤ 4 * x * (13 * V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x) *
          (1 / (2 * Real.sqrt x)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hN4 hKb) hinv (by positivity) (by positivity)
    _ = 26 * V298.C0 * (1 + Real.log (4 * x)) * (x / (Real.sqrt x * Real.sqrt x)) := by ring
    _ = 26 * V298.C0 * (1 + Real.log (4 * x)) := by
      rw [hss, div_self hx0.ne', mul_one]

end DesertTargetAudit.V308

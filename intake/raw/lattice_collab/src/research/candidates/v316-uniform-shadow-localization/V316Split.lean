import V316Shadow

/-!
V316 (T3): the exact signed split of the actual V298 reader `Dtilde x w V282.f`
(through V313 `Dtilde_f_eq_neg_sum_harmonicG_Icc`) into small senders `q ≤ Y` and the
filtered large-sender remainder, the clipped cutoff
`Y_η = min (N, ⌊x^(1/2+η)⌋₊)`, and the small-sender estimate
`|S_{Y_η}| ≤ (4 M0/√x) Y_η log(2x) ≤ 4 M0 x^η log(2x)`.

Every sender `q ∈ Icc 2 N` keeps its original von Mangoldt weight (every prime power,
zero weight off prime powers). No bound on the large-sender remainder is asserted.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace DesertTargetAudit.V316

/-- Small-sender part `S_Y = - ∑_{q ∈ Icc 2 Y} Λ(q) A(q)`. -/
def smallShadow (x w : ℝ) (Y : ℕ) : ℝ :=
  - ∑ q ∈ Finset.Icc 2 Y,
      (ArithmeticFunction.vonMangoldt q : ℝ) * V313.harmonicG x w q

/-- Large-sender remainder `R_Y = - ∑_{q ∈ (Icc 2 N).filter (Y < ·)} Λ(q) A(q)`,
with `N = (⌈w x⌉₊ - 1) / 2`. -/
def largeShadow (x w : ℝ) (Y : ℕ) : ℝ :=
  - ∑ q ∈ (Finset.Icc 2 ((⌈w * x⌉₊ - 1) / 2)).filter (fun q => Y < q),
      (ArithmeticFunction.vonMangoldt q : ℝ) * V313.harmonicG x w q

/-- Clipped sender cutoff `Y_η(x, w) = min (N, ⌊x^(1/2+η)⌋₊)`. -/
def cutoff (η x w : ℝ) : ℕ :=
  min ((⌈w * x⌉₊ - 1) / 2) ⌊x ^ (1 / 2 + η)⌋₊

/-- **(T3) partition.** For `x > 0`, arbitrary real `w` and natural `Y ≤ N`,
`Dtilde x w f = S_Y + R_Y`; this covers `Y = 0, 1, N` and every empty range. -/
theorem Dtilde_eq_small_add_large {x : ℝ} (w : ℝ) (hx : 0 < x) {Y : ℕ}
    (hY : Y ≤ (⌈w * x⌉₊ - 1) / 2) :
    V298.Dtilde x w V282.f = smallShadow x w Y + largeShadow x w Y := by
  rw [V313.Dtilde_f_eq_neg_sum_harmonicG_Icc w hx, smallShadow, largeShadow,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 ((⌈w * x⌉₊ - 1) / 2))
      (fun q => Y < q)]
  have hsmall : (Finset.Icc 2 ((⌈w * x⌉₊ - 1) / 2)).filter (fun q => ¬ Y < q) =
      Finset.Icc 2 Y := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, not_lt]
    omega
  rw [hsmall]
  ring

/-- For `Y ≥ 1` the filtered remainder is the usual `Icc (Y+1) N` sum. -/
theorem largeShadow_eq_Icc (x w : ℝ) {Y : ℕ} (hY : 1 ≤ Y) :
    largeShadow x w Y =
      - ∑ q ∈ Finset.Icc (Y + 1) ((⌈w * x⌉₊ - 1) / 2),
          (ArithmeticFunction.vonMangoldt q : ℝ) * V313.harmonicG x w q := by
  have hset : (Finset.Icc 2 ((⌈w * x⌉₊ - 1) / 2)).filter (fun q => Y < q) =
      Finset.Icc (Y + 1) ((⌈w * x⌉₊ - 1) / 2) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [largeShadow, hset]

/-- The cutoff never exceeds `N`. -/
theorem cutoff_le_top (η x w : ℝ) : cutoff η x w ≤ (⌈w * x⌉₊ - 1) / 2 :=
  min_le_left _ _

/-- Cutoff/floor cast: `(Y_η : ℝ) ≤ x^(1/2+η)` for `x ≥ 0`. -/
theorem cutoff_cast_le {x : ℝ} (hx : 0 ≤ x) (η w : ℝ) :
    (cutoff η x w : ℝ) ≤ x ^ (1 / 2 + η) := by
  have h1 : cutoff η x w ≤ ⌊x ^ (1 / 2 + η)⌋₊ := min_le_right _ _
  have h2 : ((⌊x ^ (1 / 2 + η)⌋₊ : ℕ) : ℝ) ≤ x ^ (1 / 2 + η) :=
    Nat.floor_le (Real.rpow_nonneg hx _)
  calc
    (cutoff η x w : ℝ) ≤ ((⌊x ^ (1 / 2 + η)⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h2

/-- `|Icc 2 Y| ≤ Y`. -/
theorem card_Icc_two_le (Y : ℕ) : ((Finset.Icc 2 Y).card : ℝ) ≤ (Y : ℝ) := by
  rw [Nat.card_Icc]
  exact_mod_cast (show Y + 1 - 2 ≤ Y by omega)

/-- `log q ≤ log (2x)` for every sender `2 ≤ q ≤ N`. -/
theorem log_sender_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {q : ℕ}
    (hq2 : 2 ≤ q) (hqN : q ≤ (⌈w * x⌉₊ - 1) / 2) :
    Real.log (q : ℝ) ≤ Real.log (2 * x) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hN := senderTop_lt hx hw
  have hqN' : (q : ℝ) ≤ (((⌈w * x⌉₊ - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hqN
  exact Real.log_le_log hq0 (by linarith)

/-- `x^(1/2+η) / √x = x^η` for `x > 0`. -/
theorem rpow_half_add_div_sqrt {x : ℝ} (hx : 0 < x) (η : ℝ) :
    x ^ (1 / 2 + η) / Real.sqrt x = x ^ η := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  rw [Real.rpow_add hx, ← Real.sqrt_eq_rpow, mul_div_cancel_left₀ _ hs.ne']

/-- Small-sender estimate at any natural cutoff `Y ≤ N`:
`|S_Y| ≤ (4 M0/√x) Y log(2x)`. -/
theorem smallShadow_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) {Y : ℕ}
    (hY : Y ≤ (⌈w * x⌉₊ - 1) / 2) :
    |smallShadow x w Y| ≤ 4 * V298.M0 / Real.sqrt x * (Y : ℝ) * Real.log (2 * x) := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hK : 0 ≤ 4 * V298.M0 / Real.sqrt x :=
    div_nonneg (by linarith [V298.M0_nonneg]) hs.le
  have hlog : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  rw [smallShadow, abs_neg]
  calc
    _ ≤ ∑ q ∈ Finset.Icc 2 Y,
          |(ArithmeticFunction.vonMangoldt q : ℝ) * V313.harmonicG x w q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ Finset.Icc 2 Y, 4 * V298.M0 / Real.sqrt x * Real.log (2 * x) := by
      apply Finset.sum_le_sum
      intro q hq
      have hq' := Finset.mem_Icc.mp hq
      rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hΛ : (ArithmeticFunction.vonMangoldt q : ℝ) ≤ Real.log (2 * x) :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (log_sender_le hx hw hq'.1 (hq'.2.trans hY))
      calc
        _ ≤ Real.log (2 * x) * (4 * V298.M0 / Real.sqrt x) :=
          mul_le_mul hΛ (harmonicG_abs_le_uniform hx hw q) (abs_nonneg _) hlog
        _ = _ := mul_comm _ _
    _ = ((Finset.Icc 2 Y).card : ℝ) * (4 * V298.M0 / Real.sqrt x * Real.log (2 * x)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Y : ℝ) * (4 * V298.M0 / Real.sqrt x * Real.log (2 * x)) :=
      mul_le_mul_of_nonneg_right (card_Icc_two_le Y) (mul_nonneg hK hlog)
    _ = _ := by ring

/-- **(T3) small-sender bound at the clipped cutoff**, for every real `η`:
`|S_{Y_η}| ≤ (4 M0/√x) Y_η log(2x)` and `(4 M0/√x) Y_η log(2x) ≤ 4 M0 x^η log(2x)`. -/
theorem smallShadow_cutoff_abs_le {x w : ℝ} (η : ℝ) (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |smallShadow x w (cutoff η x w)| ≤
        4 * V298.M0 / Real.sqrt x * (cutoff η x w : ℝ) * Real.log (2 * x) ∧
      4 * V298.M0 / Real.sqrt x * (cutoff η x w : ℝ) * Real.log (2 * x) ≤
        4 * V298.M0 * x ^ η * Real.log (2 * x) := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hK : 0 ≤ 4 * V298.M0 / Real.sqrt x :=
    div_nonneg (by linarith [V298.M0_nonneg]) hs.le
  have hlog : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  refine ⟨smallShadow_abs_le hx hw (cutoff_le_top η x w), ?_⟩
  have hY := cutoff_cast_le hx0.le η w
  have hid : 4 * V298.M0 / Real.sqrt x * x ^ (1 / 2 + η) = 4 * V298.M0 * x ^ η := by
    rw [← rpow_half_add_div_sqrt hx0 η]
    ring
  calc
    _ ≤ 4 * V298.M0 / Real.sqrt x * x ^ (1 / 2 + η) * Real.log (2 * x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY hK) hlog
    _ = _ := by rw [hid]

/-- Composite form `|S_{Y_η}| ≤ 4 M0 x^η log(2x)`. -/
theorem smallShadow_cutoff_abs_le_rpow_log {x w : ℝ} (η : ℝ) (hx : 256 ≤ x)
    (hw : w = 2 ∨ w = 4) :
    |smallShadow x w (cutoff η x w)| ≤ 4 * V298.M0 * x ^ η * Real.log (2 * x) :=
  (smallShadow_cutoff_abs_le η hx hw).1.trans (smallShadow_cutoff_abs_le η hx hw).2

end DesertTargetAudit.V316

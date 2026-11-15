import ColumnIdentities

/-!
V308 Renormalization (source candidate; exact convolution identities only).

No estimate on any signed reader is claimed in this file, SC1 is not claimed, the
(CI) estimate is not claimed and no RH node moves. Over the pinned V295/V298
declarations (`V295.h = μ * r`, `V295.zetaAF`, `V295.r`, `V295.R = r - 1`,
`V295.a = 1 / Z3`, `V295.scale`, `V298.B = Λ * P`, `V298.g`, `V298.gPositive`,
`V298.M3`, `V298.R`, `V298.Dtilde`) and Mathlib's `moebius_mul_log_eq_vonMangoldt`
it records:

* `gAF := ⟨V298.gPositive, V298.gPositive_zero⟩`, agreeing with `V298.g` at every
  `n ≠ 0`;
* `h_mul_zetaAF : h * ζ = r`, `h_mul_logAF : h * log = Λ * r`;
* `a_between : 0 < a ∧ a < 1` from `V295.Z3_gt_one`;
* `residual_convolution : h * gAF = (1 - a) Λ - a (Λ * R) - (a M3) r`
  (pointwise scalars via `V295.scale`; all products are Dirichlet convolutions);
* `reader_renormalized` (`0 < x`):
  `(1 - a) Dtilde f = a Dtilde (Λ * R) + (a M3) Dtilde r + Dtilde (h * gAF)`;
* `D_g_split` (`256 ≤ x`): the hyperbola split of `Dtilde (h * gAF)` at `E x` into
  `Σ_{d ≤ E} h(d) R(d) - (a M3) Dtilde h + Σ_{2 ≤ s ≤ Q} g(s) T_s`;
* `dense_g_abs_le` (`256 ≤ x`, `w ∈ {2,4}`): `|Σ_{d ≤ E} h(d) R(d)| ≤ C0 (10 + 5 log 4x)`
  from the proved `V298.R_abs_le`.

The `256 ≤ x` hypothesis of `D_g_split` is kept deliberately: it guarantees
`E x < ⌈x⌉₊`, so the `s = 1` tail column is the full `h`-reader and no factor pair
is counted twice. Nothing here signs or bounds `Dtilde (Λ * R)` or `Dtilde (h * gAF)`.
-/

noncomputable section
open Finset ArithmeticFunction

namespace DesertTargetAudit.V308

/-- The centered coefficient `g` as an arithmetic function (zero at `0`). -/
def gAF : ArithmeticFunction ℝ := ⟨V298.gPositive, V298.gPositive_zero⟩

theorem gAF_apply {n : ℕ} (hn : n ≠ 0) : gAF n = V298.g n := V298.gPositive_eq hn

theorem gAF_one : gAF 1 = -(V295.a * V298.M3) := by
  rw [gAF_apply one_ne_zero, V298.g, V307.B_one, Nat.cast_one, Real.log_one]
  ring

theorem h_mul_zetaAF : V295.h * V295.zetaAF = V295.r := by
  rw [V295.h, mul_right_comm, V295.muAF_mul_zetaAF, one_mul]

theorem muAF_mul_log : V295.muAF * ArithmeticFunction.log = vonMangoldt :=
  ArithmeticFunction.moebius_mul_log_eq_vonMangoldt

theorem h_mul_logAF : V295.h * ArithmeticFunction.log = vonMangoldt * V295.r := by
  rw [V295.h, mul_right_comm, muAF_mul_log]

theorem a_between : 0 < V295.a ∧ V295.a < 1 := by
  have hZ := V295.Z3_gt_one
  unfold V295.a
  exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr hZ⟩

theorem gAF_eq : gAF = V298.B - V295.scale V295.a ArithmeticFunction.log -
    V295.scale (V295.a * V298.M3) V295.zetaAF := by
  ext n
  rw [V307.af_sub_apply, V307.af_sub_apply, V295.scale_apply, V295.scale_apply]
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [gAF_apply hn, V295.zetaAF_apply hn, ArithmeticFunction.log_apply, V298.g]
    ring

/-- Exact residual convolution: `h * gAF = (1 - a) Λ - a (Λ * R) - (a M3) r`. -/
theorem residual_convolution :
    V295.h * gAF =
      V295.scale (1 - V295.a) vonMangoldt -
      V295.scale V295.a (vonMangoldt * V295.R) -
      V295.scale (V295.a * V298.M3) V295.r := by
  have hr : vonMangoldt * V295.r = vonMangoldt + vonMangoldt * V295.R := by
    rw [V295.R]
    ring
  rw [gAF_eq, mul_sub, mul_sub, V295.mul_scale, V295.mul_scale, ← V307.vonMangoldt_eq_h_mul_B,
    h_mul_logAF, h_mul_zetaAF, hr]
  ext n
  simp only [V307.af_sub_apply, V295.scale_apply, ArithmeticFunction.add_apply]
  ring

/-- Renormalized reader identity for every real `x > 0` and every real width. -/
theorem reader_renormalized {x w : ℝ} (hx : 0 < x) :
    (1 - V295.a) * V298.Dtilde x w V282.f =
      V295.a * V298.Dtilde x w (fun n => (vonMangoldt * V295.R) n) +
      (V295.a * V298.M3) * V298.Dtilde x w V295.r +
      V298.Dtilde x w (fun n => (V295.h * gAF) n) := by
  rw [V298.Dtilde_f_eq_vonMangoldt w hx, residual_convolution]
  unfold V298.Dtilde
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  simp only [V307.af_sub_apply, V295.scale_apply]
  ring

/-- Hyperbola split of `D_g = Dtilde (h * gAF)` at `E x`: dense columns are the V298
`R` cells, the `s = 1` tail column is `-(a M3) Dtilde h`, and the remaining tail is
`g`-weighted over the V307 tail columns `2 ≤ s ≤ Q`. -/
theorem D_g_split {x w : ℝ} (hx : 256 ≤ x) :
    V298.Dtilde x w (fun n => (V295.h * gAF) n) =
      (∑ d ∈ Icc 1 (V295.E x), V295.h d * V298.R x w d) -
      (V295.a * V298.M3) * V298.Dtilde x w V295.h +
      ∑ s ∈ Icc 2 (V295.Q x w), V298.g s * V307.tailColumn x w s := by
  have hx0 : 0 < x := by linarith
  have hsplit : ∑ d ∈ Icc 1 (blockTop x w), V295.h d * column x w gAF d =
      ∑ d ∈ Icc 1 (V295.E x), V295.h d * column x w gAF d +
        ∑ d ∈ Icc (V295.E x + 1) (blockTop x w), V295.h d * column x w gAF d :=
    sum_Icc_split _ (fun d hd => by rw [column_eq_zero_of_gt_top _ hd, mul_zero])
  have hdense : ∑ d ∈ Icc 1 (V295.E x), V295.h d * column x w gAF d =
      ∑ d ∈ Icc 1 (V295.E x), V295.h d * V298.R x w d := by
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [column_eq_dilatedProjected hx0 gAF hd0]
    congr 1
    unfold V298.R V298.dilatedProjected
    apply Finset.sum_congr rfl
    intro m hm
    have hm0 : m ≠ 0 := by
      intro h0
      have hmem := (V295.dilation_mem hd0).mp hm
      rw [h0, mul_zero] at hmem
      exact zero_not_mem_blk hx0 hmem
    rw [gAF_apply hm0]
  have htail : ∑ s ∈ Icc 1 (blockTop x w), gAF s * V307.tailColumn x w s =
      gAF 1 * V307.tailColumn x w 1 +
        ∑ s ∈ Icc 2 (V295.Q x w), gAF s * V307.tailColumn x w s :=
    sum_Icc_one_split _
      (fun s hs => by
        show gAF s * V307.tailColumn x w s = 0
        rw [tailColumn_eq_zero_of_gt_top hs, mul_zero])
      (fun s hs2 hsQ => by
        show gAF s * V307.tailColumn x w s = 0
        rw [tailColumn_eq_zero_of_gt_Q (by omega) hsQ, mul_zero])
  have hsparse : ∑ d ∈ Icc (V295.E x + 1) (blockTop x w), V295.h d * column x w gAF d =
      -(V295.a * V298.M3) * V298.Dtilde x w V295.h +
        ∑ s ∈ Icc 2 (V295.Q x w), V298.g s * V307.tailColumn x w s := by
    rw [tail_sum_swap gAF, htail, gAF_one, tailColumn_one (by linarith)]
    congr 1
    apply Finset.sum_congr rfl
    intro s hs
    rw [gAF_apply (by have := (Finset.mem_Icc.mp hs).1; omega)]
  rw [Dtilde_mul_eq_columns hx0 V295.h gAF, hsplit, hdense, hsparse]
  ring

/-- The dense `R`-sum is bounded by the proved `V298.R_abs_le` and `|h| ≤ 1`. -/
theorem dense_g_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |∑ d ∈ Icc 1 (V295.E x), V295.h d * V298.R x w d| ≤
      V298.C0 * (10 + 5 * Real.log (4 * x)) := by
  have hL : 0 ≤ Real.log (4 * x) := Real.log_nonneg (by linarith)
  have hC := V298.C0_nonneg
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hK : 0 ≤ V298.C0 * (10 + 5 * Real.log (4 * x)) := by positivity
  have hmass : (∑ d ∈ Icc 1 (V295.E x), |V295.h d|) ≤ Real.sqrt x :=
    (V298.h_abs_sum_le _).trans (V295.E_le_sqrt x)
  calc
    _ ≤ ∑ d ∈ Icc 1 (V295.E x), |V295.h d * V298.R x w d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 (V295.E x),
          |V295.h d| * (V298.C0 * (10 + 5 * Real.log (4 * x)) / Real.sqrt x) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (V298.R_abs_le hx hw (Finset.mem_Icc.mp hd).1)
        (abs_nonneg _)
    _ = (∑ d ∈ Icc 1 (V295.E x), |V295.h d|) *
          (V298.C0 * (10 + 5 * Real.log (4 * x)) / Real.sqrt x) := (Finset.sum_mul ..).symm
    _ ≤ Real.sqrt x * (V298.C0 * (10 + 5 * Real.log (4 * x)) / Real.sqrt x) :=
      mul_le_mul_of_nonneg_right hmass (div_nonneg hK hs.le)
    _ = V298.C0 * (10 + 5 * Real.log (4 * x)) := by field_simp

end DesertTargetAudit.V308

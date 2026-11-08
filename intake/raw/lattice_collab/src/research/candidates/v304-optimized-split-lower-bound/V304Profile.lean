import V304Definitions

/-! V304 actual profile, first milestone: `smoothKernel_eq` and `eta_pos`.
Uncompiled source draft. No floating evaluation is used: the only numeric
inputs are Mathlib's certified bounds `Real.log_two_gt_d9`, `Real.log_two_lt_d9`
and exact rational squares checked by `norm_num` for `Real.sqrt 2`. -/

noncomputable section
open Finset
namespace DesertTargetAudit.V304
open UnequalSplit

/-! ## Theorem 1: the smooth kernel agrees with the zero-extended kernel on the block -/

theorem smoothKernel_eq (x n : ℕ) (hn : n ∈ V282.blk (x : ℝ) 2) :
    smoothKernel x n = ktildeZeroExt x 2 n := by
  have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  unfold ktildeZeroExt
  rw [h2, if_pos hn]
  rfl

/-! ## Theorem 2: positivity of `eta = kappa 2 1` -/

theorem profile_mean_two :
    V298.Continuum.mean 2 = 2 * Real.log 2 - 1 := by
  unfold V298.Continuum.mean V298.Continuum.L
  ring1

theorem profile_V_two :
    V298.Continuum.V 2 = 1 - 2 * Real.log 2 ^ 2 := by
  unfold V298.Continuum.V V298.Continuum.L
  ring1

theorem profile_eta_closed_form :
    eta = 2 * (Real.sqrt 2 - 1) - Real.log 2 +
      (4 * Real.log 2 * (Real.sqrt 2 - 1) - (Real.sqrt 2 + 1) * Real.log 2 ^ 2) /
        (1 - 2 * Real.log 2 ^ 2) * (2 * Real.log 2 - 1) := by
  unfold eta V298.Continuum.kappa V298.Continuum.beta
  rw [profile_V_two, profile_mean_two, Real.sqrt_one, Real.log_one]
  unfold V298.Continuum.A V298.Continuum.B V298.Continuum.L
  ring

/-- Pure real-arithmetic core: positivity of the closed form on the certified
rational boxes `69314718e-8 < l < 69314719e-8`, `141421356e-8 < s < 141421357e-8`. -/
theorem profile_poly_pos (l s : ℝ)
    (hl0 : (69314718 / 100000000 : ℝ) < l) (hl1 : l < (69314719 / 100000000 : ℝ))
    (hs0 : (141421356 / 100000000 : ℝ) < s) (hs1 : s < (141421357 / 100000000 : ℝ)) :
    0 < 2 * (s - 1) - l +
      (4 * l * (s - 1) - (s + 1) * l ^ 2) / (1 - 2 * l ^ 2) * (2 * l - 1) := by
  have hl_pos : 0 < l := lt_trans (by norm_num) hl0
  have hs_pos : 0 < s := lt_trans (by norm_num) hs0
  -- monomial interval bounds, all by exact products of positive bounds
  have hll_hi : l * l < (69314719 / 100000000 : ℝ) * (69314719 / 100000000 : ℝ) :=
    mul_lt_mul'' hl1 hl1 hl_pos.le hl_pos.le
  have hll_lo : (69314718 / 100000000 : ℝ) * (69314718 / 100000000 : ℝ) < l * l :=
    mul_lt_mul'' hl0 hl0 (by norm_num) (by norm_num)
  have hls_hi : l * s < (69314719 / 100000000 : ℝ) * (141421357 / 100000000 : ℝ) :=
    mul_lt_mul'' hl1 hs1 hl_pos.le hs_pos.le
  have hlls_lo : (69314718 / 100000000 : ℝ) * (69314718 / 100000000 : ℝ) *
      (141421356 / 100000000 : ℝ) < l * l * s :=
    mul_lt_mul'' hll_lo hs0 (by norm_num) (by norm_num)
  have hlll_hi : l * l * l < (69314719 / 100000000 : ℝ) * (69314719 / 100000000 : ℝ) *
      (69314719 / 100000000 : ℝ) :=
    mul_lt_mul'' hll_hi hl1 (mul_pos hl_pos hl_pos).le hl_pos.le
  have hllls_hi : l * l * l * s < (69314719 / 100000000 : ℝ) * (69314719 / 100000000 : ℝ) *
      (69314719 / 100000000 : ℝ) * (141421357 / 100000000 : ℝ) :=
    mul_lt_mul'' hlll_hi hs1 (mul_pos (mul_pos hl_pos hl_pos) hl_pos).le hs_pos.le
  -- the denominator V(2) = 1 - 2 l^2 is positive
  have hV : 0 < 1 - 2 * l ^ 2 := by
    have hsq : l ^ 2 = l * l := by ring
    rw [hsq]
    linarith
  -- numerator P = V (A - L) + B * mean, in expanded monomial form
  have hPexp : 0 < -2 + 3 * l + 2 * s - 4 * (l * s) - 3 * (l * l) + 5 * (l * l * s) -
      2 * (l * l * l * s) := by
    linarith
  have hP : 0 < (1 - 2 * l ^ 2) * (2 * (s - 1) - l) +
      (4 * l * (s - 1) - (s + 1) * l ^ 2) * (2 * l - 1) := by
    have hexp : (1 - 2 * l ^ 2) * (2 * (s - 1) - l) +
        (4 * l * (s - 1) - (s + 1) * l ^ 2) * (2 * l - 1) =
        -2 + 3 * l + 2 * s - 4 * (l * s) - 3 * (l * l) + 5 * (l * l * s) -
          2 * (l * l * l * s) := by
      ring
    rw [hexp]
    exact hPexp
  have hq : (4 * l * (s - 1) - (s + 1) * l ^ 2) / (1 - 2 * l ^ 2) * (1 - 2 * l ^ 2) =
      4 * l * (s - 1) - (s + 1) * l ^ 2 :=
    div_mul_cancel₀ _ hV.ne'
  have hprod : (1 - 2 * l ^ 2) * (2 * (s - 1) - l +
      (4 * l * (s - 1) - (s + 1) * l ^ 2) / (1 - 2 * l ^ 2) * (2 * l - 1)) =
      (1 - 2 * l ^ 2) * (2 * (s - 1) - l) +
        (4 * l * (s - 1) - (s + 1) * l ^ 2) * (2 * l - 1) := by
    linear_combination (2 * l - 1) * hq
  refine not_le.mp (fun hneg => ?_)
  have h1 := mul_le_mul_of_nonneg_left hneg hV.le
  rw [hprod, mul_zero] at h1
  linarith

theorem eta_pos : 0 < eta := by
  have hl0 : (69314718 / 100000000 : ℝ) < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hl1 : Real.log 2 < (69314719 / 100000000 : ℝ) :=
    lt_trans Real.log_two_lt_d9 (by norm_num)
  have hs0 : (141421356 / 100000000 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs1 : Real.sqrt 2 < (141421357 / 100000000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [profile_eta_closed_form]
  exact profile_poly_pos (Real.log 2) (Real.sqrt 2) hl0 hl1 hs0 hs1

/-! ## Theorem 3: Lipschitz bound for the smooth kernel on `[x, 2x]` -/

/-- The two block sums appearing in `smoothKernel` (helper names only). -/
def profile_h (x : ℕ) : ℝ := ∑ n ∈ V282.blk (x : ℝ) 2, (n : ℝ) ^ (-(1 / 2 : ℝ))

def profile_H (x : ℕ) : ℝ := ∑ n ∈ V282.blk (x : ℝ) 2, (1 : ℝ) / n

theorem profile_blk_card (x : ℕ) : ((V282.blk (x : ℝ) 2).card : ℝ) ≤ x := by
  have hsub : V282.blk (x : ℝ) 2 ⊆ Finset.Ico x (2 * x) := by
    intro n hn
    have h := (V282.mem_blk (x : ℝ) 2 n).1 hn
    rw [Finset.mem_Ico]
    refine ⟨?_, ?_⟩
    · exact_mod_cast h.1
    · have h2 : (n : ℝ) < ((2 * x : ℕ) : ℝ) := by
        push_cast
        exact h.2
      exact_mod_cast h2
  have hc : (V282.blk (x : ℝ) 2).card ≤ x := by
    calc (V282.blk (x : ℝ) 2).card ≤ (Finset.Ico x (2 * x)).card := Finset.card_le_card hsub
      _ = x := by rw [Nat.card_Ico]; omega
  exact_mod_cast hc

theorem profile_h_nonneg (x : ℕ) : 0 ≤ profile_h x := by
  unfold profile_h
  exact Finset.sum_nonneg (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem profile_H_nonneg (x : ℕ) : 0 ≤ profile_H x := by
  unfold profile_H
  exact Finset.sum_nonneg (fun n _ => by positivity)

theorem profile_h_le {x : ℕ} (hx : 0 < x) : profile_h x ≤ Real.sqrt x := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hs : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hx0
  unfold profile_h
  calc ∑ n ∈ V282.blk (x : ℝ) 2, (n : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ ∑ _n ∈ V282.blk (x : ℝ) 2, 1 / Real.sqrt (x : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' := (V282.mem_blk (x : ℝ) 2 n).1 hn
        have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hx0 hn'.1
        rw [V282.rpow_neg_half hn0, Real.sqrt_div_self']
        exact one_div_le_one_div_of_le hs (Real.sqrt_le_sqrt hn'.1)
    _ = ((V282.blk (x : ℝ) 2).card : ℝ) * (1 / Real.sqrt (x : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (x : ℝ) * (1 / Real.sqrt (x : ℝ)) :=
        mul_le_mul_of_nonneg_right (profile_blk_card x) (by positivity)
    _ = Real.sqrt x := by
        rw [mul_one_div, div_eq_iff hs.ne']
        exact (Real.mul_self_sqrt hx0.le).symm

theorem profile_H_le {x : ℕ} (hx : 0 < x) : profile_H x ≤ 1 := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  unfold profile_H
  calc ∑ n ∈ V282.blk (x : ℝ) 2, (1 : ℝ) / n
      ≤ ∑ _n ∈ V282.blk (x : ℝ) 2, 1 / (x : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        exact one_div_le_one_div_of_le hx0 ((V282.mem_blk (x : ℝ) 2 n).1 hn).1
    _ = ((V282.blk (x : ℝ) 2).card : ℝ) * (1 / (x : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (x : ℝ) * (1 / (x : ℝ)) :=
        mul_le_mul_of_nonneg_right (profile_blk_card x) (by positivity)
    _ = 1 := mul_one_div_cancel hx0.ne'  -- fallback: `by field_simp`

/-- `smoothKernel` written with the two block sums split off; valid for `0 < u`. -/
theorem profile_smoothKernel_form (x : ℕ) {u : ℝ} (hu : 0 < u) :
    smoothKernel x u = profile_h x * (1 / u) - profile_H x * (1 / Real.sqrt u) -
      V298.b (x : ℝ) 2 * (Real.log u - V298.logMean (x : ℝ) 2) := by
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hss : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
  have e1 : (1 / u) * u = 1 := by rw [one_div, inv_mul_cancel₀ hu.ne']
  have e2 : (1 / Real.sqrt u) * Real.sqrt u = 1 := by
    rw [one_div, inv_mul_cancel₀ hsu.ne']
  have key : (profile_h x - Real.sqrt u * profile_H x) / u =
      profile_h x * (1 / u) - profile_H x * (1 / Real.sqrt u) := by
    rw [div_eq_iff hu.ne']
    linear_combination (-profile_h x) * e1 + (profile_H x * Real.sqrt u) * e2 -
      (profile_H x * (1 / Real.sqrt u)) * hss
  show (profile_h x - Real.sqrt u * profile_H x) / u -
      V298.b (x : ℝ) 2 * (Real.log u - V298.logMean (x : ℝ) 2) = _
  rw [key]

theorem profile_log_sub_le {x u v : ℝ} (hx : 0 < x) (hu : x ≤ u) (hv : x ≤ v) :
    Real.log u - Real.log v ≤ |u - v| / x := by
  have hu0 : 0 < u := lt_of_lt_of_le hx hu
  have hv0 : 0 < v := lt_of_lt_of_le hx hv
  rw [← Real.log_div hu0.ne' hv0.ne']
  calc Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
    _ = (u - v) / v := by rw [sub_div, div_self hv0.ne']
    _ ≤ |u - v| / v := div_le_div_of_nonneg_right (le_abs_self _) hv0.le
    _ ≤ |u - v| / x := div_le_div_of_nonneg_left (abs_nonneg _) hx hv

theorem smoothKernel_difference {x : ℕ} (hx : 256 ≤ x) {u v : ℝ}
    (hu0 : (x : ℝ) ≤ u) (_hu1 : u ≤ 2 * x) (hv0 : (x : ℝ) ≤ v) (_hv1 : v ≤ 2 * x) :
    |smoothKernel x u - smoothKernel x v| ≤
      V298.J0 * |u - v| / ((x : ℝ) * Real.sqrt x) := by
  have hxR : (256 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hs : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hx0
  have hxs : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = x := Real.mul_self_sqrt hx0.le
  have hu : 0 < u := by linarith
  have hv : 0 < v := by linarith
  have ha : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hc : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have haa : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
  have hcc : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv.le
  have hsa : Real.sqrt (x : ℝ) ≤ Real.sqrt u := Real.sqrt_le_sqrt hu0
  have hsc : Real.sqrt (x : ℝ) ≤ Real.sqrt v := Real.sqrt_le_sqrt hv0
  have hq0 : 0 ≤ |u - v| / ((x : ℝ) * Real.sqrt x) :=
    div_nonneg (abs_nonneg _) (mul_pos hx0 hs).le
  -- first piece: `h (1/u - 1/v)`
  have hT1 : |profile_h x * (1 / u - 1 / v)| ≤ |u - v| / ((x : ℝ) * Real.sqrt x) := by
    have hr : |1 / u - 1 / v| ≤ |u - v| / ((x : ℝ) * x) := by
      rw [div_sub_div _ _ hu.ne' hv.ne', abs_div, abs_of_pos (mul_pos hu hv), one_mul,
        mul_one, abs_sub_comm]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hx0 hx0)
        (mul_le_mul hu0 hv0 hx0.le hu.le)
    have hh : |profile_h x| ≤ Real.sqrt x := by
      rw [abs_of_nonneg (profile_h_nonneg x)]
      exact profile_h_le (by omega)
    calc |profile_h x * (1 / u - 1 / v)| = |profile_h x| * |1 / u - 1 / v| := abs_mul _ _
      _ ≤ Real.sqrt x * (|u - v| / ((x : ℝ) * x)) := mul_le_mul hh hr (abs_nonneg _) hs.le
      _ = |u - v| / ((x : ℝ) * Real.sqrt x) := by
        rw [mul_div_assoc', div_eq_div_iff (mul_pos hx0 hx0).ne' (mul_pos hx0 hs).ne']
        linear_combination (|u - v| * (x : ℝ)) * hxs
  -- second piece: `H (1/√u - 1/√v)`
  have hden0 : 0 < Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v) :=
    mul_pos (mul_pos ha hc) (add_pos ha hc)
  have hT2 : |profile_H x * (1 / Real.sqrt u - 1 / Real.sqrt v)| ≤
      |u - v| / ((x : ℝ) * Real.sqrt x) := by
    have hid : 1 / Real.sqrt u - 1 / Real.sqrt v =
        (v - u) / (Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v)) := by
      rw [div_sub_div _ _ ha.ne' hc.ne', div_eq_div_iff (mul_pos ha hc).ne' hden0.ne']
      linear_combination (Real.sqrt u * Real.sqrt v) * hcc -
        (Real.sqrt u * Real.sqrt v) * haa
    have hden : (x : ℝ) * Real.sqrt x ≤
        Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v) := by
      have h1 : (x : ℝ) ≤ Real.sqrt u * Real.sqrt v := by
        calc (x : ℝ) = Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) := hxs.symm
          _ ≤ Real.sqrt u * Real.sqrt v := mul_le_mul hsa hsc hs.le ha.le
      have h2 : Real.sqrt (x : ℝ) ≤ Real.sqrt u + Real.sqrt v := by linarith
      exact mul_le_mul h1 h2 hs.le (mul_pos ha hc).le
    have hr : |1 / Real.sqrt u - 1 / Real.sqrt v| ≤ |u - v| / ((x : ℝ) * Real.sqrt x) := by
      rw [hid, abs_div, abs_of_pos hden0, abs_sub_comm]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hx0 hs) hden
    have hH : |profile_H x| ≤ 1 := by
      rw [abs_of_nonneg (profile_H_nonneg x)]
      exact profile_H_le (by omega)
    calc |profile_H x * (1 / Real.sqrt u - 1 / Real.sqrt v)|
        = |profile_H x| * |1 / Real.sqrt u - 1 / Real.sqrt v| := abs_mul _ _
      _ ≤ 1 * (|u - v| / ((x : ℝ) * Real.sqrt x)) := mul_le_mul hH hr (abs_nonneg _) zero_le_one
      _ = |u - v| / ((x : ℝ) * Real.sqrt x) := one_mul _
  -- third piece: `b (log u - log v)`
  have hlog : |Real.log u - Real.log v| ≤ |u - v| / x := by
    rw [abs_le]
    constructor
    · have h := profile_log_sub_le hx0 hv0 hu0
      rw [abs_sub_comm] at h
      linarith
    · exact profile_log_sub_le hx0 hu0 hv0
  have hb : |V298.b (x : ℝ) 2| ≤ V298.B0 / Real.sqrt x :=
    V298.b_abs_le (w := 2) hxR (Or.inl rfl)
  have hT3 : |V298.b (x : ℝ) 2 * (Real.log u - Real.log v)| ≤
      V298.B0 * (|u - v| / ((x : ℝ) * Real.sqrt x)) := by
    calc |V298.b (x : ℝ) 2 * (Real.log u - Real.log v)|
        = |V298.b (x : ℝ) 2| * |Real.log u - Real.log v| := abs_mul _ _
      _ ≤ V298.B0 / Real.sqrt x * (|u - v| / x) :=
          mul_le_mul hb hlog (abs_nonneg _) (div_nonneg V298.B0_nonneg hs.le)
      _ = V298.B0 * (|u - v| / ((x : ℝ) * Real.sqrt x)) := by ring  -- fallback: field_simp
  -- assemble
  have hsplit : smoothKernel x u - smoothKernel x v =
      profile_h x * (1 / u - 1 / v) - profile_H x * (1 / Real.sqrt u - 1 / Real.sqrt v) -
        V298.b (x : ℝ) 2 * (Real.log u - Real.log v) := by
    rw [profile_smoothKernel_form x hu, profile_smoothKernel_form x hv]
    ring
  have hJ : V298.J0 * |u - v| / ((x : ℝ) * Real.sqrt x) =
      6 * (|u - v| / ((x : ℝ) * Real.sqrt x)) +
        V298.B0 * (|u - v| / ((x : ℝ) * Real.sqrt x)) := by
    unfold V298.J0
    ring
  have a1 := abs_le.mp hT1
  have a2 := abs_le.mp hT2
  have a3 := abs_le.mp hT3
  rw [hsplit, abs_le]
  constructor
  · linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  · linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-! ## Theorem 4: the first entry of each cell is positive -/

theorem profile_zeroExt_eq (x n : ℕ) (hn : n ∈ V282.blk (x : ℝ) 2) :
    ktildeZeroExt x 2 n = V298.ktilde (x : ℝ) 2 n := by
  have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  unfold ktildeZeroExt
  rw [h2, if_pos hn]

theorem entry_positive : ∃ X0 : ℕ, ∀ x m : ℕ, X0 ≤ x → 2 ≤ m →
    (m : ℝ) ≤ Real.sqrt x / 4 →
      eta / (2 * Real.sqrt x) ≤ ktildeZeroExt x 2 (m * (center x m + 1)) := by
  refine ⟨256 + ⌈4 * V298.Continuum.Ckappa 2 / eta⌉₊ + ⌈(V298.J0 / eta) ^ 2⌉₊, ?_⟩
  intro x m hX hm hms
  -- real-valued consequences of `X0 ≤ x`
  have hXsum : (256 : ℝ) + (⌈4 * V298.Continuum.Ckappa 2 / eta⌉₊ : ℝ) +
      (⌈(V298.J0 / eta) ^ 2⌉₊ : ℝ) ≤ x := by exact_mod_cast hX
  have hc1 := Nat.le_ceil (4 * V298.Continuum.Ckappa 2 / eta)
  have hc2 := Nat.le_ceil ((V298.J0 / eta) ^ 2)
  have hc1' : (0 : ℝ) ≤ (⌈4 * V298.Continuum.Ckappa 2 / eta⌉₊ : ℝ) := Nat.cast_nonneg _
  have hc2' : (0 : ℝ) ≤ (⌈(V298.J0 / eta) ^ 2⌉₊ : ℝ) := Nat.cast_nonneg _
  have hxR : (256 : ℝ) ≤ x := by linarith
  have hx256 : 256 ≤ x := by exact_mod_cast hxR
  have hCx : 4 * V298.Continuum.Ckappa 2 / eta ≤ x := by linarith
  have hJx : (V298.J0 / eta) ^ 2 ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hs : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hx0
  have hxs : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = x := Real.mul_self_sqrt hx0.le
  have hs1 : 1 ≤ Real.sqrt (x : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ x by linarith)
  have hsx : Real.sqrt (x : ℝ) ≤ x := by
    calc Real.sqrt (x : ℝ) = Real.sqrt (x : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) := mul_le_mul_of_nonneg_left hs1 hs.le
      _ = x := hxs
  have hmxN : m ≤ x := by
    have : (m : ℝ) ≤ x := by linarith
    exact_mod_cast this
  -- the anchor point `n = x` and the pointwise comparison there
  have hxblk : x ∈ V282.blk (x : ℝ) 2 := (V282.mem_blk _ _ _).2 ⟨le_refl _, by linarith⟩
  have hpe := V298.Continuum.pointwise_error (w := 2) hxR (Or.inl rfl) hxblk
  have hk : V298.Continuum.kappa 2 ((x : ℝ) / (x : ℝ)) = eta :=
    (congrArg (V298.Continuum.kappa 2) (div_self hx0.ne')).trans rfl
  rw [hk] at hpe
  have hpe' := (abs_le.mp hpe).1
  have hzx : V298.ktilde (x : ℝ) 2 x = smoothKernel x x := by
    rw [smoothKernel_eq x x hxblk, profile_zeroExt_eq x x hxblk]
  -- the first point of the cell
  have hm0 : 0 < m := by omega
  have hdm := Nat.div_add_mod (x - 1) m
  have hmod := Nat.mod_lt (x - 1) hm0
  have hfe : m * (center x m + 1) = m * ((x - 1) / m) + m := by
    unfold center
    rw [mul_add, mul_one]
  generalize hF : m * (center x m + 1) = F at hfe ⊢
  generalize hP : m * ((x - 1) / m) = P at hdm hfe
  generalize hR : (x - 1) % m = R at hdm hmod
  have hF1 : x ≤ F := by omega
  have hF2 : F + 1 ≤ x + m := by omega
  have hF3 : F < 2 * x := by omega
  have hF1R : (x : ℝ) ≤ F := by exact_mod_cast hF1
  have hF2R : (F : ℝ) + 1 ≤ x + m := by exact_mod_cast hF2
  have hF3R : (F : ℝ) < 2 * x := by exact_mod_cast hF3
  have hFblk : F ∈ V282.blk (x : ℝ) 2 := (V282.mem_blk _ _ _).2 ⟨hF1R, hF3R⟩
  have hzF : ktildeZeroExt x 2 F = smoothKernel x F := (smoothKernel_eq x F hFblk).symm
  have hdiff := smoothKernel_difference hx256 hF1R (by linarith) (le_refl (x : ℝ))
    (by linarith)
  have hd := (abs_le.mp hdiff).1
  have habs : |(F : ℝ) - x| ≤ m := by
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (F : ℝ) - x)]
    linarith
  -- the two error terms are each at most `eta / (4 √x)`
  have hC4 : 4 * V298.Continuum.Ckappa 2 ≤ eta * x := by
    rw [mul_comm eta]
    exact (div_le_iff₀ eta_pos).mp hCx
  have hE1 : V298.Continuum.Ckappa 2 / ((x : ℝ) * Real.sqrt x) ≤
      eta / (4 * Real.sqrt x) := by
    rw [div_le_iff₀ (mul_pos hx0 hs), div_mul_eq_mul_div,
      le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hs)]
    calc V298.Continuum.Ckappa 2 * (4 * Real.sqrt x)
        = (4 * V298.Continuum.Ckappa 2) * Real.sqrt x := by ring
      _ ≤ (eta * x) * Real.sqrt x := mul_le_mul_of_nonneg_right hC4 hs.le
      _ = eta * ((x : ℝ) * Real.sqrt x) := by ring
  have hsq : V298.J0 / eta ≤ Real.sqrt x := by
    have h := Real.sqrt_le_sqrt hJx
    rwa [Real.sqrt_sq (div_nonneg V298.J0_nonneg eta_pos.le)] at h
  have hJs : V298.J0 ≤ Real.sqrt x * eta := (div_le_iff₀ eta_pos).mp hsq
  have h4d : 4 * |(F : ℝ) - x| ≤ Real.sqrt x := by linarith
  have hE2 : V298.J0 * |(F : ℝ) - x| / ((x : ℝ) * Real.sqrt x) ≤
      eta / (4 * Real.sqrt x) := by
    rw [div_le_iff₀ (mul_pos hx0 hs), div_mul_eq_mul_div,
      le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hs)]
    calc V298.J0 * |(F : ℝ) - x| * (4 * Real.sqrt x)
        = V298.J0 * (4 * |(F : ℝ) - x|) * Real.sqrt x := by ring
      _ ≤ V298.J0 * Real.sqrt x * Real.sqrt x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h4d V298.J0_nonneg) hs.le
      _ = V298.J0 * x := by rw [mul_assoc, hxs]
      _ ≤ (Real.sqrt x * eta) * x := mul_le_mul_of_nonneg_right hJs hx0.le
      _ = eta * ((x : ℝ) * Real.sqrt x) := by ring
  have hk1 : (1 / Real.sqrt (x : ℝ)) * eta = eta / Real.sqrt x := by ring
  have hsplit : eta / Real.sqrt (x : ℝ) =
      eta / (2 * Real.sqrt x) + eta / (4 * Real.sqrt x) + eta / (4 * Real.sqrt x) := by
    ring  -- fallback: `field_simp; ring`
  linarith [hpe', hd, hE1, hE2, hk1, hsplit, hzx, hzF]

end DesertTargetAudit.V304

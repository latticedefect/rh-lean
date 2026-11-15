import V314LogProjection
import V312Triads

/-! Inclusive log-grid prefixes, exact two-boundary telescoping and retained data. -/
noncomputable section
open Finset
open scoped BigOperators
namespace DesertTargetAudit.V314

def logStep (n : ℕ) : ℝ := Real.log (n + 1 : ℕ) - Real.log n
def logSlope (q : ℕ → ℝ) (n : ℕ) : ℝ := (q (n + 1) - q n) / logStep n
def Eperp (x w : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico ⌈x⌉₊ (n + 1), logResidual x w g m
def FlogPerp (x w : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico ⌈x⌉₊ (n + 1), logStep m * Eperp x w g m
def logWeight (x w : ℝ) (n : ℕ) : ℝ :=
  logSlope (V282.kW x w) (n + 1) - logSlope (V282.kW x w) n

theorem logStep_pos {n : ℕ} (hn : 1 ≤ n) : 0 < logStep n := by
  have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlt : (n : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
  exact sub_pos.mpr (Real.log_lt_log hp hlt)

theorem logSlope_mul_step (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    logSlope q n * logStep n = q (n + 1) - q n :=
  div_mul_cancel₀ _ (logStep_pos hn).ne'

theorem first_sbp (a q : ℕ → ℝ) {L n : ℕ} (hn : L ≤ n) :
    ∑ i ∈ Finset.Ico L (n + 1), q i * a i =
      q n * (∑ i ∈ Finset.Ico L (n + 1), a i) -
        ∑ i ∈ Finset.Ico L n, (q (i + 1) - q i) * (∑ j ∈ Finset.Ico L (i + 1), a j) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top (by omega : L ≤ n + 1) (fun i => q i * a i),
      Finset.sum_Ico_succ_top (by omega : L ≤ n + 1) a,
      Finset.sum_Ico_succ_top hn (fun i => (q (i + 1) - q i) *
        (∑ j ∈ Finset.Ico L (i + 1), a j)), ih]
    ring

theorem weighted_prefix_single_sum (a : ℕ → ℝ) {L n : ℕ} (hn : L ≤ n) :
    (∑ i ∈ Finset.Ico L (n + 1), logStep i * (∑ j ∈ Finset.Ico L (i + 1), a j)) =
      ∑ i ∈ Finset.Ico L (n + 1), (Real.log (n + 1 : ℕ) - Real.log i) * a i := by
  have h := first_sbp a (fun i => Real.log i) hn
  have ht : (∑ i ∈ Finset.Ico L (n + 1), logStep i * (∑ j ∈ Finset.Ico L (i + 1), a j)) =
      (∑ i ∈ Finset.Ico L n, logStep i * (∑ j ∈ Finset.Ico L (i + 1), a j)) +
        logStep n * (∑ j ∈ Finset.Ico L (n + 1), a j) :=
    Finset.sum_Ico_succ_top hn _
  rw [ht]
  have hr : (∑ i ∈ Finset.Ico L (n + 1), (Real.log (n + 1 : ℕ) - Real.log i) * a i) =
      Real.log (n + 1 : ℕ) * (∑ i ∈ Finset.Ico L (n + 1), a i) -
        ∑ i ∈ Finset.Ico L (n + 1), Real.log i * a i := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hr, h]
  unfold logStep
  ring

theorem FlogPerp_single_sum (x w : ℝ) (g : ℕ → ℝ) {n : ℕ} (hn : ⌈x⌉₊ ≤ n) :
    FlogPerp x w g n = ∑ m ∈ Finset.Ico ⌈x⌉₊ (n + 1),
      (Real.log (n + 1 : ℕ) - Real.log m) * logResidual x w g m :=
  weighted_prefix_single_sum (logResidual x w g) hn

theorem two_boundary_sbp (a q : ℕ → ℝ) {L B : ℕ} (hL : 1 ≤ L) (hB : L + 2 ≤ B) :
    ∑ n ∈ Finset.Ico L B, q n * a n =
      q (B - 1) * (∑ n ∈ Finset.Ico L B, a n) -
      logSlope q (B - 2) *
        (∑ n ∈ Finset.Ico L (B - 1), logStep n * (∑ m ∈ Finset.Ico L (n + 1), a m)) +
      ∑ n ∈ Finset.Ico L (B - 2), (logSlope q (n + 1) - logSlope q n) *
        (∑ i ∈ Finset.Ico L (n + 1), logStep i * (∑ m ∈ Finset.Ico L (i + 1), a m)) := by
  have h1 := first_sbp a q (L := L) (n := B - 1) (by omega)
  have h2 := first_sbp
    (fun i => logStep i * ∑ m ∈ Finset.Ico L (i + 1), a m)
    (logSlope q) (L := L) (n := B - 2) (by omega)
  have hB1 : B - 1 + 1 = B := by omega
  have hB2 : B - 2 + 1 = B - 1 := by omega
  rw [hB1] at h1
  rw [hB2] at h2
  have hm : (∑ i ∈ Finset.Ico L (B - 1), logSlope q i *
      (logStep i * ∑ m ∈ Finset.Ico L (i + 1), a m)) =
      ∑ i ∈ Finset.Ico L (B - 1), (q (i + 1) - q i) *
        (∑ m ∈ Finset.Ico L (i + 1), a m) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, logSlope_mul_step q (by have := (Finset.mem_Ico.mp hi).1; omega)]
  rw [hm] at h2
  rw [h1, h2]
  ring

theorem logSlope_ktilde (x w : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    logSlope (V298.ktilde x w) n = logSlope (V282.kW x w) n - V298.b x w := by
  have hs := (logStep_pos hn).ne'
  unfold logSlope V298.ktilde V298.ell logStep at *
  field_simp
  ring

theorem logSlope_ktilde_difference (x w : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    logSlope (V298.ktilde x w) (n + 1) - logSlope (V298.ktilde x w) n = logWeight x w n := by
  rw [logSlope_ktilde x w (by omega), logSlope_ktilde x w hn]
  unfold logWeight
  ring

theorem logWeight_eq_det (x w : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    logWeight x w n = V312.logDet3 (V282.kW x w) n (n + 1) (n + 2) /
      (logStep n * logStep (n + 1)) := by
  have h1 := (logStep_pos hn).ne'
  have h2 := (logStep_pos (by omega : 1 ≤ n + 1)).ne'
  unfold logWeight logSlope V312.logDet3
  have he : n + 1 + 1 = n + 2 := by omega
  rw [he]
  unfold logStep at *
  simp only [he] at h2 ⊢
  field_simp
  ring

theorem logWeight_eq_divDiff (x w : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    logWeight x w n = (Real.log (n + 2 : ℕ) - Real.log n) *
      V312.logDivDiff2 (V282.kW x w) n (n + 1) (n + 2) := by
  rw [logWeight_eq_det x w hn]
  have h1 := (logStep_pos hn).ne'
  have h2 := (logStep_pos (by omega : 1 ≤ n + 1)).ne'
  have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlt : (n : ℝ) < (n + 2 : ℕ) := by exact_mod_cast (by omega : n < n + 2)
  have h3 := (sub_pos.mpr (Real.log_lt_log hp hlt)).ne'
  unfold V312.logDivDiff2 V312.logVandermonde3 logStep at *
  have he : n + 1 + 1 = n + 2 := by omega
  rw [he] at h2 ⊢
  field_simp

theorem logDivDiff2_kW_pos {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16) {n1 n2 n3 : ℕ}
    (h1 : n1 ∈ V282.blk x w) (h3 : n3 ∈ V282.blk x w)
    (h12 : n1 < n2) (h23 : n2 < n3) :
    0 < V312.logDivDiff2 (V282.kW x w) n1 n2 n3 := by
  apply div_pos (V312.logDet3_kW_pos hx hw h1 h3 h12 h23)
  apply V312.logVandermonde3_pos_of_lt _ h12 h23
  have hp := V282.pos_of_mem_blk hx h1
  exact_mod_cast hp

theorem logWeight_pos {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16)
    (hcard : 3 ≤ (V282.blk x w).card) {n : ℕ}
    (hn : n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2)) : 0 < logWeight x w n := by
  have hm := Finset.mem_Ico.mp hn
  have hc := V312.card_blk x w
  have hL := Nat.ceil_pos.mpr hx
  have hp : 1 ≤ n := by omega
  have h1 : n ∈ V282.blk x w := (V312.mem_blk_iff x w n).mpr ⟨hm.1, by omega⟩
  have h3 : n + 2 ∈ V282.blk x w := (V312.mem_blk_iff x w _).mpr ⟨by omega, by omega⟩
  rw [logWeight_eq_det x w hp]
  exact div_pos (V312.logDet3_kW_pos hx hw h1 h3 (by omega) (by omega))
    (mul_pos (logStep_pos hp) (logStep_pos (by omega)))


theorem prefix_sentinel {x : ℝ} (w : ℝ) (hx : 0 < x) (g : ℕ → ℝ) :
    Eperp x w g (⌈x⌉₊ - 1) = 0 ∧ FlogPerp x w g (⌈x⌉₊ - 1) = 0 := by
  have hL := Nat.ceil_pos.mpr hx
  have he : ⌈x⌉₊ - 1 + 1 = ⌈x⌉₊ := by omega
  simp [Eperp, FlogPerp, he]

theorem Eperp_right {x w : ℝ} (_hx : 0 < x) (hc : 2 ≤ (V282.blk x w).card)
    (g : ℕ → ℝ) :
    Eperp x w g (⌈w * x⌉₊ - 1) = ∑ n ∈ V282.blk x w, logResidual x w g n := by
  have hb := V312.card_blk x w
  have he : ⌈w * x⌉₊ - 1 + 1 = ⌈w * x⌉₊ := by omega
  simp only [Eperp, he, V282.blk]

theorem FlogPerp_right {x w : ℝ} (_hx : 0 < x) (hc : 2 ≤ (V282.blk x w).card)
    (g : ℕ → ℝ) :
    FlogPerp x w g (⌈w * x⌉₊ - 1) =
      Real.log ⌈w * x⌉₊ * (∑ n ∈ V282.blk x w, logResidual x w g n) -
        ∑ n ∈ V282.blk x w, Real.log n * logResidual x w g n := by
  have hb := V312.card_blk x w
  have he : ⌈w * x⌉₊ - 1 + 1 = ⌈w * x⌉₊ := by omega
  rw [FlogPerp_single_sum x w g (by omega), he]
  simp only [V282.blk, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem FlogPerp_right_prev {x w : ℝ} (_hx : 0 < x) (hc : 2 ≤ (V282.blk x w).card)
    (g : ℕ → ℝ) :
    FlogPerp x w g (⌈w * x⌉₊ - 2) =
      Real.log (⌈w * x⌉₊ - 1 : ℕ) * (∑ n ∈ V282.blk x w, logResidual x w g n) -
        ∑ n ∈ V282.blk x w, Real.log n * logResidual x w g n := by
  have hb := V312.card_blk x w
  have he1 : ⌈w * x⌉₊ - 1 + 1 = ⌈w * x⌉₊ := by omega
  have he2 : ⌈w * x⌉₊ - 2 + 1 = ⌈w * x⌉₊ - 1 := by omega
  rw [FlogPerp_single_sum x w g (by omega), he2]
  have he : (∑ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 1),
        (Real.log (⌈w * x⌉₊ - 1 : ℕ) - Real.log n) * logResidual x w g n) =
      ∑ n ∈ V282.blk x w,
        (Real.log (⌈w * x⌉₊ - 1 : ℕ) - Real.log n) * logResidual x w g n := by
    unfold V282.blk
    rw [← he1, Finset.sum_Ico_succ_top (by omega : ⌈x⌉₊ ≤ ⌈w * x⌉₊ - 1)]
    simp
  rw [he]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem bridge_right_zeros {x w : ℝ} (hx : 0 < x) (hc : 2 ≤ (V282.blk x w).card)
    (g : ℕ → ℝ) :
    Eperp x w g (⌈w * x⌉₊ - 1) = 0 ∧ FlogPerp x w g (⌈w * x⌉₊ - 2) = 0 ∧
      FlogPerp x w g (⌈w * x⌉₊ - 1) = 0 := by
  rw [Eperp_right hx hc, FlogPerp_right_prev hx hc, FlogPerp_right hx hc,
    residual_sum_zero, residual_log_moment]
  simp

theorem Dtilde_eq_logWeight_bridge {x : ℝ} (w : ℝ) (hx : 0 < x) (g : ℕ → ℝ) :
    V298.Dtilde x w g = ∑ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2),
      logWeight x w n * FlogPerp x w g n := by
  by_cases hc : (V282.blk x w).card ≤ 2
  · rw [Dtilde_zero_of_card_le_two hx hc, interior_empty_of_card_le_two hc, Finset.sum_empty]
  · have hcard : 2 ≤ (V282.blk x w).card := by omega
    have hb := V312.card_blk x w
    have hL := Nat.ceil_pos.mpr hx
    have he2 : ⌈w * x⌉₊ - 2 + 1 = ⌈w * x⌉₊ - 1 := by omega
    have hz := (bridge_right_zeros hx hcard g).2.1
    unfold FlogPerp Eperp at hz
    rw [he2] at hz
    have he := two_boundary_sbp (logResidual x w g) (V282.kW x w)
      (L := ⌈x⌉₊) (B := ⌈w * x⌉₊) (by omega) (by omega)
    have h0 := residual_sum_zero x w g
    change (∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈w * x⌉₊, logResidual x w g n) = 0 at h0
    rw [h0, hz, mul_zero, mul_zero, sub_zero, zero_add] at he
    rw [Dtilde_eq_kW_residual w hx g]
    exact he

theorem Dtilde_f_eq_vonMangoldt_bridge {x : ℝ} (w : ℝ) (hx : 0 < x) :
    V298.Dtilde x w V282.f = V298.Dtilde x w ArithmeticFunction.vonMangoldt ∧
      V298.Dtilde x w ArithmeticFunction.vonMangoldt =
        ∑ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2),
          logWeight x w n * FlogPerp x w ArithmeticFunction.vonMangoldt n :=
  ⟨V298.Dtilde_f_eq_vonMangoldt w hx,
    Dtilde_eq_logWeight_bridge w hx ArithmeticFunction.vonMangoldt⟩

theorem Dtilde_f_eq_bridge {x : ℝ} (w : ℝ) (hx : 0 < x) :
    V298.Dtilde x w V282.f = ∑ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2),
      logWeight x w n * FlogPerp x w V282.f n := Dtilde_eq_logWeight_bridge w hx V282.f

theorem f_fit_shift {x w : ℝ} (hne : (V282.blk x w).Nonempty) :
    fitSlope x w V282.f = fitSlope x w ArithmeticFunction.vonMangoldt ∧
      fitIntercept x w V282.f = fitIntercept x w ArithmeticFunction.vonMangoldt - 1 ∧
      logResidual x w V282.f = logResidual x w ArithmeticFunction.vonMangoldt ∧
      FlogPerp x w V282.f = FlogPerp x w ArithmeticFunction.vonMangoldt := by
  have hr : logResidual x w V282.f = logResidual x w ArithmeticFunction.vonMangoldt :=
    residual_sub_const hne ArithmeticFunction.vonMangoldt 1
  refine ⟨fitSlope_sub_const x w 1 ArithmeticFunction.vonMangoldt,
    fitIntercept_sub_const hne ArithmeticFunction.vonMangoldt 1, hr, ?_⟩
  funext n
  simp only [FlogPerp, Eperp, hr]

theorem short_prefixes_zero {x w : ℝ} (hx : 0 < x)
    (hc : (V282.blk x w).card ≤ 2) (g : ℕ → ℝ) {n : ℕ} (hn : n < ⌈w * x⌉₊) :
    Eperp x w g n = 0 ∧ FlogPerp x w g n = 0 := by
  have hE : ∀ j < ⌈w * x⌉₊, Eperp x w g j = 0 := by
    intro j hj
    apply Finset.sum_eq_zero
    intro i hi
    apply residual_zero_of_card_le_two hx hc g
    have hm := Finset.mem_Ico.mp hi
    exact (V312.mem_blk_iff x w i).mpr ⟨hm.1, by omega⟩
  refine ⟨hE n hn, ?_⟩
  apply Finset.sum_eq_zero
  intro i hi
  have hm := Finset.mem_Ico.mp hi
  rw [hE i (by omega), mul_zero]

theorem Eperp_difference (x w : ℝ) (g : ℕ → ℝ) {n : ℕ}
    (hLn : ⌈x⌉₊ ≤ n) (hn : 1 ≤ n) :
    Eperp x w g n - Eperp x w g (n - 1) = logResidual x w g n := by
  have he : n - 1 + 1 = n := by omega
  unfold Eperp
  rw [he, Finset.sum_Ico_succ_top hLn]
  ring

theorem FlogPerp_difference (x w : ℝ) (g : ℕ → ℝ) {n : ℕ}
    (hLn : ⌈x⌉₊ ≤ n) (hn : 1 ≤ n) :
    FlogPerp x w g n - FlogPerp x w g (n - 1) = logStep n * Eperp x w g n := by
  have he : n - 1 + 1 = n := by omega
  unfold FlogPerp
  rw [he, Finset.sum_Ico_succ_top hLn]
  ring

theorem residual_from_bridge_left {x : ℝ} (w : ℝ) (hx : 0 < x) (g : ℕ → ℝ) :
    logResidual x w g ⌈x⌉₊ = FlogPerp x w g ⌈x⌉₊ / logStep ⌈x⌉₊ := by
  have hp := Nat.ceil_pos.mpr hx
  have hs := (logStep_pos (n := ⌈x⌉₊) (by omega)).ne'
  simp only [FlogPerp, Eperp, Nat.Ico_succ_singleton, Finset.sum_singleton]
  exact (mul_div_cancel_left₀ _ hs).symm

theorem residual_from_bridge {x : ℝ} (w : ℝ) (hx : 0 < x) (g : ℕ → ℝ) {n : ℕ}
    (hn : ⌈x⌉₊ < n) :
    logResidual x w g n =
      (FlogPerp x w g n - FlogPerp x w g (n - 1)) / logStep n -
      (FlogPerp x w g (n - 1) - FlogPerp x w g (n - 2)) / logStep (n - 1) := by
  have hL := Nat.ceil_pos.mpr hx
  have he : n - 1 - 1 = n - 2 := by omega
  rw [FlogPerp_difference x w g (by omega) (by omega)]
  rw [← he, FlogPerp_difference x w g (by omega) (by omega)]
  rw [mul_div_cancel_left₀ _ (logStep_pos (by omega : 1 ≤ n)).ne',
    mul_div_cancel_left₀ _ (logStep_pos (by omega : 1 ≤ n - 1)).ne']
  exact (Eperp_difference x w g (by omega) (by omega)).symm


theorem bridge_eq_of_interior_eq {x w : ℝ} (hx : 0 < x)
    (hc : 2 ≤ (V282.blk x w).card) (g h : ℕ → ℝ)
    (hf : ∀ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2), FlogPerp x w g n = FlogPerp x w h n)
    {n : ℕ} (hn : n ∈ Finset.Ico (⌈x⌉₊ - 1) ⌈w * x⌉₊) :
    FlogPerp x w g n = FlogPerp x w h n := by
  have hm := Finset.mem_Ico.mp hn
  by_cases hL : n < ⌈x⌉₊
  · have he : n = ⌈x⌉₊ - 1 := by omega
    rw [he, (prefix_sentinel w hx g).2, (prefix_sentinel w hx h).2]
  by_cases hB : n < ⌈w * x⌉₊ - 2
  · exact hf n (Finset.mem_Ico.mpr ⟨by omega, hB⟩)
  have hg := (bridge_right_zeros hx hc g).2
  have hh := (bridge_right_zeros hx hc h).2
  rcases (show n = ⌈w * x⌉₊ - 2 ∨ n = ⌈w * x⌉₊ - 1 by omega) with rfl | rfl
  · rw [hg.1, hh.1]
  · rw [hg.2, hh.2]

theorem retained_bridge_injective {x w : ℝ} (hx : 0 < x)
    (hc : 2 ≤ (V282.blk x w).card) (g h : ℕ → ℝ)
    (hα : fitIntercept x w g = fitIntercept x w h)
    (hβ : fitSlope x w g = fitSlope x w h)
    (hf : ∀ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2), FlogPerp x w g n = FlogPerp x w h n) :
    ∀ n ∈ V282.blk x w, g n = h n := by
  intro n hn
  have hm := (V312.mem_blk_iff x w n).mp hn
  have hL := Nat.ceil_pos.mpr hx
  have he : ∀ {n : ℕ}, n ∈ Finset.Ico (⌈x⌉₊ - 1) ⌈w * x⌉₊ →
      FlogPerp x w g n = FlogPerp x w h n :=
    by
      intro j hj
      exact bridge_eq_of_interior_eq hx hc g h hf hj
  have hr : logResidual x w g n = logResidual x w h n := by
    by_cases hnL : n = ⌈x⌉₊
    · rw [hnL, residual_from_bridge_left w hx g, residual_from_bridge_left w hx h]
      rw [he (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
    · have hlt : ⌈x⌉₊ < n := by omega
      rw [residual_from_bridge w hx g hlt, residual_from_bridge w hx h hlt]
      rw [he (n := n) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
        he (n := n - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
        he (n := n - 2) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
  calc
    g n = fitIntercept x w g + fitSlope x w g * Real.log n + logResidual x w g n := reconstruct x w g n
    _ = fitIntercept x w h + fitSlope x w h * Real.log n + logResidual x w h n := by rw [hα, hβ, hr]
    _ = h n := (reconstruct x w h n).symm

theorem retained_weighted_components_injective {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16)
    (hc : 3 ≤ (V282.blk x w).card) (g h : ℕ → ℝ)
    (hα : fitIntercept x w g = fitIntercept x w h)
    (hβ : fitSlope x w g = fitSlope x w h)
    (hf : ∀ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2),
      logWeight x w n * FlogPerp x w g n = logWeight x w n * FlogPerp x w h n) :
    ∀ n ∈ V282.blk x w, g n = h n := by
  apply retained_bridge_injective hx (by omega) g h hα hβ
  intro n hn
  exact mul_left_cancel₀ (logWeight_pos hx hw hc hn).ne' (hf n hn)

theorem centered_product_sum (x w : ℝ) (g : ℕ → ℝ) :
    (∑ n ∈ V282.blk x w, V298.ell x w n * g n) =
      (∑ n ∈ V282.blk x w, Real.log n * g n) -
        V298.logMean x w * ∑ n ∈ V282.blk x w, g n := by
  simp only [V298.ell, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem variance_eq_log_square_sum (x w : ℝ) :
    V298.variance x w = (∑ n ∈ V282.blk x w, (Real.log n)^2) -
      V298.logMean x w * ∑ n ∈ V282.blk x w, Real.log n := by
  rw [← V298.ell_log_moment, centered_product_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem logGramDet_eq (x w : ℝ) :
    V312.logGramDet x w =
      ((V282.blk x w).card : ℝ) * (∑ n ∈ V282.blk x w, (Real.log n)^2) -
        (∑ n ∈ V282.blk x w, Real.log n)^2 := by
  have hμ := card_mul_sampleMean x w (fun n => Real.log n)
  change ((V282.blk x w).card : ℝ) * V298.logMean x w = _ at hμ
  unfold V312.logGramDet
  rw [variance_eq_log_square_sum, mul_sub, ← mul_assoc, hμ]
  ring

theorem logGramDet_pos {x w : ℝ} (hx : 0 < x) (hc : 2 ≤ (V282.blk x w).card) :
    0 < V312.logGramDet x w := by
  apply mul_pos _ (V312.variance_pos_of_two_le_card hx hc)
  exact_mod_cast (by omega : 0 < (V282.blk x w).card)

theorem fitSlope_gram {x w : ℝ} (hx : 0 < x) (hc : 2 ≤ (V282.blk x w).card) (g : ℕ → ℝ) :
    fitSlope x w g =
      (((V282.blk x w).card : ℝ) * (∑ n ∈ V282.blk x w, Real.log n * g n) -
        (∑ n ∈ V282.blk x w, Real.log n) * (∑ n ∈ V282.blk x w, g n)) /
        V312.logGramDet x w := by
  apply (eq_div_iff (logGramDet_pos hx hc).ne').mpr
  have hμ := card_mul_sampleMean x w (fun n => Real.log n)
  change ((V282.blk x w).card : ℝ) * V298.logMean x w = _ at hμ
  calc
    _ = ((V282.blk x w).card : ℝ) * (fitSlope x w g * V298.variance x w) := by
      unfold V312.logGramDet
      ring
    _ = _ := by
      rw [fitSlope_mul_variance, centered_product_sum, mul_sub, ← mul_assoc, hμ]

theorem fitIntercept_gram {x w : ℝ} (hx : 0 < x) (hc : 2 ≤ (V282.blk x w).card) (g : ℕ → ℝ) :
    fitIntercept x w g =
      ((∑ n ∈ V282.blk x w, (Real.log n)^2) * (∑ n ∈ V282.blk x w, g n) -
        (∑ n ∈ V282.blk x w, Real.log n) * (∑ n ∈ V282.blk x w, Real.log n * g n)) /
        V312.logGramDet x w := by
  apply (eq_div_iff (logGramDet_pos hx hc).ne').mpr
  have hμ := card_mul_sampleMean x w (fun n => Real.log n)
  change ((V282.blk x w).card : ℝ) * V298.logMean x w = _ at hμ
  have hβ := fitSlope_mul_variance x w g
  rw [centered_product_sum] at hβ
  have hA := card_mul_sampleMean x w g
  have hQ := variance_eq_log_square_sum x w
  unfold fitIntercept V312.logGramDet
  calc
    _ = V298.variance x w * (((V282.blk x w).card : ℝ) * sampleMean x w g) -
        (((V282.blk x w).card : ℝ) * V298.logMean x w) * (fitSlope x w g * V298.variance x w) := by ring
    _ = _ := by rw [hA, hμ, hβ, hQ]; ring


theorem weighted_prefix_right_prev (a : ℕ → ℝ) {L B : ℕ} (hB : L + 2 ≤ B) :
    (∑ n ∈ Finset.Ico L (B - 1), logStep n * (∑ m ∈ Finset.Ico L (n + 1), a m)) =
      Real.log (B - 1 : ℕ) * (∑ n ∈ Finset.Ico L B, a n) -
        ∑ n ∈ Finset.Ico L B, Real.log n * a n := by
  have he1 : B - 1 + 1 = B := by omega
  have he2 : B - 2 + 1 = B - 1 := by omega
  have hs := weighted_prefix_single_sum a (L := L) (n := B - 2) (by omega)
  rw [he2] at hs
  rw [hs]
  have he : (∑ n ∈ Finset.Ico L (B - 1), (Real.log (B - 1 : ℕ) - Real.log n) * a n) =
      ∑ n ∈ Finset.Ico L B, (Real.log (B - 1 : ℕ) - Real.log n) * a n := by
    rw [← he1, Finset.sum_Ico_succ_top (by omega : L ≤ B - 1)]
    simp
  rw [he]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem boundary_moments_iff (a : ℕ → ℝ) {L B : ℕ} (hB : L + 2 ≤ B) :
    ((∑ n ∈ Finset.Ico L B, a n) = 0 ∧
      (∑ n ∈ Finset.Ico L (B - 1), logStep n * (∑ m ∈ Finset.Ico L (n + 1), a m)) = 0) ↔
    ((∑ n ∈ Finset.Ico L B, a n) = 0 ∧ (∑ n ∈ Finset.Ico L B, Real.log n * a n) = 0) := by
  rw [weighted_prefix_right_prev a hB]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rw [h.1, mul_zero, zero_sub] at h
    exact neg_eq_zero.mp h.2
  · intro h
    rw [h.1, h.2]
    simp

theorem fit_boundary_iff {x w : ℝ} (hx : 0 < x) (hc : 2 ≤ (V282.blk x w).card)
    (g : ℕ → ℝ) (α β : ℝ) :
    ((∑ n ∈ V282.blk x w, (g n - α - β * Real.log n)) = 0 ∧
      (∑ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 1), logStep n *
        (∑ m ∈ Finset.Ico ⌈x⌉₊ (n + 1), (g m - α - β * Real.log m))) = 0) ↔
      α = fitIntercept x w g ∧ β = fitSlope x w g := by
  have hb := V312.card_blk x w
  rw [show V282.blk x w = Finset.Ico ⌈x⌉₊ ⌈w * x⌉₊ from rfl,
    boundary_moments_iff _ (by omega)]
  constructor
  · rintro ⟨h0, h1⟩
    exact fit_unique hx hc g α β h0 h1
  · rintro ⟨rfl, rfl⟩
    simp_rw [← logResidual_eq]
    exact ⟨residual_sum_zero x w g, residual_log_moment x w g⟩

theorem interior_card (x w : ℝ) :
    (Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2)).card = (V282.blk x w).card - 2 := by
  rw [Nat.card_Ico, V312.card_blk]
  omega

theorem interior_nonempty_of_three_le_card {x w : ℝ} (hc : 3 ≤ (V282.blk x w).card) :
    (Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2)).Nonempty := by
  apply Finset.card_pos.mp
  rw [interior_card]
  omega


/-- The four scalar entries of the displayed Gram inverse product. -/
theorem gram_inverse_entries {x w : ℝ} (hx : 0 < x) (hc : 2 ≤ (V282.blk x w).card) :
    let N : ℝ := (V282.blk x w).card
    let U : ℝ := ∑ n ∈ V282.blk x w, Real.log n
    let Q : ℝ := ∑ n ∈ V282.blk x w, (Real.log n)^2
    let Δ : ℝ := V312.logGramDet x w
    N * (Q / Δ) + U * (-U / Δ) = 1 ∧
    N * (-U / Δ) + U * (N / Δ) = 0 ∧
    U * (Q / Δ) + Q * (-U / Δ) = 0 ∧
    U * (-U / Δ) + Q * (N / Δ) = 1 := by
  have hΔ := (logGramDet_pos hx hc).ne'
  have hdet := logGramDet_eq x w
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> nlinarith

end DesertTargetAudit.V314

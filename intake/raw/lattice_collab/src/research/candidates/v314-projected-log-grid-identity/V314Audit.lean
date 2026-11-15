import V314LogSBP

noncomputable section

open Finset

open scoped BigOperators

namespace DesertTargetAudit.V314

example : ∀ (_x _w : ℝ) (_g : ℕ → ℝ),
    ℝ := @DesertTargetAudit.V314.sampleMean

#print DesertTargetAudit.V314.sampleMean

example : ∀ (_x _w : ℝ) (_g : ℕ → ℝ),
    ℝ := @DesertTargetAudit.V314.fitSlope

#print DesertTargetAudit.V314.fitSlope

example : ∀ (_x _w : ℝ) (_g : ℕ → ℝ),
    ℝ := @DesertTargetAudit.V314.fitIntercept

#print DesertTargetAudit.V314.fitIntercept

example : ∀ (_x _w : ℝ) (_g : ℕ → ℝ) (_n : ℕ),
    ℝ := @DesertTargetAudit.V314.logResidual

#print DesertTargetAudit.V314.logResidual

example : ∀ (x w : ℝ) (g : ℕ → ℝ) (n : ℕ),
    logResidual x w g n = g n - fitIntercept x w g - fitSlope x w g * Real.log n := @DesertTargetAudit.V314.logResidual_eq

#check DesertTargetAudit.V314.logResidual_eq

example : ∀ (x w : ℝ) (g : ℕ → ℝ) (n : ℕ),
    g n = fitIntercept x w g + fitSlope x w g * Real.log n + logResidual x w g n := @DesertTargetAudit.V314.reconstruct

#check DesertTargetAudit.V314.reconstruct

example : ∀ (x w : ℝ) (g : ℕ → ℝ),
    ((V282.blk x w).card : ℝ) * sampleMean x w g = ∑ n ∈ V282.blk x w, g n := @DesertTargetAudit.V314.card_mul_sampleMean

#check DesertTargetAudit.V314.card_mul_sampleMean

example : ∀ {x w : ℝ} (_hv : V298.variance x w = 0)
    {n : ℕ} (_hn : n ∈ V282.blk x w),
    V298.ell x w n = 0 := @DesertTargetAudit.V314.ell_eq_zero_of_variance_eq_zero

#check DesertTargetAudit.V314.ell_eq_zero_of_variance_eq_zero

example : ∀ (x w : ℝ) (g : ℕ → ℝ),
    fitSlope x w g * V298.variance x w = ∑ n ∈ V282.blk x w, V298.ell x w n * g n := @DesertTargetAudit.V314.fitSlope_mul_variance

#check DesertTargetAudit.V314.fitSlope_mul_variance

example : ∀ (x w : ℝ) (g : ℕ → ℝ),
    ∑ n ∈ V282.blk x w, logResidual x w g n = 0 := @DesertTargetAudit.V314.residual_sum_zero

#check DesertTargetAudit.V314.residual_sum_zero

example : ∀ (x w : ℝ) (g : ℕ → ℝ),
    ∑ n ∈ V282.blk x w, V298.ell x w n * logResidual x w g n = 0 := @DesertTargetAudit.V314.residual_ell_moment

#check DesertTargetAudit.V314.residual_ell_moment

example : ∀ (x w : ℝ) (g : ℕ → ℝ),
    ∑ n ∈ V282.blk x w, Real.log n * logResidual x w g n = 0 := @DesertTargetAudit.V314.residual_log_moment

#check DesertTargetAudit.V314.residual_log_moment

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x) (g : ℕ → ℝ),
    V298.Dtilde x w g = V298.Dtilde x w (logResidual x w g) := @DesertTargetAudit.V314.Dtilde_residual

#check DesertTargetAudit.V314.Dtilde_residual

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x) (g : ℕ → ℝ),
    V298.Dtilde x w g = ∑ n ∈ V282.blk x w, V282.kW x w n * logResidual x w g n := @DesertTargetAudit.V314.Dtilde_eq_kW_residual

#check DesertTargetAudit.V314.Dtilde_eq_kW_residual

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hcard : 2 ≤ (V282.blk x w).card)
    (g : ℕ → ℝ) (α β : ℝ)
    (_h0 : ∑ n ∈ V282.blk x w, (g n - α - β * Real.log n) = 0)
    (_h1 : ∑ n ∈ V282.blk x w, Real.log n * (g n - α - β * Real.log n) = 0),
    α = fitIntercept x w g ∧ β = fitSlope x w g := @DesertTargetAudit.V314.fit_unique

#check DesertTargetAudit.V314.fit_unique

example : ∀ (x w : ℝ) (g : ℕ → ℝ) (i : ℕ),
    fitIntercept x w g + fitSlope x w g * Real.log i =
      ∑ j ∈ V282.blk x w,
        (1 / ((V282.blk x w).card : ℝ) + V298.ell x w i * V298.ell x w j / V298.variance x w) * g j := @DesertTargetAudit.V314.projection_entries

#check DesertTargetAudit.V314.projection_entries

example : ∀ (x w : ℝ) (g : ℕ → ℝ) (i : ℕ),
    logResidual x w g i = g i - ∑ j ∈ V282.blk x w,
      (1 / ((V282.blk x w).card : ℝ) + V298.ell x w i * V298.ell x w j / V298.variance x w) * g j := @DesertTargetAudit.V314.residual_entries

#check DesertTargetAudit.V314.residual_entries

example : ∀ {x w : ℝ} (_hc : (V282.blk x w).card = 0) (g : ℕ → ℝ),
    V298.logMean x w = 0 ∧ V298.variance x w = 0 ∧ sampleMean x w g = 0 ∧
      fitSlope x w g = 0 ∧ fitIntercept x w g = 0 ∧ logResidual x w g = g := @DesertTargetAudit.V314.empty_fit

#check DesertTargetAudit.V314.empty_fit

example : ∀ {x w : ℝ} (_hc : (V282.blk x w).card = 0)
    (g : ℕ → ℝ) (α β : ℝ),
    (∑ n ∈ V282.blk x w, (g n - α - β * Real.log n)) = 0 ∧
      (∑ n ∈ V282.blk x w, Real.log n * (g n - α - β * Real.log n)) = 0 := @DesertTargetAudit.V314.empty_moments

#check DesertTargetAudit.V314.empty_moments

example : ∀ {x w : ℝ} (_hc : (V282.blk x w).card = 1),
    V282.blk x w = {⌈x⌉₊} := @DesertTargetAudit.V314.blk_singleton

#check DesertTargetAudit.V314.blk_singleton

example : ∀ {x w : ℝ} (_hc : (V282.blk x w).card = 1) (g : ℕ → ℝ),
    V298.logMean x w = Real.log ⌈x⌉₊ ∧ V298.variance x w = 0 ∧
      sampleMean x w g = g ⌈x⌉₊ ∧ fitSlope x w g = 0 ∧
      fitIntercept x w g = g ⌈x⌉₊ ∧ logResidual x w g ⌈x⌉₊ = 0 := @DesertTargetAudit.V314.singleton_fit

#check DesertTargetAudit.V314.singleton_fit

example : ∀ {x w : ℝ} (_hc : (V282.blk x w).card = 1)
    (g : ℕ → ℝ) (α β : ℝ),
    ((∑ n ∈ V282.blk x w, (g n - α - β * Real.log n)) = 0 ∧
      (∑ n ∈ V282.blk x w, Real.log n * (g n - α - β * Real.log n)) = 0) ↔
      α + β * Real.log ⌈x⌉₊ = g ⌈x⌉₊ := @DesertTargetAudit.V314.singleton_moments_iff

#check DesertTargetAudit.V314.singleton_moments_iff

example : ∀ {x w : ℝ} (_hx : 0 < x)
    (_hc : (V282.blk x w).card ≤ 2) (g : ℕ → ℝ) {n : ℕ} (_hn : n ∈ V282.blk x w),
    logResidual x w g n = 0 := @DesertTargetAudit.V314.residual_zero_of_card_le_two

#check DesertTargetAudit.V314.residual_zero_of_card_le_two

example : ∀ {x w : ℝ} (_hx : 0 < x)
    (_hc : (V282.blk x w).card ≤ 2) (g : ℕ → ℝ),
    V298.Dtilde x w g = 0 := @DesertTargetAudit.V314.Dtilde_zero_of_card_le_two

#check DesertTargetAudit.V314.Dtilde_zero_of_card_le_two

example : ∀ {x w : ℝ} (_hc : (V282.blk x w).card ≤ 2),
    Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2) = ∅ := @DesertTargetAudit.V314.interior_empty_of_card_le_two

#check DesertTargetAudit.V314.interior_empty_of_card_le_two

example : ∀ (x w c : ℝ) (g : ℕ → ℝ),
    fitSlope x w (fun n => g n - c) = fitSlope x w g := @DesertTargetAudit.V314.fitSlope_sub_const

#check DesertTargetAudit.V314.fitSlope_sub_const

example : ∀ {x w : ℝ} (_hne : (V282.blk x w).Nonempty)
    (g : ℕ → ℝ) (c : ℝ),
    sampleMean x w (fun n => g n - c) = sampleMean x w g - c := @DesertTargetAudit.V314.sampleMean_sub_const

#check DesertTargetAudit.V314.sampleMean_sub_const

example : ∀ {x w : ℝ} (_hne : (V282.blk x w).Nonempty)
    (g : ℕ → ℝ) (c : ℝ),
    fitIntercept x w (fun n => g n - c) = fitIntercept x w g - c := @DesertTargetAudit.V314.fitIntercept_sub_const

#check DesertTargetAudit.V314.fitIntercept_sub_const

example : ∀ {x w : ℝ} (_hne : (V282.blk x w).Nonempty)
    (g : ℕ → ℝ) (c : ℝ),
    logResidual x w (fun n => g n - c) = logResidual x w g := @DesertTargetAudit.V314.residual_sub_const

#check DesertTargetAudit.V314.residual_sub_const

example : ∀ (_n : ℕ),
    ℝ := @DesertTargetAudit.V314.logStep

#print DesertTargetAudit.V314.logStep

example : ∀ (_q : ℕ → ℝ) (_n : ℕ),
    ℝ := @DesertTargetAudit.V314.logSlope

#print DesertTargetAudit.V314.logSlope

example : ∀ (_x _w : ℝ) (_g : ℕ → ℝ) (_n : ℕ),
    ℝ := @DesertTargetAudit.V314.Eperp

#print DesertTargetAudit.V314.Eperp

example : ∀ (_x _w : ℝ) (_g : ℕ → ℝ) (_n : ℕ),
    ℝ := @DesertTargetAudit.V314.FlogPerp

#print DesertTargetAudit.V314.FlogPerp

example : ∀ (_x _w : ℝ) (_n : ℕ),
    ℝ := @DesertTargetAudit.V314.logWeight

#print DesertTargetAudit.V314.logWeight

example : ∀ {n : ℕ} (_hn : 1 ≤ n),
    0 < logStep n := @DesertTargetAudit.V314.logStep_pos

#check DesertTargetAudit.V314.logStep_pos

example : ∀ (q : ℕ → ℝ) {n : ℕ} (_hn : 1 ≤ n),
    logSlope q n * logStep n = q (n + 1) - q n := @DesertTargetAudit.V314.logSlope_mul_step

#check DesertTargetAudit.V314.logSlope_mul_step

example : ∀ (a q : ℕ → ℝ) {L n : ℕ} (_hn : L ≤ n),
    ∑ i ∈ Finset.Ico L (n + 1), q i * a i =
      q n * (∑ i ∈ Finset.Ico L (n + 1), a i) -
        ∑ i ∈ Finset.Ico L n, (q (i + 1) - q i) * (∑ j ∈ Finset.Ico L (i + 1), a j) := @DesertTargetAudit.V314.first_sbp

#check DesertTargetAudit.V314.first_sbp

example : ∀ (a : ℕ → ℝ) {L n : ℕ} (_hn : L ≤ n),
    (∑ i ∈ Finset.Ico L (n + 1), logStep i * (∑ j ∈ Finset.Ico L (i + 1), a j)) =
      ∑ i ∈ Finset.Ico L (n + 1), (Real.log (n + 1 : ℕ) - Real.log i) * a i := @DesertTargetAudit.V314.weighted_prefix_single_sum

#check DesertTargetAudit.V314.weighted_prefix_single_sum

example : ∀ (x w : ℝ) (g : ℕ → ℝ) {n : ℕ} (_hn : ⌈x⌉₊ ≤ n),
    FlogPerp x w g n = ∑ m ∈ Finset.Ico ⌈x⌉₊ (n + 1),
      (Real.log (n + 1 : ℕ) - Real.log m) * logResidual x w g m := @DesertTargetAudit.V314.FlogPerp_single_sum

#check DesertTargetAudit.V314.FlogPerp_single_sum

example : ∀ (a q : ℕ → ℝ) {L B : ℕ} (_hL : 1 ≤ L) (_hB : L + 2 ≤ B),
    ∑ n ∈ Finset.Ico L B, q n * a n =
      q (B - 1) * (∑ n ∈ Finset.Ico L B, a n) -
      logSlope q (B - 2) *
        (∑ n ∈ Finset.Ico L (B - 1), logStep n * (∑ m ∈ Finset.Ico L (n + 1), a m)) +
      ∑ n ∈ Finset.Ico L (B - 2), (logSlope q (n + 1) - logSlope q n) *
        (∑ i ∈ Finset.Ico L (n + 1), logStep i * (∑ m ∈ Finset.Ico L (i + 1), a m)) := @DesertTargetAudit.V314.two_boundary_sbp

#check DesertTargetAudit.V314.two_boundary_sbp

example : ∀ (x w : ℝ) {n : ℕ} (_hn : 1 ≤ n),
    logSlope (V298.ktilde x w) n = logSlope (V282.kW x w) n - V298.b x w := @DesertTargetAudit.V314.logSlope_ktilde

#check DesertTargetAudit.V314.logSlope_ktilde

example : ∀ (x w : ℝ) {n : ℕ} (_hn : 1 ≤ n),
    logSlope (V298.ktilde x w) (n + 1) - logSlope (V298.ktilde x w) n = logWeight x w n := @DesertTargetAudit.V314.logSlope_ktilde_difference

#check DesertTargetAudit.V314.logSlope_ktilde_difference

example : ∀ (x w : ℝ) {n : ℕ} (_hn : 1 ≤ n),
    logWeight x w n = V312.logDet3 (V282.kW x w) n (n + 1) (n + 2) /
      (logStep n * logStep (n + 1)) := @DesertTargetAudit.V314.logWeight_eq_det

#check DesertTargetAudit.V314.logWeight_eq_det

example : ∀ (x w : ℝ) {n : ℕ} (_hn : 1 ≤ n),
    logWeight x w n = (Real.log (n + 2 : ℕ) - Real.log n) *
      V312.logDivDiff2 (V282.kW x w) n (n + 1) (n + 2) := @DesertTargetAudit.V314.logWeight_eq_divDiff

#check DesertTargetAudit.V314.logWeight_eq_divDiff

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hw : w ≤ 16) {n1 n2 n3 : ℕ}
    (_h1 : n1 ∈ V282.blk x w) (_h3 : n3 ∈ V282.blk x w)
    (_h12 : n1 < n2) (_h23 : n2 < n3),
    0 < V312.logDivDiff2 (V282.kW x w) n1 n2 n3 := @DesertTargetAudit.V314.logDivDiff2_kW_pos

#check DesertTargetAudit.V314.logDivDiff2_kW_pos

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hw : w ≤ 16)
    (_hcard : 3 ≤ (V282.blk x w).card) {n : ℕ}
    (_hn : n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2)),
    0 < logWeight x w n := @DesertTargetAudit.V314.logWeight_pos

#check DesertTargetAudit.V314.logWeight_pos

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x) (g : ℕ → ℝ),
    Eperp x w g (⌈x⌉₊ - 1) = 0 ∧ FlogPerp x w g (⌈x⌉₊ - 1) = 0 := @DesertTargetAudit.V314.prefix_sentinel

#check DesertTargetAudit.V314.prefix_sentinel

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hc : 2 ≤ (V282.blk x w).card)
    (g : ℕ → ℝ),
    Eperp x w g (⌈w * x⌉₊ - 1) = ∑ n ∈ V282.blk x w, logResidual x w g n := @DesertTargetAudit.V314.Eperp_right

#check DesertTargetAudit.V314.Eperp_right

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hc : 2 ≤ (V282.blk x w).card)
    (g : ℕ → ℝ),
    FlogPerp x w g (⌈w * x⌉₊ - 1) =
      Real.log ⌈w * x⌉₊ * (∑ n ∈ V282.blk x w, logResidual x w g n) -
        ∑ n ∈ V282.blk x w, Real.log n * logResidual x w g n := @DesertTargetAudit.V314.FlogPerp_right

#check DesertTargetAudit.V314.FlogPerp_right

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hc : 2 ≤ (V282.blk x w).card)
    (g : ℕ → ℝ),
    FlogPerp x w g (⌈w * x⌉₊ - 2) =
      Real.log (⌈w * x⌉₊ - 1 : ℕ) * (∑ n ∈ V282.blk x w, logResidual x w g n) -
        ∑ n ∈ V282.blk x w, Real.log n * logResidual x w g n := @DesertTargetAudit.V314.FlogPerp_right_prev

#check DesertTargetAudit.V314.FlogPerp_right_prev

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hc : 2 ≤ (V282.blk x w).card)
    (g : ℕ → ℝ),
    Eperp x w g (⌈w * x⌉₊ - 1) = 0 ∧ FlogPerp x w g (⌈w * x⌉₊ - 2) = 0 ∧
      FlogPerp x w g (⌈w * x⌉₊ - 1) = 0 := @DesertTargetAudit.V314.bridge_right_zeros

#check DesertTargetAudit.V314.bridge_right_zeros

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x) (g : ℕ → ℝ),
    V298.Dtilde x w g = ∑ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2),
      logWeight x w n * FlogPerp x w g n := @DesertTargetAudit.V314.Dtilde_eq_logWeight_bridge

#check DesertTargetAudit.V314.Dtilde_eq_logWeight_bridge

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x),
    V298.Dtilde x w V282.f = V298.Dtilde x w ArithmeticFunction.vonMangoldt ∧
      V298.Dtilde x w ArithmeticFunction.vonMangoldt =
        ∑ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2),
          logWeight x w n * FlogPerp x w ArithmeticFunction.vonMangoldt n := @DesertTargetAudit.V314.Dtilde_f_eq_vonMangoldt_bridge

#check DesertTargetAudit.V314.Dtilde_f_eq_vonMangoldt_bridge

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x),
    V298.Dtilde x w V282.f = ∑ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2),
      logWeight x w n * FlogPerp x w V282.f n := @DesertTargetAudit.V314.Dtilde_f_eq_bridge

#check DesertTargetAudit.V314.Dtilde_f_eq_bridge

example : ∀ {x w : ℝ} (_hne : (V282.blk x w).Nonempty),
    fitSlope x w V282.f = fitSlope x w ArithmeticFunction.vonMangoldt ∧
      fitIntercept x w V282.f = fitIntercept x w ArithmeticFunction.vonMangoldt - 1 ∧
      logResidual x w V282.f = logResidual x w ArithmeticFunction.vonMangoldt ∧
      FlogPerp x w V282.f = FlogPerp x w ArithmeticFunction.vonMangoldt := @DesertTargetAudit.V314.f_fit_shift

#check DesertTargetAudit.V314.f_fit_shift

example : ∀ {x w : ℝ} (_hx : 0 < x)
    (_hc : (V282.blk x w).card ≤ 2) (g : ℕ → ℝ) {n : ℕ} (_hn : n < ⌈w * x⌉₊),
    Eperp x w g n = 0 ∧ FlogPerp x w g n = 0 := @DesertTargetAudit.V314.short_prefixes_zero

#check DesertTargetAudit.V314.short_prefixes_zero

example : ∀ (x w : ℝ) (g : ℕ → ℝ) {n : ℕ}
    (_hLn : ⌈x⌉₊ ≤ n) (_hn : 1 ≤ n),
    Eperp x w g n - Eperp x w g (n - 1) = logResidual x w g n := @DesertTargetAudit.V314.Eperp_difference

#check DesertTargetAudit.V314.Eperp_difference

example : ∀ (x w : ℝ) (g : ℕ → ℝ) {n : ℕ}
    (_hLn : ⌈x⌉₊ ≤ n) (_hn : 1 ≤ n),
    FlogPerp x w g n - FlogPerp x w g (n - 1) = logStep n * Eperp x w g n := @DesertTargetAudit.V314.FlogPerp_difference

#check DesertTargetAudit.V314.FlogPerp_difference

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x) (g : ℕ → ℝ),
    logResidual x w g ⌈x⌉₊ = FlogPerp x w g ⌈x⌉₊ / logStep ⌈x⌉₊ := @DesertTargetAudit.V314.residual_from_bridge_left

#check DesertTargetAudit.V314.residual_from_bridge_left

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x) (g : ℕ → ℝ) {n : ℕ}
    (_hn : ⌈x⌉₊ < n),
    logResidual x w g n =
      (FlogPerp x w g n - FlogPerp x w g (n - 1)) / logStep n -
      (FlogPerp x w g (n - 1) - FlogPerp x w g (n - 2)) / logStep (n - 1) := @DesertTargetAudit.V314.residual_from_bridge

#check DesertTargetAudit.V314.residual_from_bridge

example : ∀ {x w : ℝ} (_hx : 0 < x)
    (_hc : 2 ≤ (V282.blk x w).card) (g h : ℕ → ℝ)
    (_hf : ∀ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2), FlogPerp x w g n = FlogPerp x w h n)
    {n : ℕ} (_hn : n ∈ Finset.Ico (⌈x⌉₊ - 1) ⌈w * x⌉₊),
    FlogPerp x w g n = FlogPerp x w h n := @DesertTargetAudit.V314.bridge_eq_of_interior_eq

#check DesertTargetAudit.V314.bridge_eq_of_interior_eq

example : ∀ {x w : ℝ} (_hx : 0 < x)
    (_hc : 2 ≤ (V282.blk x w).card) (g h : ℕ → ℝ)
    (_hα : fitIntercept x w g = fitIntercept x w h)
    (_hβ : fitSlope x w g = fitSlope x w h)
    (_hf : ∀ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2), FlogPerp x w g n = FlogPerp x w h n),
    ∀ n ∈ V282.blk x w, g n = h n := @DesertTargetAudit.V314.retained_bridge_injective

#check DesertTargetAudit.V314.retained_bridge_injective

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hw : w ≤ 16)
    (_hc : 3 ≤ (V282.blk x w).card) (g h : ℕ → ℝ)
    (_hα : fitIntercept x w g = fitIntercept x w h)
    (_hβ : fitSlope x w g = fitSlope x w h)
    (_hf : ∀ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2),
      logWeight x w n * FlogPerp x w g n = logWeight x w n * FlogPerp x w h n),
    ∀ n ∈ V282.blk x w, g n = h n := @DesertTargetAudit.V314.retained_weighted_components_injective

#check DesertTargetAudit.V314.retained_weighted_components_injective

example : ∀ (x w : ℝ) (g : ℕ → ℝ),
    (∑ n ∈ V282.blk x w, V298.ell x w n * g n) =
      (∑ n ∈ V282.blk x w, Real.log n * g n) -
        V298.logMean x w * ∑ n ∈ V282.blk x w, g n := @DesertTargetAudit.V314.centered_product_sum

#check DesertTargetAudit.V314.centered_product_sum

example : ∀ (x w : ℝ),
    V298.variance x w = (∑ n ∈ V282.blk x w, (Real.log n)^2) -
      V298.logMean x w * ∑ n ∈ V282.blk x w, Real.log n := @DesertTargetAudit.V314.variance_eq_log_square_sum

#check DesertTargetAudit.V314.variance_eq_log_square_sum

example : ∀ (x w : ℝ),
    V312.logGramDet x w =
      ((V282.blk x w).card : ℝ) * (∑ n ∈ V282.blk x w, (Real.log n)^2) -
        (∑ n ∈ V282.blk x w, Real.log n)^2 := @DesertTargetAudit.V314.logGramDet_eq

#check DesertTargetAudit.V314.logGramDet_eq

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hc : 2 ≤ (V282.blk x w).card),
    0 < V312.logGramDet x w := @DesertTargetAudit.V314.logGramDet_pos

#check DesertTargetAudit.V314.logGramDet_pos

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hc : 2 ≤ (V282.blk x w).card) (g : ℕ → ℝ),
    fitSlope x w g =
      (((V282.blk x w).card : ℝ) * (∑ n ∈ V282.blk x w, Real.log n * g n) -
        (∑ n ∈ V282.blk x w, Real.log n) * (∑ n ∈ V282.blk x w, g n)) /
        V312.logGramDet x w := @DesertTargetAudit.V314.fitSlope_gram

#check DesertTargetAudit.V314.fitSlope_gram

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hc : 2 ≤ (V282.blk x w).card) (g : ℕ → ℝ),
    fitIntercept x w g =
      ((∑ n ∈ V282.blk x w, (Real.log n)^2) * (∑ n ∈ V282.blk x w, g n) -
        (∑ n ∈ V282.blk x w, Real.log n) * (∑ n ∈ V282.blk x w, Real.log n * g n)) /
        V312.logGramDet x w := @DesertTargetAudit.V314.fitIntercept_gram

#check DesertTargetAudit.V314.fitIntercept_gram

example : ∀ (a : ℕ → ℝ) {L B : ℕ} (_hB : L + 2 ≤ B),
    (∑ n ∈ Finset.Ico L (B - 1), logStep n * (∑ m ∈ Finset.Ico L (n + 1), a m)) =
      Real.log (B - 1 : ℕ) * (∑ n ∈ Finset.Ico L B, a n) -
        ∑ n ∈ Finset.Ico L B, Real.log n * a n := @DesertTargetAudit.V314.weighted_prefix_right_prev

#check DesertTargetAudit.V314.weighted_prefix_right_prev

example : ∀ (a : ℕ → ℝ) {L B : ℕ} (_hB : L + 2 ≤ B),
    ((∑ n ∈ Finset.Ico L B, a n) = 0 ∧
      (∑ n ∈ Finset.Ico L (B - 1), logStep n * (∑ m ∈ Finset.Ico L (n + 1), a m)) = 0) ↔
    ((∑ n ∈ Finset.Ico L B, a n) = 0 ∧ (∑ n ∈ Finset.Ico L B, Real.log n * a n) = 0) := @DesertTargetAudit.V314.boundary_moments_iff

#check DesertTargetAudit.V314.boundary_moments_iff

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hc : 2 ≤ (V282.blk x w).card)
    (g : ℕ → ℝ) (α β : ℝ),
    ((∑ n ∈ V282.blk x w, (g n - α - β * Real.log n)) = 0 ∧
      (∑ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 1), logStep n *
        (∑ m ∈ Finset.Ico ⌈x⌉₊ (n + 1), (g m - α - β * Real.log m))) = 0) ↔
      α = fitIntercept x w g ∧ β = fitSlope x w g := @DesertTargetAudit.V314.fit_boundary_iff

#check DesertTargetAudit.V314.fit_boundary_iff

example : ∀ (x w : ℝ),
    (Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2)).card = (V282.blk x w).card - 2 := @DesertTargetAudit.V314.interior_card

#check DesertTargetAudit.V314.interior_card

example : ∀ {x w : ℝ} (_hc : 3 ≤ (V282.blk x w).card),
    (Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2)).Nonempty := @DesertTargetAudit.V314.interior_nonempty_of_three_le_card

#check DesertTargetAudit.V314.interior_nonempty_of_three_le_card

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hc : 2 ≤ (V282.blk x w).card),
    let N : ℝ := (V282.blk x w).card
    let U : ℝ := ∑ n ∈ V282.blk x w, Real.log n
    let Q : ℝ := ∑ n ∈ V282.blk x w, (Real.log n)^2
    let Δ : ℝ := V312.logGramDet x w
    N * (Q / Δ) + U * (-U / Δ) = 1 ∧
    N * (-U / Δ) + U * (N / Δ) = 0 ∧
    U * (Q / Δ) + Q * (-U / Δ) = 0 ∧
    U * (-U / Δ) + Q * (N / Δ) = 1 := @DesertTargetAudit.V314.gram_inverse_entries

#check DesertTargetAudit.V314.gram_inverse_entries

end DesertTargetAudit.V314

#print DesertTargetAudit.V282.f

#print DesertTargetAudit.V282.blk

#print DesertTargetAudit.V282.kW

#print DesertTargetAudit.V298.logMean

#print DesertTargetAudit.V298.ell

#print DesertTargetAudit.V298.variance

#print DesertTargetAudit.V298.b

#print DesertTargetAudit.V298.ktilde

#print DesertTargetAudit.V298.Dtilde

#print DesertTargetAudit.V312.logDet3

#print DesertTargetAudit.V312.logDivDiff2

#print DesertTargetAudit.V312.logVandermonde3

#print DesertTargetAudit.V312.logGramDet

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name :=
    #[`V314LogProjection, `V314LogSBP]
  let isOwned := fun (n : Lean.Name) => ownedModules.contains (modOf n)
  let mut names : Array Lean.Name := #[]
  let mut used : Lean.NameSet := {}
  for (name, ci) in env.constants.toList do
    if isOwned name then
      names := names.push name
      for u in ci.getUsedConstantsAsSet.toList do
        if !isOwned u then
          used := used.insert u
  for modName in ownedModules do
    let count := (names.filter fun n => modOf n == modName).size
    Lean.logInfo m!"V314_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V314_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V314_DIRECT declaration={u} module={modOf u}"

    let axioms ← Lean.collectAxioms u
    Lean.logInfo m!"V314_SUPPLIER_AXIOMS declaration={u} axioms={axioms.qsort Lean.Name.lt |>.toList}"


import V313Zones

/-! Total unweighted log projection on the canonical sharp block. -/
noncomputable section
open Finset
open scoped BigOperators
namespace DesertTargetAudit.V314

def sampleMean (x w : ℝ) (g : ℕ → ℝ) : ℝ :=
  (∑ n ∈ V282.blk x w, g n) / (V282.blk x w).card

def fitSlope (x w : ℝ) (g : ℕ → ℝ) : ℝ :=
  (∑ n ∈ V282.blk x w, V298.ell x w n * g n) / V298.variance x w

def fitIntercept (x w : ℝ) (g : ℕ → ℝ) : ℝ :=
  sampleMean x w g - fitSlope x w g * V298.logMean x w

def logResidual (x w : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  g n - sampleMean x w g - fitSlope x w g * V298.ell x w n

theorem logResidual_eq (x w : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    logResidual x w g n = g n - fitIntercept x w g - fitSlope x w g * Real.log n := by
  unfold logResidual fitIntercept V298.ell
  ring

theorem reconstruct (x w : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    g n = fitIntercept x w g + fitSlope x w g * Real.log n + logResidual x w g n := by
  rw [logResidual_eq]
  ring

theorem card_mul_sampleMean (x w : ℝ) (g : ℕ → ℝ) :
    ((V282.blk x w).card : ℝ) * sampleMean x w g = ∑ n ∈ V282.blk x w, g n := by
  by_cases he : V282.blk x w = ∅
  · simp [sampleMean, he]
  have hn : ((V282.blk x w).card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  exact mul_div_cancel₀ _ hn

theorem ell_eq_zero_of_variance_eq_zero {x w : ℝ} (hv : V298.variance x w = 0)
    {n : ℕ} (hn : n ∈ V282.blk x w) : V298.ell x w n = 0 := by
  have hs := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ V282.blk x w) => sq_nonneg (V298.ell x w j))).mp hv n hn
  nlinarith

theorem fitSlope_mul_variance (x w : ℝ) (g : ℕ → ℝ) :
    fitSlope x w g * V298.variance x w = ∑ n ∈ V282.blk x w, V298.ell x w n * g n := by
  by_cases hv : V298.variance x w = 0
  · rw [hv, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro n hn
    rw [ell_eq_zero_of_variance_eq_zero hv hn, zero_mul]
  · exact div_mul_cancel₀ _ hv

theorem residual_sum_zero (x w : ℝ) (g : ℕ → ℝ) :
    ∑ n ∈ V282.blk x w, logResidual x w g n = 0 := by
  simp only [logResidual, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum]
  rw [card_mul_sampleMean, V298.ell_sum_zero]
  ring

theorem residual_ell_moment (x w : ℝ) (g : ℕ → ℝ) :
    ∑ n ∈ V282.blk x w, V298.ell x w n * logResidual x w g n = 0 := by
  have he : ∑ n ∈ V282.blk x w, V298.ell x w n * logResidual x w g n =
      (∑ n ∈ V282.blk x w, V298.ell x w n * g n) -
        sampleMean x w g * (∑ n ∈ V282.blk x w, V298.ell x w n) -
        fitSlope x w g * V298.variance x w := by
    unfold V298.variance
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    unfold logResidual
    ring
  rw [he, V298.ell_sum_zero, fitSlope_mul_variance]
  ring

theorem residual_log_moment (x w : ℝ) (g : ℕ → ℝ) :
    ∑ n ∈ V282.blk x w, Real.log n * logResidual x w g n = 0 := by
  have he : ∑ n ∈ V282.blk x w, Real.log n * logResidual x w g n =
      (∑ n ∈ V282.blk x w, V298.ell x w n * logResidual x w g n) +
        V298.logMean x w * ∑ n ∈ V282.blk x w, logResidual x w g n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    unfold V298.ell
    ring
  rw [he, residual_ell_moment, residual_sum_zero]
  ring

theorem Dtilde_residual {x : ℝ} (w : ℝ) (hx : 0 < x) (g : ℕ → ℝ) :
    V298.Dtilde x w g = V298.Dtilde x w (logResidual x w g) := by
  have he : V298.Dtilde x w (logResidual x w g) = V298.Dtilde x w g -
      fitIntercept x w g * (∑ n ∈ V282.blk x w, V298.ktilde x w n) -
      fitSlope x w g * ∑ n ∈ V282.blk x w, V298.ktilde x w n * Real.log n := by
    unfold V298.Dtilde
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [logResidual_eq]
    ring
  rw [he, V298.ktilde_sum_zero w hx, V313.ktilde_log_moment_of_pos w hx]
  ring

theorem Dtilde_eq_kW_residual {x : ℝ} (w : ℝ) (hx : 0 < x) (g : ℕ → ℝ) :
    V298.Dtilde x w g = ∑ n ∈ V282.blk x w, V282.kW x w n * logResidual x w g n := by
  rw [Dtilde_residual w hx g]
  have he : V298.Dtilde x w (logResidual x w g) =
      (∑ n ∈ V282.blk x w, V282.kW x w n * logResidual x w g n) -
      V298.b x w * ∑ n ∈ V282.blk x w, V298.ell x w n * logResidual x w g n := by
    simp only [V298.Dtilde, V298.ktilde, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [he, residual_ell_moment]
  ring

theorem fit_unique {x w : ℝ} (hx : 0 < x) (hcard : 2 ≤ (V282.blk x w).card)
    (g : ℕ → ℝ) (α β : ℝ)
    (h0 : ∑ n ∈ V282.blk x w, (g n - α - β * Real.log n) = 0)
    (h1 : ∑ n ∈ V282.blk x w, Real.log n * (g n - α - β * Real.log n) = 0) :
    α = fitIntercept x w g ∧ β = fitSlope x w g := by
  have hv := V312.variance_pos_of_two_le_card hx hcard
  have hn : ((V282.blk x w).card : ℝ) ≠ 0 := by
    have : 0 < (V282.blk x w).card := by omega
    exact_mod_cast this.ne'
  have hb : ∑ n ∈ V282.blk x w, V298.ell x w n * (g n - α - β * Real.log n) = 0 := by
    calc
      _ = (∑ n ∈ V282.blk x w, Real.log n * (g n - α - β * Real.log n)) -
          V298.logMean x w * ∑ n ∈ V282.blk x w, (g n - α - β * Real.log n) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro n _
        unfold V298.ell
        ring
      _ = 0 := by rw [h0, h1]; ring
  have hb' : (fitSlope x w g - β) * V298.variance x w = 0 := by
    rw [sub_mul, fitSlope_mul_variance]
    have he : (∑ n ∈ V282.blk x w, V298.ell x w n * g n) -
        β * V298.variance x w =
        ∑ n ∈ V282.blk x w, V298.ell x w n * (g n - α - β * Real.log n) := by
      calc
        _ = (∑ n ∈ V282.blk x w, V298.ell x w n * g n) -
            α * (∑ n ∈ V282.blk x w, V298.ell x w n) -
            β * (∑ n ∈ V282.blk x w, V298.ell x w n * Real.log n) := by
          rw [V298.ell_sum_zero, V298.ell_log_moment]; ring
        _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro n _
          ring
    rw [he, hb]
  have hbEq : β = fitSlope x w g := by
    rcases mul_eq_zero.mp hb' with h | h
    · linarith
    · exact False.elim (hv.ne' h)
  have hs := residual_sum_zero x w g
  have ha : ((V282.blk x w).card : ℝ) * (fitIntercept x w g - α) = 0 := by
    calc
      _ = (∑ n ∈ V282.blk x w, (g n - α - β * Real.log n)) -
          ∑ n ∈ V282.blk x w, logResidual x w g n := by
        rw [← Finset.sum_sub_distrib]
        symm
        calc
          _ = ∑ n ∈ V282.blk x w, (fitIntercept x w g - α) := by
            apply Finset.sum_congr rfl
            intro n _
            rw [logResidual_eq, hbEq]
            ring
          _ = _ := by simp; ring
      _ = 0 := by rw [h0, hs]; ring
  have haEq : α = fitIntercept x w g := by
    rcases mul_eq_zero.mp ha with h | h
    · exact False.elim (hn h)
    · linarith
  exact ⟨haEq, hbEq⟩


theorem projection_entries (x w : ℝ) (g : ℕ → ℝ) (i : ℕ) :
    fitIntercept x w g + fitSlope x w g * Real.log i =
      ∑ j ∈ V282.blk x w,
        (1 / ((V282.blk x w).card : ℝ) + V298.ell x w i * V298.ell x w j / V298.variance x w) * g j := by
  have hs : (∑ j ∈ V282.blk x w,
        (1 / ((V282.blk x w).card : ℝ) + V298.ell x w i * V298.ell x w j / V298.variance x w) * g j) =
      (∑ j ∈ V282.blk x w, g j) / (V282.blk x w).card +
        V298.ell x w i * ((∑ j ∈ V282.blk x w, V298.ell x w j * g j) / V298.variance x w) := by
    calc
      _ = ∑ j ∈ V282.blk x w, (g j * (((V282.blk x w).card : ℝ)⁻¹) +
          (V298.ell x w i * (V298.variance x w)⁻¹) * (V298.ell x w j * g j)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
  rw [hs]
  unfold fitIntercept sampleMean fitSlope V298.ell
  ring

theorem residual_entries (x w : ℝ) (g : ℕ → ℝ) (i : ℕ) :
    logResidual x w g i = g i - ∑ j ∈ V282.blk x w,
      (1 / ((V282.blk x w).card : ℝ) + V298.ell x w i * V298.ell x w j / V298.variance x w) * g j := by
  rw [← projection_entries, logResidual_eq]
  ring

theorem empty_fit {x w : ℝ} (hc : (V282.blk x w).card = 0) (g : ℕ → ℝ) :
    V298.logMean x w = 0 ∧ V298.variance x w = 0 ∧ sampleMean x w g = 0 ∧
      fitSlope x w g = 0 ∧ fitIntercept x w g = 0 ∧ logResidual x w g = g := by
  have he := Finset.card_eq_zero.mp hc
  simp [V298.logMean, V298.variance, sampleMean, fitSlope, fitIntercept, he]
  funext n
  simp [logResidual, sampleMean, fitSlope, he]

theorem empty_moments {x w : ℝ} (hc : (V282.blk x w).card = 0)
    (g : ℕ → ℝ) (α β : ℝ) :
    (∑ n ∈ V282.blk x w, (g n - α - β * Real.log n)) = 0 ∧
      (∑ n ∈ V282.blk x w, Real.log n * (g n - α - β * Real.log n)) = 0 := by
  simp [Finset.card_eq_zero.mp hc]

theorem blk_singleton {x w : ℝ} (hc : (V282.blk x w).card = 1) :
    V282.blk x w = {⌈x⌉₊} := by
  have hb := V312.card_blk x w
  ext n
  rw [V312.mem_blk_iff, Finset.mem_singleton]
  omega

theorem singleton_fit {x w : ℝ} (hc : (V282.blk x w).card = 1) (g : ℕ → ℝ) :
    V298.logMean x w = Real.log ⌈x⌉₊ ∧ V298.variance x w = 0 ∧
      sampleMean x w g = g ⌈x⌉₊ ∧ fitSlope x w g = 0 ∧
      fitIntercept x w g = g ⌈x⌉₊ ∧ logResidual x w g ⌈x⌉₊ = 0 := by
  simp [V298.logMean, V298.variance, V298.ell, sampleMean, fitSlope,
    fitIntercept, logResidual, blk_singleton hc]

theorem singleton_moments_iff {x w : ℝ} (hc : (V282.blk x w).card = 1)
    (g : ℕ → ℝ) (α β : ℝ) :
    ((∑ n ∈ V282.blk x w, (g n - α - β * Real.log n)) = 0 ∧
      (∑ n ∈ V282.blk x w, Real.log n * (g n - α - β * Real.log n)) = 0) ↔
      α + β * Real.log ⌈x⌉₊ = g ⌈x⌉₊ := by
  simp only [blk_singleton hc, Finset.sum_singleton]
  constructor
  · intro h
    linarith [h.1]
  · intro h
    have hz : g ⌈x⌉₊ - α - β * Real.log ⌈x⌉₊ = 0 := by linarith
    simp [hz]

theorem residual_zero_of_card_le_two {x w : ℝ} (hx : 0 < x)
    (hc : (V282.blk x w).card ≤ 2) (g : ℕ → ℝ) {n : ℕ} (hn : n ∈ V282.blk x w) :
    logResidual x w g n = 0 := by
  have hb := V312.card_blk x w
  have hm := (V312.mem_blk_iff x w n).mp hn
  have hL := Nat.ceil_pos.mpr hx
  by_cases h2 : (V282.blk x w).card = 2
  · have he : V282.blk x w = {⌈x⌉₊, ⌈x⌉₊ + 1} := by
      ext k
      rw [V312.mem_blk_iff, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hne : ⌈x⌉₊ ≠ ⌈x⌉₊ + 1 := by omega
    have s0 := residual_sum_zero x w g
    have s1 := residual_log_moment x w g
    rw [he, Finset.sum_pair hne] at s0 s1
    have hp : (0 : ℝ) < (⌈x⌉₊ : ℝ) := by exact_mod_cast hL
    have hlt : (⌈x⌉₊ : ℝ) < (⌈x⌉₊ + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self ⌈x⌉₊
    have hl := Real.log_lt_log hp hlt
    have hz : (Real.log ⌈x⌉₊ - Real.log (⌈x⌉₊ + 1 : ℕ)) * logResidual x w g ⌈x⌉₊ = 0 := by
      linear_combination s1 - Real.log (⌈x⌉₊ + 1 : ℕ) * s0
    have ha : logResidual x w g ⌈x⌉₊ = 0 := by
      rcases mul_eq_zero.mp hz with h | h
      · exfalso; linarith
      · exact h
    have hb' : logResidual x w g (⌈x⌉₊ + 1) = 0 := by linarith
    rcases (show n = ⌈x⌉₊ ∨ n = ⌈x⌉₊ + 1 by omega) with rfl | rfl <;> assumption
  · have h1 : (V282.blk x w).card = 1 := by omega
    have he : n = ⌈x⌉₊ := by omega
    rw [he]
    exact (singleton_fit h1 g).2.2.2.2.2

theorem Dtilde_zero_of_card_le_two {x w : ℝ} (hx : 0 < x)
    (hc : (V282.blk x w).card ≤ 2) (g : ℕ → ℝ) : V298.Dtilde x w g = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  rw [V312.ktilde_eq_zero_of_card_le_two hx hc hn, zero_mul]

theorem interior_empty_of_card_le_two {x w : ℝ} (hc : (V282.blk x w).card ≤ 2) :
    Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2) = ∅ := by
  have hb := V312.card_blk x w
  exact Finset.Ico_eq_empty_of_le (by omega)

theorem fitSlope_sub_const (x w c : ℝ) (g : ℕ → ℝ) :
    fitSlope x w (fun n => g n - c) = fitSlope x w g := by
  unfold fitSlope
  congr 1
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, V298.ell_sum_zero, zero_mul, sub_zero]

theorem sampleMean_sub_const {x w : ℝ} (hne : (V282.blk x w).Nonempty)
    (g : ℕ → ℝ) (c : ℝ) :
    sampleMean x w (fun n => g n - c) = sampleMean x w g - c := by
  have hn : ((V282.blk x w).card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hne
  unfold sampleMean
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem fitIntercept_sub_const {x w : ℝ} (hne : (V282.blk x w).Nonempty)
    (g : ℕ → ℝ) (c : ℝ) :
    fitIntercept x w (fun n => g n - c) = fitIntercept x w g - c := by
  unfold fitIntercept
  rw [sampleMean_sub_const hne, fitSlope_sub_const]
  ring

theorem residual_sub_const {x w : ℝ} (hne : (V282.blk x w).Nonempty)
    (g : ℕ → ℝ) (c : ℝ) : logResidual x w (fun n => g n - c) = logResidual x w g := by
  funext n
  unfold logResidual
  rw [sampleMean_sub_const hne, fitSlope_sub_const]
  ring

end DesertTargetAudit.V314

import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The golden kernel inequality is never eventually true (2026-10-31; Tom's plan: "Don't chase τ₁. It doesn't exist.")

`kernel_ineq_not_eventually`: for `2 ≤ x^φ` there is no `τ₁` with `(k(τ) − k(τ/φ))/2 ≤ P_{1,x}(τ) − P_{φ,x^φ}(τ)` for
all `τ ≥ τ₁`. (a) `coeff_zero_of_nonneg_tail`: a finite cosine sum `≥ 0` on a half-line has zero coefficient at every
isolated positive frequency. (b) the frequency `log 2 / φ < log 2` occurs only in `P_{φ,x^φ}`, coefficient `−log 2/√2`.
(c) `k(τ/φ) ≤ k(τ)` is the sealed `RH.Thesis.Golden.archKernel_mono`. LSP-checked at the pin, pure trio. Intake.
-/

open MeasureTheory RH.Thesis

namespace RH.Thesis.GoldenNotEventually

theorem abs_integral_cos_le_two {b : ℝ} (hb : b ≠ 0) (α β : ℝ) :
    |∫ τ in α..β, Real.cos (τ * b)| ≤ 2 / |b| := by
  have h : ∫ τ in α..β, Real.cos (τ * b) = (Real.sin (β * b) - Real.sin (α * b)) / b := by
    rw [intervalIntegral.integral_comp_mul_right (fun u => Real.cos u) hb, integral_cos, smul_eq_mul]
    field_simp
  rw [h, abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  calc |Real.sin (β * b) - Real.sin (α * b)| ≤ |Real.sin (β * b)| + |Real.sin (α * b)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

lemma cont_cos (b : ℝ) : Continuous (fun τ : ℝ => Real.cos (τ * b)) :=
  Real.continuous_cos.comp (continuous_id.mul continuous_const)

lemma ii_term (c b α β : ℝ) : IntervalIntegrable (fun τ : ℝ => c * Real.cos (τ * b)) volume α β :=
  (continuous_const.mul (cont_cos b)).intervalIntegrable α β

lemma ii_term2 (c b d α β : ℝ) :
    IntervalIntegrable (fun τ : ℝ => c * (Real.cos (τ * b) * Real.cos (τ * d))) volume α β :=
  (continuous_const.mul ((cont_cos b).mul (cont_cos d))).intervalIntegrable α β

lemma cross_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (α β : ℝ) :
    |∫ τ in α..β, Real.cos (τ * a) * Real.cos (τ * b)| ≤ 1 / |a - b| + 1 / (a + b) := by
  have hsplit : (∫ τ in α..β, Real.cos (τ * a) * Real.cos (τ * b))
      = (∫ τ in α..β, Real.cos (τ * (a - b))) / 2 + (∫ τ in α..β, Real.cos (τ * (a + b))) / 2 := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_div,
      ← intervalIntegral.integral_add ((cont_cos _).intervalIntegrable _ _ |>.div_const _)
        ((cont_cos _).intervalIntegrable _ _ |>.div_const _)]
    congr 1; funext τ
    rw [show τ * (a - b) = τ * a - τ * b by ring, show τ * (a + b) = τ * a + τ * b by ring,
      Real.cos_sub, Real.cos_add]; ring
  have h1 := abs_integral_cos_le_two (sub_ne_zero.mpr hab) α β
  have h2 := abs_integral_cos_le_two (show a + b ≠ 0 by linarith) α β
  rw [abs_of_pos (by linarith : 0 < a + b)] at h2
  rw [hsplit]
  calc |(∫ τ in α..β, Real.cos (τ * (a - b))) / 2 + (∫ τ in α..β, Real.cos (τ * (a + b))) / 2|
      ≤ |∫ τ in α..β, Real.cos (τ * (a - b))| / 2 + |∫ τ in α..β, Real.cos (τ * (a + b))| / 2 := by
        rw [← abs_two, ← abs_div, ← abs_div, abs_two]; exact abs_add_le _ _
    _ ≤ (2 / |a - b|) / 2 + (2 / (a + b)) / 2 := by linarith
    _ = 1 / |a - b| + 1 / (a + b) := by ring

lemma diag_ge {a : ℝ} (ha : 0 < a) (α β : ℝ) :
    (β - α) / 2 - 1 / (2 * a) ≤ ∫ τ in α..β, Real.cos (τ * a) * Real.cos (τ * a) := by
  have hsplit : (∫ τ in α..β, Real.cos (τ * a) * Real.cos (τ * a))
      = (β - α) / 2 + (∫ τ in α..β, Real.cos (τ * (2 * a))) / 2 := by
    have : (fun τ => Real.cos (τ * a) * Real.cos (τ * a)) = fun τ => 1 / 2 + Real.cos (τ * (2 * a)) / 2 := by
      funext τ
      rw [show τ * (2 * a) = 2 * (τ * a) by ring, Real.cos_two_mul]; ring
    rw [this, intervalIntegral.integral_add intervalIntegrable_const ((cont_cos _).intervalIntegrable _ _ |>.div_const _),
      intervalIntegral.integral_const, intervalIntegral.integral_div, smul_eq_mul]
    ring
  have h2 := abs_integral_cos_le_two (show 2 * a ≠ 0 by linarith) α β
  rw [abs_of_pos (by linarith : 0 < 2 * a)] at h2
  rw [hsplit]
  have := (abs_le.mp h2).1
  have e : (2 / (2 * a)) / 2 = 1 / (2 * a) := by field_simp
  linarith

/-- **(a)** -/
theorem coeff_zero_of_nonneg_tail (s : Finset ℕ) (c a : ℕ → ℝ) (ha : ∀ j ∈ s, 0 < a j) {j0 : ℕ} (hj0 : j0 ∈ s)
    (hd : ∀ j ∈ s, j ≠ j0 → a j ≠ a j0) {τ₁ : ℝ}
    (hf : ∀ τ, τ₁ ≤ τ → 0 ≤ ∑ j ∈ s, c j * Real.cos (τ * a j)) : c j0 = 0 := by
  have ha0 : 0 < a j0 := ha j0 hj0
  have hfc : Continuous (fun τ => ∑ j ∈ s, c j * Real.cos (τ * a j)) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (cont_cos _)
  set B := ∑ j ∈ s, |c j| * (2 / a j) with hB
  have hBf : ∀ α β, |∫ τ in α..β, ∑ j ∈ s, c j * Real.cos (τ * a j)| ≤ B := by
    intro α β
    rw [intervalIntegral.integral_finsetSum (fun j _ => ii_term (c j) (a j) α β)]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj => ?_)
    rw [intervalIntegral.integral_const_mul, abs_mul]
    have := abs_integral_cos_le_two (ha j hj).ne' α β
    rw [abs_of_pos (ha j hj)] at this
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  set K := ∑ j ∈ s.erase j0, |c j| * (1 / |a j - a j0| + 1 / (a j + a j0)) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j hj =>
    mul_nonneg (abs_nonneg _) (add_nonneg (by positivity)
      (div_nonneg zero_le_one (by linarith [ha j (Finset.mem_of_mem_erase hj)])))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j hj => mul_nonneg (abs_nonneg _) (div_nonneg (by norm_num) (ha j hj).le)
  by_contra hc0
  have hcpos : 0 < |c j0| := abs_pos.mpr hc0
  set R := τ₁ + 2 * (B + K + 1) / |c j0| + 1 / a j0 with hR
  have hτR : τ₁ ≤ R := by
    have : 0 ≤ 2 * (B + K + 1) / |c j0| := by positivity
    have : 0 ≤ 1 / a j0 := by positivity
    linarith
  set I := ∫ τ in τ₁..R, (∑ j ∈ s, c j * Real.cos (τ * a j)) * Real.cos (τ * a j0) with hI
  have hIle : |I| ≤ B := by
    have h1 : |I| ≤ ∫ τ in τ₁..R, |(∑ j ∈ s, c j * Real.cos (τ * a j)) * Real.cos (τ * a j0)| :=
      intervalIntegral.abs_integral_le_integral_abs hτR
    have h2 : ∫ τ in τ₁..R, |(∑ j ∈ s, c j * Real.cos (τ * a j)) * Real.cos (τ * a j0)|
        ≤ ∫ τ in τ₁..R, ∑ j ∈ s, c j * Real.cos (τ * a j) := by
      apply intervalIntegral.integral_mono_on hτR
        ((hfc.mul (cont_cos _)).abs.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)
      intro τ hτ
      show |(∑ j ∈ s, c j * Real.cos (τ * a j)) * Real.cos (τ * a j0)| ≤ ∑ j ∈ s, c j * Real.cos (τ * a j)
      rw [abs_mul, abs_of_nonneg (hf τ hτ.1)]
      exact mul_le_of_le_one_right (hf τ hτ.1) (Real.abs_cos_le_one _)
    have h3 := (abs_le.mp (hBf τ₁ R)).2
    linarith
  have hexp : I = c j0 * (∫ τ in τ₁..R, Real.cos (τ * a j0) * Real.cos (τ * a j0))
      + ∑ j ∈ s.erase j0, c j * (∫ τ in τ₁..R, Real.cos (τ * a j) * Real.cos (τ * a j0)) := by
    rw [hI]
    have : (fun τ => (∑ j ∈ s, c j * Real.cos (τ * a j)) * Real.cos (τ * a j0))
        = fun τ => ∑ j ∈ s, c j * (Real.cos (τ * a j) * Real.cos (τ * a j0)) := by
      funext τ; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
    rw [this, intervalIntegral.integral_finsetSum (fun j _ => ii_term2 (c j) (a j) (a j0) τ₁ R)]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [← Finset.add_sum_erase s _ hj0]
  have hcross : |∑ j ∈ s.erase j0, c j * (∫ τ in τ₁..R, Real.cos (τ * a j) * Real.cos (τ * a j0))| ≤ K := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (cross_le (ha j (Finset.mem_of_mem_erase hj)) ha0
        (hd j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)) _ _) (abs_nonneg _)
  have hdiag := diag_ge ha0 τ₁ R
  set D := ∫ τ in τ₁..R, Real.cos (τ * a j0) * Real.cos (τ * a j0)
  have e : (R - τ₁) / 2 - 1 / (2 * a j0) = (B + K + 1) / |c j0| := by
    rw [hR]; field_simp; ring
  have hD0 : 0 ≤ D := by
    have : 0 ≤ (B + K + 1) / |c j0| := by positivity
    linarith
  have hcD : |c j0| * D ≤ B + K := by
    have h' : c j0 * D = I - ∑ j ∈ s.erase j0, c j * (∫ τ in τ₁..R, Real.cos (τ * a j) * Real.cos (τ * a j0)) := by
      rw [hexp]; ring
    calc |c j0| * D = |c j0 * D| := by rw [abs_mul, abs_of_nonneg hD0]
      _ = |I - ∑ j ∈ s.erase j0, c j * (∫ τ in τ₁..R, Real.cos (τ * a j) * Real.cos (τ * a j0))| := by rw [h']
      _ ≤ |I| + K := le_trans (abs_sub _ _) (by linarith [hcross])
      _ ≤ B + K := by linarith
  have hlow : B + K + 1 ≤ |c j0| * D := by
    have := mul_le_mul_of_nonneg_left hdiag hcpos.le
    rw [e, mul_div_cancel₀ _ hcpos.ne'] at this
    exact this
  linarith

/-- The prime cosine sum `P_{λ,y}(τ)`. -/
noncomputable def primeCos (lam y τ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.cos (τ * (Real.log n / lam))

lemma primeCos_eq_from2 (lam y τ : ℝ) :
    primeCos lam y τ = ∑ n ∈ Finset.Icc 2 ⌊y⌋₊,
      ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.cos (τ * (Real.log n / lam)) := by
  unfold primeCos
  symm
  apply Finset.sum_subset (Finset.Icc_subset_Icc (by norm_num) le_rfl)
  intro n hn hn'
  simp only [Finset.mem_Icc] at hn hn'
  have : n = 1 := by omega
  subst this
  simp

noncomputable def cc (j : ℕ) : ℝ :=
  if j % 2 = 0 then ArithmeticFunction.vonMangoldt (j / 2) / Real.sqrt (j / 2 : ℕ)
  else -(ArithmeticFunction.vonMangoldt (j / 2) / Real.sqrt (j / 2 : ℕ))
noncomputable def aa (lam : ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 0 then Real.log (j / 2 : ℕ) else Real.log (j / 2 : ℕ) / lam

def idx (X Y : ℕ) : Finset ℕ := (Finset.Icc 2 X).image (fun n => 2 * n) ∪ (Finset.Icc 2 Y).image (fun m => 2 * m + 1)

lemma diff_eq_sum (lam x y τ : ℝ) :
    primeCos 1 x τ - primeCos lam y τ = ∑ j ∈ idx ⌊x⌋₊ ⌊y⌋₊, cc j * Real.cos (τ * aa lam j) := by
  rw [primeCos_eq_from2, primeCos_eq_from2, idx, Finset.sum_union]
  · rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.sum_image (fun a _ b _ h => by omega),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · apply Finset.sum_congr rfl; intro n _
      have h1 : (2 * n) % 2 = 0 := by omega
      have h2 : (2 * n) / 2 = n := by omega
      simp only [cc, aa, h1, h2, if_true, div_one]
    · apply Finset.sum_congr rfl; intro m _
      have h1 : (2 * m + 1) % 2 = 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      simp only [cc, aa, h1, h2, if_false, one_ne_zero]
      ring
  · rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨n, _, rfl⟩ := h1
    obtain ⟨m, _, hm⟩ := h2
    omega

/-- **The golden kernel inequality is never eventually true.** -/
theorem kernel_ineq_not_eventually {x : ℝ} (hx : 2 ≤ x ^ Real.goldenRatio) :
    ¬ ∃ τ₁ : ℝ, ∀ τ, τ₁ ≤ τ → (archKernel τ - archKernel (τ / Real.goldenRatio)) / 2
      ≤ primeCos 1 x τ - primeCos Real.goldenRatio (x ^ Real.goldenRatio) τ := by
  rintro ⟨τ₁, hτ₁⟩
  have hφ := Real.one_lt_goldenRatio
  have hφ0 := Real.goldenRatio_pos
  set φ := Real.goldenRatio
  have hY : 2 ≤ ⌊x ^ φ⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h5 : 5 ∈ idx ⌊x⌋₊ ⌊x ^ φ⌋₊ := by
    unfold idx; apply Finset.mem_union_right; simp only [Finset.mem_image, Finset.mem_Icc]
    exact ⟨2, ⟨le_rfl, hY⟩, rfl⟩
  have ha : ∀ j ∈ idx ⌊x⌋₊ ⌊x ^ φ⌋₊, 0 < aa φ j := by
    intro j hj
    unfold idx at hj
    rcases Finset.mem_union.mp hj with h | h
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
      have h1 : (2 * n) % 2 = 0 := by omega
      have h2 : (2 * n) / 2 = n := by omega
      simp only [aa, h1, h2, if_true]
      exact Real.log_pos (by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 1 < n))
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
      have h1 : (2 * m + 1) % 2 = 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      simp only [aa, h1, h2, if_false, one_ne_zero]
      exact div_pos (Real.log_pos (by exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega : 1 < m))) hφ0
  have ha5 : aa φ 5 = Real.log 2 / φ := by simp [aa]
  have hd : ∀ j ∈ idx ⌊x⌋₊ ⌊x ^ φ⌋₊, j ≠ 5 → aa φ j ≠ aa φ 5 := by
    intro j hj hj5
    rw [ha5]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold idx at hj
    rcases Finset.mem_union.mp hj with h | h
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
      have h1 : (2 * n) % 2 = 0 := by omega
      have h2 : (2 * n) / 2 = n := by omega
      simp only [aa, h1, h2, if_true]
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
      have : Real.log 2 / φ < Real.log 2 := div_lt_self hl2 hφ
      intro heq; linarith
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
      have h1 : (2 * m + 1) % 2 = 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      simp only [aa, h1, h2, if_false, one_ne_zero]
      intro heq
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have hlog : Real.log m = Real.log 2 := by
        field_simp at heq; linarith
      have : (m : ℝ) = 2 := Real.log_injOn_pos (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by norm_num)) hlog
      have : m = 2 := by exact_mod_cast this
      exact hj5 (by omega)
  have hf : ∀ τ, max τ₁ 0 ≤ τ → 0 ≤ ∑ j ∈ idx ⌊x⌋₊ ⌊x ^ φ⌋₊, cc j * Real.cos (τ * aa φ j) := by
    intro τ hτ
    rw [← diff_eq_sum]
    have h0 : 0 ≤ τ := le_trans (le_max_right _ _) hτ
    have hmono := RH.Thesis.Golden.archKernel_mono (div_nonneg h0 hφ0.le) (div_le_self h0 hφ.le)
    have := hτ₁ τ (le_trans (le_max_left _ _) hτ)
    linarith
  have hc5 := coeff_zero_of_nonneg_tail _ cc (aa φ) ha h5 hd hf
  have : cc 5 = -(Real.log 2 / Real.sqrt 2) := by
    simp [cc, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  rw [this] at hc5
  have : 0 < Real.log 2 / Real.sqrt 2 := div_pos (Real.log_pos (by norm_num)) (by positivity)
  linarith

end RH.Thesis.GoldenNotEventually


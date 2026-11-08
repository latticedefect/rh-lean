-- VENDORED from intake/raw/plans_2026-10-31/doubling/Doubling.lean@1fa2b209 (whole file; commit 1fa2b209, E8 theta and level-one modular forms (the three statements sealed in CascadeBridge stay as helpers)): the module laid out at Gate A as Plans.Oct31.Doubling, minus the
-- declarations frozen in ['Def_RH_DoorsMisc_Doubling'], namespaces {'ConnesVS': 'RH.ConnesVS', 'Doubling': 'RH.Doubling'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit42. Do not edit; regenerate.
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.Def_RH_DoorsMisc_Doubling

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries

/-!
# The doubling identities for the E8 theta series (level one)

`θ_{E8} = E₄`, `θ_{E8⊕E8} = E₄²`, `θ_{E8⁴} = E₄⁴`. Level-one dimensions: weight 8 is 1-dimensional,
weight 16 is 2-dimensional. Proved here:
* `E₄² = E₈` (pure Eisenstein);
* `E₄⁴ = E₁₆ + c·Δ·E₄` with `c = 3456000/3617 ≠ 0` (a cusp component);
* the divisor-sum identity `σ₇(n) = σ₃(n) + 120 ∑_{m=1}^{n-1} σ₃(m) σ₃(n-m)`.

Normalisation (Mathlib's `EisensteinSeries.E`): constant term 1, `m`-th coefficient
`-(2k/B_k) σ_{k-1}(m)`; so `E₄ = 1 + 240q + …`, `E₈ = 1 + 480q + …`,
`E₁₆ = 1 + (16320/3617)q + …`. These are the usual theta-series normalisations, no conversion needed.
-/

namespace RH.Doubling






/-- Item 1a. -/
theorem finrank_weight_eight : Module.finrank ℂ (ModularForm 𝒮ℒ 8) = 1 := by
  have h := ModularForm.dimension_level_one 8 ⟨4, rfl⟩
  have h' : Module.rank ℂ (ModularForm 𝒮ℒ 8) = 1 := by
    simpa [Nat.ModEq] using h
  exact Module.rank_eq_one_iff_finrank_eq_one.mp h'

/-- Item 1b. -/
theorem finrank_weight_sixteen_vendored : Module.finrank ℂ (ModularForm 𝒮ℒ 16) = 2 := by
  have h := ModularForm.dimension_level_one 16 ⟨8, rfl⟩
  have h' : Module.rank ℂ (ModularForm 𝒮ℒ 16) = 2 := by
    simpa [Nat.ModEq] using h
  have := Module.finrank_eq_of_rank_eq h'
  simpa using this


/-- In a one-dimensional space, two forms with the same nonzero constant term coincide. -/
theorem eq_of_finrank_one {k : ℤ} (hk : Module.finrank ℂ (ModularForm 𝒮ℒ k) = 1)
    (f g : ModularForm 𝒮ℒ k) (hf0 : (qExpansion 1 f).coeff 0 ≠ 0)
    (h0 : (qExpansion 1 f).coeff 0 = (qExpansion 1 g).coeff 0) : f = g := by
  have hf : f ≠ 0 := fun h => hf0 (by simp [h, qExpansion_zero])
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' f hf).mp hk g
  have this : (qExpansion 1 (c • (f : ℍ → ℂ))).coeff 0 = (qExpansion 1 g).coeff 0 := by
    rw [show (c • (f : ℍ → ℂ)) = g from by rw [← hc]; rfl]
  rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_smul,
    smul_eq_mul] at this
  rw [← h0] at this
  have hc1 : c = 1 := by
    have : c * (qExpansion 1 f).coeff 0 = 1 * (qExpansion 1 f).coeff 0 := by simpa using this
    exact mul_right_cancel₀ hf0 this
  subst hc1; simpa using hc

/-- Item 2. `E₄ * E₄ = E₈` as level-one modular forms of weight 8. -/
theorem E4_mul_E4 : ModularForm.mcast (by norm_num) (E₄.mul E₄) = E8 := by
  refine eq_of_finrank_one finrank_weight_eight _ _ ?_ ?_
  all_goals
    simp [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_mul,
      E_qExpansion_coeff_zero _ ⟨2, rfl⟩, E8, E_qExpansion_coeff_zero _ ⟨4, rfl⟩]





lemma coe_F16_vendored : (F16 : ℍ → ℂ) = (E₄ : ℍ → ℂ) ^ 4 := by
  rw [F16, ModularForm.coe_mcast, ModularForm.coe_pow]

lemma qExpansion_F16_vendored : qExpansion 1 F16 = (qExpansion 1 E₄) ^ 4 := by
  simp [F16, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

/-- Bernoulli numbers up to 16 from the recursion `sum_bernoulli'` (the kernel `decide` on
`bernoulli 16` is exponential). -/
lemma bp5_vendored : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, rfl⟩ (by norm_num)

lemma bp6_vendored : bernoulli' 6 = 1/42 := by
  have h := sum_bernoulli' 7
  norm_num [Finset.sum_range_succ, Nat.choose, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, bp5_vendored] at h
  linarith

lemma bp7_vendored : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd ⟨3, rfl⟩ (by norm_num)

lemma bp8_vendored : bernoulli' 8 = -1/30 := by
  have h := sum_bernoulli' 9
  norm_num [Finset.sum_range_succ, Nat.choose, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, bp5_vendored, bp6_vendored, bp7_vendored] at h
  linarith

lemma bp9_vendored : bernoulli' 9 = 0 := bernoulli'_eq_zero_of_odd ⟨4, rfl⟩ (by norm_num)

lemma bp10_vendored : bernoulli' 10 = 5/66 := by
  have h := sum_bernoulli' 11
  norm_num [Finset.sum_range_succ, Nat.choose, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, bp5_vendored, bp6_vendored, bp7_vendored, bp8_vendored, bp9_vendored] at h
  linarith

lemma bp11_vendored : bernoulli' 11 = 0 := bernoulli'_eq_zero_of_odd ⟨5, rfl⟩ (by norm_num)

lemma bp12_vendored : bernoulli' 12 = -691/2730 := by
  have h := sum_bernoulli' 13
  norm_num [Finset.sum_range_succ, Nat.choose, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, bp5_vendored, bp6_vendored, bp7_vendored, bp8_vendored, bp9_vendored, bp10_vendored, bp11_vendored] at h
  linarith

lemma bp13_vendored : bernoulli' 13 = 0 := bernoulli'_eq_zero_of_odd ⟨6, rfl⟩ (by norm_num)

lemma bp14_vendored : bernoulli' 14 = 7/6 := by
  have h := sum_bernoulli' 15
  norm_num [Finset.sum_range_succ, Nat.choose, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, bp5_vendored, bp6_vendored, bp7_vendored, bp8_vendored, bp9_vendored, bp10_vendored, bp11_vendored, bp12_vendored, bp13_vendored] at h
  linarith

lemma bp15_vendored : bernoulli' 15 = 0 := bernoulli'_eq_zero_of_odd ⟨7, rfl⟩ (by norm_num)

lemma bp16_vendored : bernoulli' 16 = -3617/510 := by
  have h := sum_bernoulli' 17
  norm_num [Finset.sum_range_succ, Nat.choose, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, bp5_vendored, bp6_vendored, bp7_vendored, bp8_vendored, bp9_vendored, bp10_vendored, bp11_vendored, bp12_vendored, bp13_vendored, bp14_vendored, bp15_vendored] at h
  linarith

lemma bernoulli_16_vendored : bernoulli 16 = -3617 / 510 := by
  have := bernoulli'_eq_bernoulli 16
  rw [bp16_vendored] at this
  norm_num at this
  linarith

lemma E16_coeff_zero_vendored : (qExpansion 1 E16).coeff 0 = 1 :=
  E_qExpansion_coeff_zero _ ⟨8, rfl⟩

lemma E16_coeff_one_vendored : (qExpansion 1 E16).coeff 1 = 16320 / 3617 := by
  rw [E16, E_qExpansion_coeff _ ⟨8, rfl⟩]
  norm_num [bernoulli_16_vendored]

lemma E4_cc_vendored : PowerSeries.constantCoeff (qExpansion 1 E₄) = 1 := by
  have := E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
  simpa using this

lemma F16_coeff_zero_vendored : (qExpansion 1 F16).coeff 0 = 1 := by
  rw [qExpansion_F16_vendored, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, E4_cc_vendored]
  simp

lemma F16_coeff_one_vendored : (qExpansion 1 F16).coeff 1 = 960 := by
  rw [qExpansion_F16_vendored]
  norm_num [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, E₄_qExpansion_coeff_one, E4_cc_vendored]


lemma Delta_coeff_zero_vendored : (qExpansion 1 ModularForm.discriminant).coeff 0 = 0 := by
  simpa using CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL

/-- Item 3 (pointwise form). With `c = 3456000 / 3617 ≠ 0`:
`E₄⁴ = E₁₆ + c · Δ · E₄`. Here `E₄⁴ − E₁₆` has zero constant term (a cusp form), and the cusp
component is `c · Δ E₄`. -/
theorem E4_pow_four_decomp_vendored (z : ℍ) :
    E₄ z ^ 4 = E16 z + (3456000 / 3617 : ℂ) * (ModularForm.discriminant z * E₄ z) := by
  set G : ModularForm 𝒮ℒ 16 := F16 - E16 with hGdef
  have hG0 : (qExpansion 1 G).coeff 0 = 0 := by
    rw [hGdef, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      map_sub, F16_coeff_zero_vendored, E16_coeff_zero_vendored, sub_self]
  have hG1 : (qExpansion 1 G).coeff 1 = 3456000 / 3617 := by
    rw [hGdef, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      map_sub, F16_coeff_one_vendored, E16_coeff_one_vendored]
    norm_num
  set H := CuspForm.discriminantEquiv (ModularForm.toCuspForm G hG0) with hH
  set H' : ModularForm 𝒮ℒ 4 := ModularForm.mcast (by norm_num) H with hH'
  have hfin4 : Module.finrank ℂ (ModularForm 𝒮ℒ 4) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp levelOne_weight_four_rank_one
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' E₄ (E_ne_zero _ ⟨2, rfl⟩)).mp hfin4 H'
  have hq := ModularForm.qExpansion_eq_qExpansion_discriminant_mul G hG0
  have hqH : qExpansion 1 H = c • qExpansion 1 (E₄ : ℍ → ℂ) := by
    have : qExpansion 1 (H' : ℍ → ℂ) = qExpansion 1 (c • (E₄ : ℍ → ℂ)) := by
      rw [show (c • (E₄ : ℍ → ℂ)) = H' from by rw [← hc]; rfl]
    rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL] at this
    exact this
  have hc_val : c = 3456000 / 3617 := by
    have h1 := congrArg (fun p => PowerSeries.coeff 1 p) hq
    rw [hqH] at h1
    simp only [hG1, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_smul,
      smul_eq_mul, Finset.sum_cons, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      Finset.sum_map, Function.Embedding.coe_prodMap, Prod.map_apply,
      Function.Embedding.coeFn_mk, Function.Embedding.refl_apply, zero_mul, zero_add, one_mul,
      Delta_coeff_zero_vendored, discriminant_qExpansion_coeff_one,
      E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩] at h1
    rw [mul_one] at h1
    exact h1.symm_vendored
  have hpt : G z = ModularForm.discriminant z * H z := by
    exact (ModularForm.discriminant_mul_discriminantEquiv_apply (ModularForm.toCuspForm G hG0) z).symm_vendored
  have hHz : H z = c * E₄ z := by
    have : H' z = c * E₄ z := by rw [← hc]; rfl
    exact this
  have hGz : G z = E₄ z ^ 4 - E16 z := by
    have : G z = F16 z - E16 z := rfl
    rw [this, show F16 z = E₄ z ^ 4 from by simpa using congrFun coe_F16_vendored z]
  rw [hc_val] at hHz
  have := hpt
  rw [hGz, hHz] at this
  linear_combination this


/-! ### Item 4: the divisor-sum convolution identity -/

lemma bernoulli_4_vendored : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]; exact bernoulli'_four

lemma bernoulli_8_vendored : bernoulli 8 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]; exact bp8_vendored






lemma coeff_B3_vendored (n : ℕ) : PowerSeries.coeff n B3 = (ArithmeticFunction.sigma 3 n : ℂ) := by
  simp [B3]

lemma coeff_B7_vendored (n : ℕ) : PowerSeries.coeff n B7 = (ArithmeticFunction.sigma 7 n : ℂ) := by
  simp [B7]

lemma qExpansion_E4_eq_vendored : qExpansion 1 E₄ = 1 + PowerSeries.C 240 * B3 := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [B3, E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩]
  · rw [map_add, PowerSeries.coeff_C_mul, B3, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      if_neg hn.ne', E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩, if_neg hn.ne']
    norm_num [bernoulli_4_vendored]

lemma qExpansion_E8_eq_vendored : qExpansion 1 E8 = 1 + PowerSeries.C 480 * B7 := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [B7, E8, E_qExpansion_coeff_zero (k := 8) (by norm_num) ⟨4, rfl⟩]
  · rw [map_add, PowerSeries.coeff_C_mul, B7, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      if_neg hn.ne', E8, E_qExpansion_coeff (k := 8) (by norm_num) ⟨4, rfl⟩, if_neg hn.ne']
    norm_num [bernoulli_8_vendored]

lemma coeff_B3_mul_vendored (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (B3 * B3) =
      ∑ m ∈ Finset.Ioo 0 n, (ArithmeticFunction.sigma 3 m : ℂ) * ArithmeticFunction.sigma 3 (n - m) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [B3, PowerSeries.coeff_mk]
  symm_vendored
  apply Finset.sum_subset
  · intro m hm; simp only [Finset.mem_Ioo, Finset.mem_range] at hm ⊢; omega
  · intro m hm hm'
    simp only [Finset.mem_Ioo, Finset.mem_range, not_and, not_lt] at hm hm'
    have : m = 0 ∨ m = n := by omega
    rcases this with rfl | rfl <;> simp

/-- Item 4. For `n ≥ 1`: `σ₇(n) = σ₃(n) + 120 ∑_{m=1}^{n-1} σ₃(m) σ₃(n-m)`. -/
theorem sigma7_convolution_vendored (n : ℕ) (hn : 1 ≤ n) :
    ArithmeticFunction.sigma 7 n = ArithmeticFunction.sigma 3 n +
      120 * ∑ m ∈ Finset.Ioo 0 n, ArithmeticFunction.sigma 3 m * ArithmeticFunction.sigma 3 (n - m) := by
  have h := congrArg (fun f : ModularForm 𝒮ℒ 8 => qExpansion 1 f) E4_mul_E4
  simp only [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos
    one_mem_strictPeriods_SL] at h
  rw [qExpansion_E4_eq_vendored, qExpansion_E8_eq_vendored] at h
  have h2 := congrArg (PowerSeries.coeff n) h
  have e : (1 + PowerSeries.C (240 : ℂ) * B3) * (1 + PowerSeries.C 240 * B3) =
      1 + PowerSeries.C 480 * B3 + PowerSeries.C 57600 * (B3 * B3) := by
    have : (PowerSeries.C (480 : ℂ)) = PowerSeries.C 240 + PowerSeries.C 240 := by
      rw [← map_add]; norm_num
    have h57 : (PowerSeries.C (57600 : ℂ)) = PowerSeries.C 240 * PowerSeries.C 240 := by
      rw [← map_mul]; norm_num
    rw [this, h57]; ring
  rw [e] at h2
  have hn0 : n ≠ 0 := by omega
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg hn0, coeff_B7_vendored,
    coeff_B3_vendored, zero_add] at h2
  have h3 := coeff_B3_mul_vendored n hn
  rw [h3] at h2
  have h4 : (ArithmeticFunction.sigma 7 n : ℂ) = ArithmeticFunction.sigma 3 n +
      120 * ∑ m ∈ Finset.Ioo 0 n, (ArithmeticFunction.sigma 3 m : ℂ) * ArithmeticFunction.sigma 3 (n - m) := by
    have h480 : (480 : ℂ) * ArithmeticFunction.sigma 7 n = 480 * (ArithmeticFunction.sigma 3 n +
      120 * ∑ m ∈ Finset.Ioo 0 n, (ArithmeticFunction.sigma 3 m : ℂ) *
        ArithmeticFunction.sigma 3 (n - m)) := by
      linear_combination -h2
    exact mul_left_cancel₀ (by norm_num) h480
  exact_mod_cast h4


/-- Item 2, pointwise: `E₄² = E₈` (pure Eisenstein, no cusp component). -/
theorem E4_sq_eq_E8_vendored (z : ℍ) : E₄ z ^ 2 = E8 z := by
  have := congrArg (fun f : ModularForm 𝒮ℒ 8 => f z) E4_mul_E4
  rw [pow_two]
  exact this

/-- Item 3, existential form: `E₄⁴ = E₁₆ + c·Δ·E₄` with `c ≠ 0`; in particular `E₄⁴ ≠ E₁₆`
and the cusp component is nonzero. The value is `c = 3456000/3617 = 960 - 16320/3617`. -/
theorem E4_pow_four_cusp_component_vendored :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℍ,
      E₄ z ^ 4 = E16 z + c * (ModularForm.discriminant z * E₄ z) :=
  ⟨3456000 / 3617, by norm_num, E4_pow_four_decomp_vendored⟩

end RH.Doubling

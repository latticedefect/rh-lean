import Vendor.Whole.Dec18.TurokCmHartnollMp.Rank24Params

/-!
# The weight-24 cusp forms: two holes at 2 over `ℚ(√144169)`

`S₂₄` is the first level-one cusp space of dimension 2, so its Hecke eigenforms are not fixed by dimension. Mathlib's
Sturm bound fixes a weight-24 cusp form by its `q¹`- and `q²`-coefficients (`eq_of_coeff_one_two`). Mathlib's
`ΔE₄³ = q + 696q² + 162252q³ + 12831808q⁴ + ⋯` and `ΔE₆² = q − 1032q² + 245196q³ + 10965568q⁴ + ⋯` (`g1`, `g2`) span
it (`eq_comb`). So every form in it has `a(4) = 1080·a(2) + 12080128·a(1)` (`coeff_four`).

**The two eigenforms.** A normalised Hecke eigenform satisfies `a(4) = a(2)² − 2²³`; that is Hecke theory, which Mathlib
does not have. On `S₂₄` with `a(1) = 1` this relation holds iff `a(2)² − 1080·a(2) − 20468736 = 0`, i.e.
`a(2) = 540 ± 12√144169` (`hecke_two_iff`). Exactly two normalised forms satisfy it (`eigen_exists`, `eigen_unique`),
and neither has rational `a(2)` (`no_rational_root`): the Hecke field is `ℚ(√144169)`.

**The holes.** Both eigenvalues give over-extremal holes at `q = 2²³` (`holes_two`), from the integer pair
`a + b = 1080`, `ab = −20468736` by `RH.Rank24Params.pair_over_iff`: Ramanujan at 2 for both forms.

On the ladder, `Δ₂₃` has weights `±23/2`. These are not integers, so `Δ₂₃` is not a block of a rank-24 parameter.
`Δ₂₃[2]` has weights `±12, ±11` and fits rank 32.
-/

set_option autoImplicit false

namespace RH.Weight24

open Finset Complex UpperHalfPlane ModularForm RH.Rank24Ladder
open scoped MatrixGroups ArithmeticFunction.sigma Real

noncomputable section

/-! ## 1. `E₄`, `E₆` and their products to `q³` -/

theorem E4_coeff {m : ℕ} (hm : m ≠ 0) : (qExpansion 1 E₄).coeff m = 240 * (σ 3 m : ℂ) := by
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩, if_neg hm, bernoulli_values.2.1]
  push_cast
  norm_num

theorem E6_coeff {m : ℕ} (hm : m ≠ 0) : (qExpansion 1 E₆).coeff m = -504 * (σ 5 m : ℂ) := by
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨3, rfl⟩, if_neg hm, bernoulli_values.2.2.1]
  push_cast
  norm_num

/-- `E₄ = 1 + 240q + 2160q² + 6720q³ + ⋯`. -/
theorem E4_coeffs :
    (qExpansion 1 E₄).coeff 0 = 1 ∧ (qExpansion 1 E₄).coeff 1 = 240 ∧ (qExpansion 1 E₄).coeff 2 = 2160 ∧
      (qExpansion 1 E₄).coeff 3 = 6720 := by
  refine ⟨E4_coeff_zero, E4_coeff_one, ?_, ?_⟩
  · rw [E4_coeff two_ne_zero, sigma_prime Nat.prime_two]; norm_num
  · rw [E4_coeff three_ne_zero, sigma_prime Nat.prime_three]; norm_num

/-- `E₆ = 1 − 504q − 16632q² − 122976q³ + ⋯`. -/
theorem E6_coeffs :
    (qExpansion 1 E₆).coeff 0 = 1 ∧ (qExpansion 1 E₆).coeff 1 = -504 ∧ (qExpansion 1 E₆).coeff 2 = -16632 ∧
      (qExpansion 1 E₆).coeff 3 = -122976 := by
  refine ⟨E6_coeff_zero, E6_coeff_one, ?_, ?_⟩
  · rw [E6_coeff two_ne_zero, sigma_prime Nat.prime_two]; norm_num
  · rw [E6_coeff three_ne_zero, sigma_prime Nat.prime_three]; norm_num

/-- The coefficients of a product to `q³`. -/
theorem mul_coeffs {a b : ℤ} (F : ModularForm 𝒮ℒ a) (G : ModularForm 𝒮ℒ b) :
    (qExpansion 1 (F.mul G)).coeff 0 = (qExpansion 1 F).coeff 0 * (qExpansion 1 G).coeff 0 ∧
      (qExpansion 1 (F.mul G)).coeff 1 =
        (qExpansion 1 F).coeff 0 * (qExpansion 1 G).coeff 1 + (qExpansion 1 F).coeff 1 * (qExpansion 1 G).coeff 0 ∧
      (qExpansion 1 (F.mul G)).coeff 2 =
        (qExpansion 1 F).coeff 0 * (qExpansion 1 G).coeff 2 + (qExpansion 1 F).coeff 1 * (qExpansion 1 G).coeff 1 +
          (qExpansion 1 F).coeff 2 * (qExpansion 1 G).coeff 0 ∧
      (qExpansion 1 (F.mul G)).coeff 3 =
        (qExpansion 1 F).coeff 0 * (qExpansion 1 G).coeff 3 + (qExpansion 1 F).coeff 1 * (qExpansion 1 G).coeff 2 +
          (qExpansion 1 F).coeff 2 * (qExpansion 1 G).coeff 1 + (qExpansion 1 F).coeff 3 * (qExpansion 1 G).coeff 0 := by
  rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;> simp [sum_range_succ]

/-- `E₄² = 1 + 480q + 61920q² + 1050240q³ + ⋯`. -/
theorem E4sq_coeffs :
    (qExpansion 1 (E₄.mul E₄)).coeff 0 = 1 ∧ (qExpansion 1 (E₄.mul E₄)).coeff 1 = 480 ∧
      (qExpansion 1 (E₄.mul E₄)).coeff 2 = 61920 ∧ (qExpansion 1 (E₄.mul E₄)).coeff 3 = 1050240 := by
  obtain ⟨m0, m1, m2, m3⟩ := mul_coeffs E₄ E₄
  obtain ⟨e0, e1, e2, e3⟩ := E4_coeffs
  rw [m0, m1, m2, m3, e0, e1, e2, e3]
  norm_num

/-- `E₄³ = 1 + 720q + 179280q² + 16954560q³ + ⋯`. -/
theorem E4cube_coeffs :
    (qExpansion 1 (E₄.mul (E₄.mul E₄))).coeff 0 = 1 ∧ (qExpansion 1 (E₄.mul (E₄.mul E₄))).coeff 1 = 720 ∧
      (qExpansion 1 (E₄.mul (E₄.mul E₄))).coeff 2 = 179280 ∧
      (qExpansion 1 (E₄.mul (E₄.mul E₄))).coeff 3 = 16954560 := by
  obtain ⟨m0, m1, m2, m3⟩ := mul_coeffs E₄ (E₄.mul E₄)
  obtain ⟨e0, e1, e2, e3⟩ := E4_coeffs
  obtain ⟨s0, s1, s2, s3⟩ := E4sq_coeffs
  rw [m0, m1, m2, m3, e0, e1, e2, e3, s0, s1, s2, s3]
  norm_num

/-- `E₆² = 1 − 1008q + 220752q² + 16519104q³ + ⋯`. -/
theorem E6sq_coeffs :
    (qExpansion 1 (E₆.mul E₆)).coeff 0 = 1 ∧ (qExpansion 1 (E₆.mul E₆)).coeff 1 = -1008 ∧
      (qExpansion 1 (E₆.mul E₆)).coeff 2 = 220752 ∧ (qExpansion 1 (E₆.mul E₆)).coeff 3 = 16519104 := by
  obtain ⟨m0, m1, m2, m3⟩ := mul_coeffs E₆ E₆
  obtain ⟨e0, e1, e2, e3⟩ := E6_coeffs
  rw [m0, m1, m2, m3, e0, e1, e2, e3]
  norm_num

/-! ## 2. `ΔE₄³` and `ΔE₆²` -/

/-- `ΔE₄³`, a cusp form of weight 24. -/
abbrev g1 : CuspForm 𝒮ℒ 24 := CuspForm.ofMulDiscriminant (k := 24) (E₄.mul (E₄.mul E₄))

/-- `ΔE₆²`, a cusp form of weight 24. -/
abbrev g2 : CuspForm 𝒮ℒ 24 := CuspForm.ofMulDiscriminant (k := 24) (E₆.mul E₆)

/-- The coefficients of `Δg` to `q⁴`, from `τ(1), …, τ(4) = 1, −24, 252, −1472`. -/
theorem ofMulDiscriminant_coeffs {k : ℤ} (g : ModularForm 𝒮ℒ (k - 12)) :
    (qExpansion 1 (CuspForm.ofMulDiscriminant g)).coeff 1 = (qExpansion 1 g).coeff 0 ∧
      (qExpansion 1 (CuspForm.ofMulDiscriminant g)).coeff 2 = (qExpansion 1 g).coeff 1 - 24 * (qExpansion 1 g).coeff 0 ∧
      (qExpansion 1 (CuspForm.ofMulDiscriminant g)).coeff 3 =
        (qExpansion 1 g).coeff 2 - 24 * (qExpansion 1 g).coeff 1 + 252 * (qExpansion 1 g).coeff 0 ∧
      (qExpansion 1 (CuspForm.ofMulDiscriminant g)).coeff 4 =
        (qExpansion 1 g).coeff 3 - 24 * (qExpansion 1 g).coeff 2 + 252 * (qExpansion 1 g).coeff 1 -
          1472 * (qExpansion 1 g).coeff 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [ofMulDiscriminant_coeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;>
    simp [sum_range_succ, tau_zero, RH.LeechLock.tau_one, RH.LeechLock.tau_two, RH.LeechLock.tau_three,
      RH.LeechLock.tau_four] <;>
    ring

/-- `ΔE₄³ = q + 696q² + 162252q³ + 12831808q⁴ + ⋯`. -/
theorem g1_coeffs :
    (qExpansion 1 g1).coeff 1 = 1 ∧ (qExpansion 1 g1).coeff 2 = 696 ∧ (qExpansion 1 g1).coeff 3 = 162252 ∧
      (qExpansion 1 g1).coeff 4 = 12831808 := by
  obtain ⟨d1, d2, d3, d4⟩ := ofMulDiscriminant_coeffs (k := 24) (E₄.mul (E₄.mul E₄))
  obtain ⟨c0, c1, c2, c3⟩ := E4cube_coeffs
  rw [d1, d2, d3, d4, c0, c1, c2, c3]
  norm_num

/-- `ΔE₆² = q − 1032q² + 245196q³ + 10965568q⁴ + ⋯`. -/
theorem g2_coeffs :
    (qExpansion 1 g2).coeff 1 = 1 ∧ (qExpansion 1 g2).coeff 2 = -1032 ∧ (qExpansion 1 g2).coeff 3 = 245196 ∧
      (qExpansion 1 g2).coeff 4 = 10965568 := by
  obtain ⟨d1, d2, d3, d4⟩ := ofMulDiscriminant_coeffs (k := 24) (E₆.mul E₆)
  obtain ⟨c0, c1, c2, c3⟩ := E6sq_coeffs
  rw [d1, d2, d3, d4, c0, c1, c2, c3]
  norm_num

/-! ## 3. `S₂₄` is fixed by `a(1)`, `a(2)` -/

/-- **Sturm at weight 24**: two cusp forms of weight 24 with the same `q¹`- and `q²`-coefficients are equal. -/
theorem eq_of_coeff_one_two (f g : CuspForm 𝒮ℒ 24) (h1 : (qExpansion 1 f).coeff 1 = (qExpansion 1 g).coeff 1)
    (h2 : (qExpansion 1 f).coeff 2 = (qExpansion 1 g).coeff 2) : f = g := by
  have hq : qExpansion 1 ⇑(ModularFormClass.modularForm (f - g)) = qExpansion 1 f - qExpansion 1 g := by
    rw [show (⇑(ModularFormClass.modularForm (f - g)) : ℍ → ℂ) = ⇑f - ⇑g from rfl]
    exact ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f g
  have hz : ModularFormClass.modularForm (f - g) = 0 := by
    apply ModularForm.sturm_bound_levelOne
    rw [hq]
    refine lt_of_lt_of_le ?_ (PowerSeries.nat_le_order _ 3 ?_)
    · show ((2 : ℕ) : ℕ∞) < ((3 : ℕ) : ℕ∞)
      exact_mod_cast (by norm_num : 2 < 3)
    · intro i hi
      interval_cases i
      · rw [map_sub, CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL,
          CuspFormClass.qExpansion_coeff_zero g one_pos one_mem_strictPeriods_SL, sub_self]
      · rw [map_sub, h1, sub_self]
      · rw [map_sub, h2, sub_self]
  ext z
  have := congrArg (fun F : ModularForm 𝒮ℒ 24 => F z) hz
  simpa [sub_eq_zero] using this

/-- The `q`-expansion of `αg + βh` is `α·qExp g + β·qExp h`. -/
theorem qExpansion_comb (α β : ℂ) (g h : CuspForm 𝒮ℒ 24) :
    qExpansion 1 ⇑(α • g + β • h) = α • qExpansion 1 g + β • qExpansion 1 h := by
  rw [show (⇑(α • g + β • h) : ℍ → ℂ) = ⇑(α • g) + ⇑(β • h) from rfl,
    ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL (α • g) (β • h),
    show (⇑(α • g) : ℍ → ℂ) = α • ⇑g from rfl, show (⇑(β • h) : ℍ → ℂ) = β • ⇑h from rfl,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL α g,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL β h]

/-- The coefficients of `αΔE₄³ + βΔE₆²`. -/
theorem comb_coeffs (α β : ℂ) :
    (qExpansion 1 ⇑(α • g1 + β • g2)).coeff 1 = α + β ∧
      (qExpansion 1 ⇑(α • g1 + β • g2)).coeff 2 = 696 * α - 1032 * β ∧
      (qExpansion 1 ⇑(α • g1 + β • g2)).coeff 4 = 12831808 * α + 10965568 * β := by
  obtain ⟨a1, a2, -, a4⟩ := g1_coeffs
  obtain ⟨b1, b2, -, b4⟩ := g2_coeffs
  rw [qExpansion_comb]
  simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul, a1, a2, a4, b1, b2, b4]
  refine ⟨by ring, by ring, by ring⟩

/-- **`ΔE₄³` and `ΔE₆²` span `S₂₄`**: `f = αΔE₄³ + βΔE₆²` with `α = (1032a(1) + a(2))/1728`,
`β = (696a(1) − a(2))/1728`. -/
theorem eq_comb (f : CuspForm 𝒮ℒ 24) :
    f = ((1032 * (qExpansion 1 f).coeff 1 + (qExpansion 1 f).coeff 2) / 1728) • g1 +
      ((696 * (qExpansion 1 f).coeff 1 - (qExpansion 1 f).coeff 2) / 1728) • g2 := by
  obtain ⟨c1, c2, -⟩ := comb_coeffs ((1032 * (qExpansion 1 f).coeff 1 + (qExpansion 1 f).coeff 2) / 1728)
    ((696 * (qExpansion 1 f).coeff 1 - (qExpansion 1 f).coeff 2) / 1728)
  apply eq_of_coeff_one_two
  · rw [c1]; ring
  · rw [c2]; ring

/-- **On `S₂₄`, `a(4) = 1080·a(2) + 12080128·a(1)`.** -/
theorem coeff_four (f : CuspForm 𝒮ℒ 24) :
    (qExpansion 1 f).coeff 4 = 1080 * (qExpansion 1 f).coeff 2 + 12080128 * (qExpansion 1 f).coeff 1 := by
  obtain ⟨-, -, c4⟩ := comb_coeffs ((1032 * (qExpansion 1 f).coeff 1 + (qExpansion 1 f).coeff 2) / 1728)
    ((696 * (qExpansion 1 f).coeff 1 - (qExpansion 1 f).coeff 2) / 1728)
  have hf := eq_comb f
  have h4 : (qExpansion 1 f).coeff 4 = (qExpansion 1 ⇑(((1032 * (qExpansion 1 f).coeff 1 + (qExpansion 1 f).coeff 2) /
      1728) • g1 + ((696 * (qExpansion 1 f).coeff 1 - (qExpansion 1 f).coeff 2) / 1728) • g2)).coeff 4 := by
    conv_lhs => rw [hf]
  rw [h4, c4]
  ring

/-! ## 4. The two eigenforms -/

/-- `a₊ = 540 + 12√144169`. -/
def aPlus : ℝ := 540 + 12 * √144169

/-- `a₋ = 540 − 12√144169`. -/
def aMinus : ℝ := 540 - 12 * √144169

theorem sqrt144169_sq : √(144169 : ℝ) ^ 2 = 144169 := Real.sq_sqrt (by norm_num)

/-- `a₊ + a₋ = 1080` and `a₊a₋ = −20468736`. -/
theorem aPlus_aMinus : aPlus + aMinus = 1080 ∧ aPlus * aMinus = -20468736 := by
  refine ⟨by unfold aPlus aMinus; ring, ?_⟩
  have : aPlus * aMinus = 540 ^ 2 - 144 * √(144169 : ℝ) ^ 2 := by unfold aPlus aMinus; ring
  rw [this, sqrt144169_sq]
  norm_num

/-- `z² − 1080z − 20468736 = (z − a₊)(z − a₋)`. -/
theorem quad_factor (z : ℂ) : z ^ 2 - 1080 * z - 20468736 = (z - aPlus) * (z - aMinus) := by
  have h := aPlus_aMinus
  have hs : ((aPlus : ℂ) + aMinus) = 1080 := by exact_mod_cast h.1
  have hp : ((aPlus : ℂ) * aMinus) = -20468736 := by exact_mod_cast h.2
  linear_combination z * hs - hp

/-- **The Hecke relation at 2 on `S₂₄`**: a normalised `f` has `a(4) = a(2)² − 2²³` iff
`a(2)² − 1080·a(2) − 20468736 = 0`, iff `a(2) = 540 ± 12√144169`. -/
theorem hecke_two_iff (f : CuspForm 𝒮ℒ 24) (h1 : (qExpansion 1 f).coeff 1 = 1) :
    ((qExpansion 1 f).coeff 4 = (qExpansion 1 f).coeff 2 ^ 2 - 2 ^ 23 ↔
      (qExpansion 1 f).coeff 2 ^ 2 - 1080 * (qExpansion 1 f).coeff 2 - 20468736 = 0) ∧
    ((qExpansion 1 f).coeff 2 ^ 2 - 1080 * (qExpansion 1 f).coeff 2 - 20468736 = 0 ↔
      (qExpansion 1 f).coeff 2 = aPlus ∨ (qExpansion 1 f).coeff 2 = aMinus) := by
  refine ⟨?_, ?_⟩
  · rw [coeff_four, h1]
    constructor <;> intro h <;> linear_combination (-1 : ℂ) * h
  · rw [quad_factor, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **The two eigenforms exist**: for `s = a₊, a₋` the form `((1032 + s)ΔE₄³ + (696 − s)ΔE₆²)/1728` is normalised,
has `a(2) = s` and satisfies the Hecke relation at 2. -/
theorem eigen_exists (s : ℝ) (hs : s = aPlus ∨ s = aMinus) :
    ∃ f : CuspForm 𝒮ℒ 24, (qExpansion 1 f).coeff 1 = 1 ∧ (qExpansion 1 f).coeff 2 = s ∧
      (qExpansion 1 f).coeff 4 = (qExpansion 1 f).coeff 2 ^ 2 - 2 ^ 23 := by
  obtain ⟨c1, c2, -⟩ := comb_coeffs ((1032 + s) / 1728) ((696 - s) / 1728)
  have e1 : (qExpansion 1 ⇑(((1032 + (s : ℂ)) / 1728) • g1 + ((696 - (s : ℂ)) / 1728) • g2)).coeff 1 = 1 := by
    rw [c1]; ring
  have e2 : (qExpansion 1 ⇑(((1032 + (s : ℂ)) / 1728) • g1 + ((696 - (s : ℂ)) / 1728) • g2)).coeff 2 = s := by
    rw [c2]; ring
  refine ⟨_, e1, e2, ?_⟩
  refine ((hecke_two_iff _ e1).1).2 (((hecke_two_iff _ e1).2).2 ?_)
  rw [e2]
  rcases hs with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **And they are the only two**: a normalised `f ∈ S₂₄` with the Hecke relation at 2 is fixed by its `a(2) = a±`. -/
theorem eigen_unique (f g : CuspForm 𝒮ℒ 24) (hf : (qExpansion 1 f).coeff 1 = 1) (hg : (qExpansion 1 g).coeff 1 = 1)
    (h2 : (qExpansion 1 f).coeff 2 = (qExpansion 1 g).coeff 2) : f = g :=
  eq_of_coeff_one_two f g (by rw [hf, hg]) h2

/-- `144169` is not a square (`379² < 144169 < 380²`). -/
theorem not_square : ¬ IsSquare (144169 : ℕ) := by
  rintro ⟨r, hr⟩
  have h1 : r < 380 := by nlinarith
  have h2 : 379 < r := by nlinarith
  omega

/-- **No rational root**: `a(2)` of a weight-24 eigenform is not rational, so the Hecke field is `ℚ(√144169)`. -/
theorem no_rational_root (r : ℚ) : (r : ℂ) ^ 2 - 1080 * r - 20468736 ≠ 0 := by
  intro h
  have hR : ((r : ℝ) - 540) ^ 2 = 144 * 144169 := by
    have : ((r : ℝ) : ℂ) ^ 2 - 1080 * ((r : ℝ) : ℂ) - 20468736 = 0 := by exact_mod_cast h
    have h' : (r : ℝ) ^ 2 - 1080 * (r : ℝ) - 20468736 = 0 := by exact_mod_cast this
    linear_combination h'
  have hirr : Irrational √(144169 : ℝ) := by
    have := irrational_sqrt_natCast_iff.2 not_square
    exact_mod_cast this
  have habs : √(144169 : ℝ) = |((r : ℝ) - 540) / 12| := by
    rw [← Real.sqrt_sq_eq_abs, div_pow, hR]
    norm_num
  apply hirr
  refine ⟨|((r : ℚ) - 540) / 12|, ?_⟩
  rw [habs]
  push_cast
  ring_nf

/-! ## 5. The two holes at 2 -/

/-- **Both weight-24 eigenforms are over-extremal holes at `q = 2²³`** (Ramanujan at 2 for both): from
`a₊ + a₋ = 1080`, `a₊a₋ = −20468736` by `RH.Rank24Params.pair_over_iff`. -/
theorem holes_two :
    (∀ r : ℝ, RH.HeckeHoles.kerrDelta (aPlus / 4) (√((2 : ℝ) ^ 23) / 2) r ≠ 0) ∧
      ∀ r : ℝ, RH.HeckeHoles.kerrDelta (aMinus / 4) (√((2 : ℝ) ^ 23) / 2) r ≠ 0 := by
  obtain ⟨hs, hp⟩ := aPlus_aMinus
  have hsq : aPlus ^ 2 + aMinus ^ 2 = (aPlus + aMinus) ^ 2 - 2 * (aPlus * aMinus) := by ring
  have h := (RH.Rank24Params.pair_over_iff (a := aPlus) (b := aMinus) (q := (2 : ℝ) ^ 23)).2
    ⟨by rw [hs, hp]; norm_num, by rw [hsq, hs, hp]; norm_num⟩
  exact ⟨(RH.HeckeHoles.hole_no_horizon_iff (by positivity) _).2 h.1,
    (RH.HeckeHoles.hole_no_horizon_iff (by positivity) _).2 h.2⟩

/-! ## 6. The seam -/

/-- **The weight-24 eigenforms as holes.**
- `S₂₄` is spanned by `ΔE₄³` and `ΔE₆²`, and on it `a(4) = 1080·a(2) + 12080128·a(1)`.
- A normalised form satisfies the Hecke relation at 2 iff `a(2) = 540 ± 12√144169`.
- Each of the two values is the `a(2)` of a normalised form satisfying the relation, unique by `a(2)`.
- No rational `a(2)` satisfies it.
- Both are over-extremal holes at `q = 2²³`. -/
theorem weight24 :
    (∀ f : CuspForm 𝒮ℒ 24, f = ((1032 * (qExpansion 1 f).coeff 1 + (qExpansion 1 f).coeff 2) / 1728) • g1 +
      ((696 * (qExpansion 1 f).coeff 1 - (qExpansion 1 f).coeff 2) / 1728) • g2) ∧
    (∀ f : CuspForm 𝒮ℒ 24,
      (qExpansion 1 f).coeff 4 = 1080 * (qExpansion 1 f).coeff 2 + 12080128 * (qExpansion 1 f).coeff 1) ∧
    (∀ f : CuspForm 𝒮ℒ 24, (qExpansion 1 f).coeff 1 = 1 →
      ((qExpansion 1 f).coeff 4 = (qExpansion 1 f).coeff 2 ^ 2 - 2 ^ 23 ↔
        (qExpansion 1 f).coeff 2 = aPlus ∨ (qExpansion 1 f).coeff 2 = aMinus)) ∧
    (∀ s : ℝ, s = aPlus ∨ s = aMinus → ∃ f : CuspForm 𝒮ℒ 24, (qExpansion 1 f).coeff 1 = 1 ∧
      (qExpansion 1 f).coeff 2 = s ∧ (qExpansion 1 f).coeff 4 = (qExpansion 1 f).coeff 2 ^ 2 - 2 ^ 23) ∧
    (∀ r : ℚ, (r : ℂ) ^ 2 - 1080 * r - 20468736 ≠ 0) ∧
    ((∀ r : ℝ, RH.HeckeHoles.kerrDelta (aPlus / 4) (√((2 : ℝ) ^ 23) / 2) r ≠ 0) ∧
      ∀ r : ℝ, RH.HeckeHoles.kerrDelta (aMinus / 4) (√((2 : ℝ) ^ 23) / 2) r ≠ 0) :=
  ⟨eq_comb, coeff_four, fun f h1 => (hecke_two_iff f h1).1.trans (hecke_two_iff f h1).2, eigen_exists,
    no_rational_root, holes_two⟩

end

end RH.Weight24

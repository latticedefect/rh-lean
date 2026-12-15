-- MOVED from intake/raw/plans_2026-11-20/golden_rungs/GoldenRungs.lean@b75b7a677 (whole file, raw).
-- rh-lean's own (2026-11-20). Intake only: not built, not sealed, not in the DAG.
-- Compile (repository root): sh intake/raw/plans_2026-11-20/golden_rungs/build.sh
import Vendor.Whole.Nov18.H4Fold.H4FoldClock
import Vendor.Whole.Nov08.GoldenResidue
import Definitions.Def_RH_Tower_FillM8
import Definitions.Def_RH_Thesis_Hadamard
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Theorems.Thm_RH_LevelThree_Band_Wire_weilForm_nonneg_of_le_seven_halves

set_option autoImplicit false

/-!
# The golden step as a compression in nats

One step by the golden ratio `φ` compresses one sheet by `log φ` nats (one rung) and stretches its Galois twin by the
same. §1 is compression in nats for real ratios and sequences. §2–§3 read the rungs on the golden field (units of
`𝓞 ℚ(√5)`), on `ℤ[φ]` in the coordinates `Z2`, and on `E₈` through Moxness's fold and the clock. §4 is the zero pairs:
the boost `(Re ρ − ½) log x` and the door "a zero whose boost is a whole number of golden rungs is on the line".
§5 is the Hecke walk at 2 on the golden sector of a Brandt matrix, with level 23. §6 is the fold matrix's determinant,
four rungs. §7 is the Weil form as the clock's fold on the levels `1 < x ≤ 7/2`.
-/

namespace RH.GoldenRungs

open Real Matrix

/-! ## §1 Compression in nats -/

/-- The compression of a ratio `κ`, in nats: `−log κ`. On the golden-rung route: the unit in which every step below is
measured (one golden rung is `log φ` nats). -/
noncomputable def compression (κ : ℝ) : ℝ := -Real.log κ

/-- `n` steps by `φ⁻¹` compress by `n log φ` nats. On the golden-rung route: the rung is `log φ`. -/
theorem compression_inv_pow (n : ℕ) : compression (goldenRatio⁻¹ ^ n) = n * Real.log goldenRatio := by
  rw [compression, Real.log_pow, Real.log_inv]; ring

/-- The same with an integer power: `compression (φ ^ (−n)) = n log φ`. On the golden-rung route. -/
theorem compression_zpow_neg (n : ℕ) :
    compression (goldenRatio ^ (-(n : ℤ))) = n * Real.log goldenRatio := by
  rw [compression, Real.log_zpow]; push_cast; ring

/-- For `0 ≤ B ≤ A`: `B ≤ e^{−c} A` exactly when `B = 0` or the compression from `A` to `B` is at least `c` nats,
`c ≤ log A − log B`. On the golden-rung route: a contraction by `e^{−c}` is a compression by `c` nats. -/
theorem contract_iff_log {A B c : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) :
    B ≤ Real.exp (-c) * A ↔ (B = 0 ∨ c ≤ Real.log A - Real.log B) := by
  constructor
  · intro h
    rcases eq_or_lt_of_le hB with hB0 | hBpos
    · exact Or.inl hB0.symm
    · right
      have hA : 0 < A := hBpos.trans_le hBA
      have h1 := Real.log_le_log hBpos h
      rw [Real.log_mul (Real.exp_pos _).ne' hA.ne', Real.log_exp] at h1
      linarith
  · rintro (h0 | hc)
    · rw [h0]; exact mul_nonneg (Real.exp_pos _).le (hB.trans hBA)
    · rcases eq_or_lt_of_le hB with hB0 | hBpos
      · rw [← hB0]; exact mul_nonneg (Real.exp_pos _).le (hB.trans hBA)
      · have hA : 0 < A := hBpos.trans_le hBA
        have : Real.log B ≤ Real.log (Real.exp (-c) * A) := by
          rw [Real.log_mul (Real.exp_pos _).ne' hA.ne', Real.log_exp]; linarith
        exact (Real.log_le_log_iff hBpos (mul_pos (Real.exp_pos _) hA)).1 this

/-- `n` steps of a contraction by `κ ≥ 0`: `D (k + 1) ≤ κ D k` for all `k` gives `D n ≤ κⁿ D 0`. On the golden-rung
route: the n-step form of a one-step compression. -/
theorem le_pow_mul_of_contract {D : ℕ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ k, D (k + 1) ≤ κ * D k) (n : ℕ) :
    D n ≤ κ ^ n * D 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc D (n + 1) ≤ κ * D n := h n
      _ ≤ κ * (κ ^ n * D 0) := mul_le_mul_of_nonneg_left ih hκ
      _ = κ ^ (n + 1) * D 0 := by ring

/-- In nats: if `D (k + 1) ≤ κ D k` for all `k`, `0 < κ`, and `D 0`, `D n` are positive, then from step `0` to step `n`
the sequence is compressed by at least `n · compression κ` nats. On the golden-rung route: with `κ = φ⁻¹` this is
`n log φ`, `n` rungs. -/
theorem compression_of_contract {D : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (h : ∀ k, D (k + 1) ≤ κ * D k) (n : ℕ)
    (h0 : 0 < D 0) (hn : 0 < D n) : n * compression κ ≤ Real.log (D 0) - Real.log (D n) := by
  have h1 := Real.log_le_log hn (le_pow_mul_of_contract hκ.le h n)
  rw [Real.log_mul (pow_pos hκ n).ne' h0.ne', Real.log_pow] at h1
  rw [compression]; linarith

/-! ## §2 The rungs on the golden field -/

section Field

open NumberField RH.GoldenResidue

/-- **The units move by whole rungs.** For every unit `v` of `𝓞 ℚ(√5)` there is an integer `k` with
`log |σ₊ v| = k log φ` and `log |σ₋ v| = −k log φ`: a unit stretches one real sheet by `k` rungs and compresses its twin
by the same, and the rung `log φ` is the regulator of `ℚ(√5)`. On the golden-rung route: the rungs of the golden
field. -/
theorem unit_rungs (v : (𝓞 K)ˣ) : ∃ k : ℤ,
    Real.log |σp ((v : 𝓞 K) : K)| = k * Real.log goldenRatio ∧
    Real.log |σm ((v : 𝓞 K) : K)| = -k * Real.log goldenRatio ∧
    Real.log goldenRatio = Units.regulator K := by
  obtain ⟨k, hk⟩ := unit_eq v
  have hp : |σp ((v : 𝓞 K) : K)| = goldenRatio ^ k := by
    rw [← G_apply]
    rcases hk with h | h
    · rw [h, G_zpow, abs_of_pos (zpow_pos goldenRatio_pos _)]
    · rw [h, G_neg, G_zpow, abs_neg, abs_of_pos (zpow_pos goldenRatio_pos _)]
  have hn := unit_norm v
  rw [abs_mul] at hn
  have hpos : 0 < |σp ((v : 𝓞 K) : K)| := by rw [hp]; exact zpow_pos goldenRatio_pos _
  have hm : |σm ((v : 𝓞 K) : K)| = (|σp ((v : 𝓞 K) : K)|)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hn)
  refine ⟨k, ?_, ?_, regulator_K.symm⟩
  · rw [hp, Real.log_zpow]
  · rw [hm, Real.log_inv, hp, Real.log_zpow]; ring

/-- **The boost of a unit is quantised.** If a unit `v` of `𝓞 ℚ(√5)` has `|σ₊ v| = e^η`, then `η = k log φ` for an
integer `k`: a boost that preserves the lattice `ℤ[φ]` moves by whole rungs. On the golden-rung route. -/
theorem rapidity_quantised (v : (𝓞 K)ˣ) {η : ℝ} (h : |σp ((v : 𝓞 K) : K)| = Real.exp η) :
    ∃ k : ℤ, η = k * Real.log goldenRatio := by
  obtain ⟨k, hk, -, -⟩ := unit_rungs v
  exact ⟨k, by rw [← hk, h, Real.log_exp]⟩

end Field

/-! ## §3 The rungs on `Z2` and on `E₈` -/

section Z2

open GoldenIcosian

/-- The physical reading of `z = (a, b) ∈ Z2` as the real number `a + bφ` (the record's `cv φ z` is half of it). On the
golden-rung route: the sheet the step by `φ` stretches. -/
noncomputable def ep (z : Z2) : ℝ := z.1 + z.2 * goldenRatio

/-- The twin reading `a + bψ`, `ψ = −φ⁻¹`. On the golden-rung route: the sheet the step by `φ` compresses. -/
noncomputable def em (z : Z2) : ℝ := z.1 + z.2 * goldenConj

/-- The norm form `a² + ab − b²` of `a + bφ`. On the golden-rung route: the invariant of the step. -/
def normForm (z : Z2) : ℤ := z.1 ^ 2 + z.1 * z.2 - z.2 ^ 2

/-- The record's step `mulPhiZ (a, b) = (b, a + b)` is multiplication by `φ` on the physical reading. -/
theorem ep_mulPhiZ (z : Z2) : ep (mulPhiZ z) = goldenRatio * ep z := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [ep, mulPhiZ]; push_cast; linear_combination (z.2 : ℝ) * goldenRatio_sq - (z.2 : ℝ) / 2 * h5

/-- The record's step is multiplication by `ψ` on the twin reading. -/
theorem em_mulPhiZ (z : Z2) : em (mulPhiZ z) = goldenConj * em z := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [em, mulPhiZ]; push_cast; linear_combination (z.2 : ℝ) * goldenConj_sq - (z.2 : ℝ) / 2 * h5

/-- The step reverses the sign of the norm form. -/
theorem normForm_mulPhiZ (z : Z2) : normForm (mulPhiZ z) = -normForm z := by
  simp only [normForm, mulPhiZ]; ring

/-- The norm form is the product of the two readings. -/
theorem ep_mul_em (z : Z2) : ep z * em z = normForm z := by
  simp only [ep, em, normForm]; push_cast
  linear_combination (z.1 : ℝ) * z.2 * goldenRatio_add_goldenConj + (z.2 : ℝ) ^ 2 * goldenRatio_mul_goldenConj

/-- **`n` golden steps on `ℤ[φ]`.** `n` steps of `mulPhiZ` multiply the physical reading by `φⁿ` and the twin reading by
`ψⁿ`, so `|ep| = φⁿ |ep z|`, `|em| = φ⁻¹ⁿ |em z|`, and the norm form changes only by the sign `(−1)ⁿ`. On the
golden-rung route: the rungs of `ℤ[φ]`. -/
theorem iterate_mulPhiZ (n : ℕ) (z : Z2) :
    ep (mulPhiZ^[n] z) = goldenRatio ^ n * ep z ∧ em (mulPhiZ^[n] z) = goldenConj ^ n * em z ∧
    |ep (mulPhiZ^[n] z)| = goldenRatio ^ n * |ep z| ∧ |em (mulPhiZ^[n] z)| = goldenRatio⁻¹ ^ n * |em z| ∧
    normForm (mulPhiZ^[n] z) = (-1) ^ n * normForm z := by
  have h1 : ∀ n : ℕ, ∀ z, ep (mulPhiZ^[n] z) = goldenRatio ^ n * ep z := by
    intro n; induction n with
    | zero => intro z; simp
    | succ n ih => intro z; rw [Function.iterate_succ_apply', ep_mulPhiZ, ih]; ring
  have h2 : ∀ n : ℕ, ∀ z, em (mulPhiZ^[n] z) = goldenConj ^ n * em z := by
    intro n; induction n with
    | zero => intro z; simp
    | succ n ih => intro z; rw [Function.iterate_succ_apply', em_mulPhiZ, ih]; ring
  have h3 : ∀ n : ℕ, ∀ z, normForm (mulPhiZ^[n] z) = (-1) ^ n * normForm z := by
    intro n; induction n with
    | zero => intro z; simp
    | succ n ih => intro z; rw [Function.iterate_succ_apply', normForm_mulPhiZ, ih]; ring
  refine ⟨h1 n z, h2 n z, ?_, ?_, h3 n z⟩
  · rw [h1, abs_mul, abs_pow, abs_of_pos goldenRatio_pos]
  · rw [h2, abs_mul, abs_pow, abs_of_neg goldenConj_neg, ← inv_goldenRatio]

/-- The twin reading of a nonzero point of `ℤ[φ]` is not zero (`ψ` is irrational). -/
theorem em_ne_zero {z : Z2} (hz : z ≠ 0) : em z ≠ 0 := by
  intro h
  by_cases hb : z.2 = 0
  · apply hz
    have ha : (z.1 : ℝ) = 0 := by simpa [em, hb] using h
    exact Prod.ext (by exact_mod_cast ha) hb
  · apply goldenConj_irrational
    refine ⟨-(z.1 : ℚ) / z.2, ?_⟩
    have hb' : (z.2 : ℝ) ≠ 0 := by exact_mod_cast hb
    simp only [em] at h
    push_cast
    rw [div_eq_iff hb']
    linarith

/-- The physical reading of a nonzero point of `ℤ[φ]` is not zero (`φ` is irrational). -/
theorem ep_ne_zero {z : Z2} (hz : z ≠ 0) : ep z ≠ 0 := by
  intro h
  by_cases hb : z.2 = 0
  · apply hz
    have ha : (z.1 : ℝ) = 0 := by simpa [ep, hb] using h
    exact Prod.ext (by exact_mod_cast ha) hb
  · apply goldenRatio_irrational
    refine ⟨-(z.1 : ℚ) / z.2, ?_⟩
    have hb' : (z.2 : ℝ) ≠ 0 := by exact_mod_cast hb
    simp only [ep] at h
    push_cast
    rw [div_eq_iff hb']
    linarith

/-- **In nats, on `ℤ[φ]`.** For `z ≠ 0`, `n` golden steps compress the twin reading by exactly `n log φ` nats and
stretch the physical one by the same: `compression (|em (Gⁿ z)| / |em z|) = n log φ` and
`compression (|ep (Gⁿ z)| / |ep z|) = −n log φ`. On the golden-rung route. -/
theorem compression_iterate_mulPhiZ (n : ℕ) {z : Z2} (hz : z ≠ 0) :
    compression (|em (mulPhiZ^[n] z)| / |em z|) = n * Real.log goldenRatio ∧
    compression (|ep (mulPhiZ^[n] z)| / |ep z|) = -(n * Real.log goldenRatio) := by
  obtain ⟨-, -, hp, hm, -⟩ := iterate_mulPhiZ n z
  have hm0 : |em z| ≠ 0 := abs_ne_zero.2 (em_ne_zero hz)
  have hp0 : |ep z| ≠ 0 := abs_ne_zero.2 (ep_ne_zero hz)
  refine ⟨?_, ?_⟩
  · rw [hm, mul_div_assoc, div_self hm0, mul_one, compression_inv_pow]
  · rw [hp, mul_div_assoc, div_self hp0, mul_one, compression, Real.log_pow]

end Z2

section E8

open RH.Connect.H4Fold

/-- **The clock on `E₈`, `n` steps.** For every lattice vector `v`, the fold of `Cⁿ v` is `φⁿ` times the fold of `v`
(the physical sheet stretched by `n` rungs), and its internal reading at `ψ` is `ψⁿ` times that of `v`. On the
golden-rung route: the rungs of `E₈` through Moxness's fold. -/
theorem clock_pow_fold (n : ℕ) (v : Fin 8 → ℤ) :
    foldQ ((clock ^ n) *ᵥ v) = goldenRatio ^ n • foldQ v ∧
    GoldenIcosian.R goldenConj (foldZ (toSRE ((clock ^ n) *ᵥ v))).half =
      goldenConj ^ n • GoldenIcosian.R goldenConj (foldZ (toSRE v)).half := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec]
    obtain ⟨-, -, h3, h4⟩ := clock_boost ((clock ^ n) *ᵥ v)
    refine ⟨?_, ?_⟩
    · rw [h3, ih.1, smul_smul, pow_succ']
    · rw [h4, ih.2, smul_smul, pow_succ']

/-- **The internal sheet, `n` steps.** `‖ψⁿ q‖ = φ⁻¹ⁿ ‖q‖` for the clock's internal step iterated `n` times (an
equality, not only the bound `clockInternal_contracts`). On the golden-rung route. -/
theorem clockInternal_iterate (n : ℕ) (q : Quaternion ℝ) :
    ‖clockInternal^[n] q‖ = goldenRatio⁻¹ ^ n * ‖q‖ := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', clockInternal, norm_smul, ih, Real.norm_eq_abs, abs_of_neg goldenConj_neg,
      ← inv_goldenRatio]; ring

/-- **In nats, on `E₈`.** For a nonzero real quaternion `q`, `n` internal steps compress it by exactly `n log φ` nats; for
a nonzero lattice vector's fold, `n` clock steps stretch it by the same. On the golden-rung route. -/
theorem compression_clock (n : ℕ) {q : Quaternion ℝ} (hq : q ≠ 0) (v : Fin 8 → ℤ) (hv : foldQ v ≠ 0) :
    compression (‖clockInternal^[n] q‖ / ‖q‖) = n * Real.log goldenRatio ∧
    compression (‖foldQ ((clock ^ n) *ᵥ v)‖ / ‖foldQ v‖) = -(n * Real.log goldenRatio) := by
  refine ⟨?_, ?_⟩
  · rw [clockInternal_iterate, mul_div_assoc, div_self (norm_ne_zero_iff.2 hq), mul_one, compression_inv_pow]
  · rw [(clock_pow_fold n v).1, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos goldenRatio_pos, mul_div_assoc,
      div_self (norm_ne_zero_iff.2 hv), mul_one, compression, Real.log_pow]

end E8

/-! ## §4 The zero pairs -/

/-- The boost of a point `ρ` at the scale `x`: `(Re ρ − ½) log x`. On the golden-rung route: the rapidity of the pair
`x^β, x^{1−β}` about `√x`. -/
noncomputable def boost (ρ : ℂ) (x : ℝ) : ℝ := (ρ.re - 1 / 2) * Real.log x

/-- The pair at a real exponent is `√x` times `(e^{boost}, e^{−boost})`: for `x > 0` and real `β`,
`x^β = √x · e^{(β − ½) log x}` and `x^{1−β} = √x · e^{−(β − ½) log x}`. On the golden-rung route: the boost is the
rapidity of the zero pair. -/
theorem pair_eq_sqrt_mul_exp_boost {x : ℝ} (hx : 0 < x) (β : ℝ) :
    x ^ β = Real.sqrt x * Real.exp ((β - 1 / 2) * Real.log x) ∧
    x ^ (1 - β) = Real.sqrt x * Real.exp (-((β - 1 / 2) * Real.log x)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx,
    ← Real.exp_add, ← Real.exp_add]
  constructor <;> congr 1 <;> ring

/-- **Inside the strip, less than a rung.** If `0 < Re ρ < 1`, `1 < x ≤ φ²` and the boost at `x` is a whole number `n`
of golden rungs, then `Re ρ = ½`: at such a scale `|boost| < ½ · 2 log φ`, so `n = 0`. On the golden-rung route: the
pointwise form of the door. -/
theorem re_eq_half_of_boost_rung {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) {x : ℝ} (hx : 1 < x)
    (hx' : x ≤ goldenRatio ^ 2) {n : ℤ} (hn : boost ρ x = n * Real.log goldenRatio) : ρ.re = 1 / 2 := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hφ : 0 < Real.log goldenRatio := Real.log_pos one_lt_goldenRatio
  have hLx : Real.log x ≤ 2 * Real.log goldenRatio := by
    have := Real.log_le_log (by linarith) hx'
    rwa [Real.log_pow] at this
  have hb : |boost ρ x| < Real.log goldenRatio := by
    rw [boost, abs_mul, abs_of_pos hL]
    have : |ρ.re - 1 / 2| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith
    nlinarith [abs_nonneg (ρ.re - 1 / 2)]
  rw [hn, abs_mul, abs_of_pos hφ] at hb
  have hn1 : |(n : ℝ)| < 1 := by nlinarith [abs_nonneg (n : ℝ)]
  have hn0 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast hn1
    exact Int.abs_lt_one_iff.mp this
  rw [hn0, Int.cast_zero, zero_mul, boost] at hn
  rcases mul_eq_zero.mp hn with h | h
  · linarith
  · exact absurd h hL.ne'

/-- **On an interval of scales.** With no assumption on `Re ρ`: if on an interval `a < x < b` with `0 ≤ a < b` the
boost is always a whole number of golden rungs, then `Re ρ = ½` (a boost off the line moves continuously with `log x`,
so it cannot stay on the discrete set of rungs). On the golden-rung route. -/
theorem re_eq_half_of_boost_rungs_on_interval {ρ : ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h : ∀ x, a < x → x < b → ∃ n : ℤ, boost ρ x = n * Real.log goldenRatio) : ρ.re = 1 / 2 := by
  by_contra hne
  have hc : 0 < |ρ.re - 1 / 2| := abs_pos.2 (sub_ne_zero.2 hne)
  have hφ : 0 < Real.log goldenRatio := Real.log_pos one_lt_goldenRatio
  set x₁ := (a + b) / 2 with hx₁
  have hx₁a : a < x₁ := by rw [hx₁]; linarith
  have hx₁b : x₁ < b := by rw [hx₁]; linarith
  have hx₁0 : 0 < x₁ := by linarith
  have hbx : 0 < Real.log (b / x₁) := Real.log_pos ((one_lt_div hx₁0).2 hx₁b)
  set t := min (Real.log goldenRatio / (2 * |ρ.re - 1 / 2|)) (Real.log (b / x₁) / 2) with ht
  have ht0 : 0 < t := lt_min (div_pos hφ (by linarith)) (by linarith)
  have ht1 : t ≤ Real.log goldenRatio / (2 * |ρ.re - 1 / 2|) := min_le_left _ _
  have ht2 : t ≤ Real.log (b / x₁) / 2 := min_le_right _ _
  set x₂ := x₁ * Real.exp t with hx₂
  have hx₂a : a < x₂ := by
    have : x₁ < x₂ := by rw [hx₂]; exact lt_mul_of_one_lt_right hx₁0 (by simpa using Real.exp_lt_exp.2 ht0)
    linarith
  have hx₂b : x₂ < b := by
    have : Real.exp t < b / x₁ := by
      rw [← Real.exp_log (div_pos (by linarith) hx₁0)]; exact Real.exp_lt_exp.2 (by linarith)
    rw [hx₂]; rwa [lt_div_iff₀ hx₁0, mul_comm] at this
  obtain ⟨n₁, hn₁⟩ := h x₁ hx₁a hx₁b
  obtain ⟨n₂, hn₂⟩ := h x₂ hx₂a hx₂b
  have hlog : Real.log x₂ = Real.log x₁ + t := by
    rw [hx₂, Real.log_mul hx₁0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hdiff : ((n₂ : ℝ) - n₁) * Real.log goldenRatio = (ρ.re - 1 / 2) * t := by
    rw [sub_mul, ← hn₂, ← hn₁, boost, boost, hlog]; ring
  have hsmall : |((n₂ : ℝ) - n₁)| * Real.log goldenRatio < Real.log goldenRatio := by
    rw [← abs_of_pos hφ, ← abs_mul, hdiff, abs_mul, abs_of_pos ht0, abs_of_pos hφ]
    calc |ρ.re - 1 / 2| * t ≤ |ρ.re - 1 / 2| * (Real.log goldenRatio / (2 * |ρ.re - 1 / 2|)) :=
          mul_le_mul_of_nonneg_left ht1 hc.le
      _ = Real.log goldenRatio / 2 := by
          have key : ∀ c L : ℝ, 0 < c → c * (L / (2 * c)) = L / 2 := by
            intro c L hc; field_simp
          exact key _ _ hc
      _ < Real.log goldenRatio := by linarith
  have h1 : |((n₂ : ℝ) - n₁)| < 1 := by nlinarith [abs_nonneg ((n₂ : ℝ) - n₁)]
  have hn : n₂ - n₁ = 0 := by
    have : |n₂ - n₁| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.mp this
  have : ((n₂ : ℝ) - n₁) = 0 := by exact_mod_cast hn
  rw [this, zero_mul] at hdiff
  rcases mul_eq_zero.mp hdiff.symm with h' | h'
  · exact hne (by linarith)
  · exact ht0.ne' h'

/-- Under `RiemannHypothesis` every zero of `ξ` has real part `½`. -/
theorem re_eq_half_of_rh (hRH : _root_.RiemannHypothesis) (u : RH.Thesis.Xi.XiZeros) : u.val.re = 1 / 2 := by
  obtain ⟨hz, h0, h1⟩ := (RH.Thesis.Xi.xi_zero_iff u.val).1 u.property
  refine hRH u.val hz ?_ ?_
  · rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rintro h'
    rw [h'] at h1; norm_num at h1

/-- If every zero of `ξ` has real part `½`, then `RiemannHypothesis`. -/
theorem rh_of_re_eq_half (h : ∀ u : RH.Thesis.Xi.XiZeros, u.val.re = 1 / 2) : _root_.RiemannHypothesis := by
  apply RH.riemann_hypothesis_of_zeta_ne_zero
  intro s hs hz
  have hs1 : s.re < 1 := by
    by_contra hge; exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 hge) hz
  have hxi : RH.Thesis.Xi.xi s = 0 := (RH.Thesis.Xi.xi_zero_iff s).2 ⟨hz, by linarith, hs1⟩
  have := h ⟨s, hxi⟩
  simp only at this
  linarith

/-- **The door at one scale.** For any one scale `1 < x ≤ φ²`: `RiemannHypothesis` holds exactly when every nontrivial
zero `ρ` (a zero of `ξ`) has a boost `(Re ρ − ½) log x` that is a whole number of golden rungs `n log φ`. The
hypothesis asks nothing beyond RH: on the strip `0 < Re ρ < 1` the boost at such a scale is smaller than one rung in
absolute value, so "a whole number of rungs" is the statement that the boost is zero, that is `Re ρ = ½`. On the
golden-rung route: the zero pairs read in rungs. -/
theorem riemannHypothesis_iff_quantised_boost_at {x : ℝ} (hx : 1 < x) (hx' : x ≤ goldenRatio ^ 2) :
    _root_.RiemannHypothesis ↔
      ∀ u : RH.Thesis.Xi.XiZeros, ∃ n : ℤ, boost u.val x = n * Real.log goldenRatio := by
  constructor
  · intro hRH u
    refine ⟨0, ?_⟩
    rw [boost, re_eq_half_of_rh hRH u]; simp
  · intro h
    apply rh_of_re_eq_half
    intro u
    obtain ⟨hz, h0, h1⟩ := (RH.Thesis.Xi.xi_zero_iff u.val).1 u.property
    obtain ⟨n, hn⟩ := h u
    exact re_eq_half_of_boost_rung h0 h1 hx hx' hn

/-- **The door `riemannHypothesis_of_quantised_boost`** at the scale `x = φ`: `RiemannHypothesis` holds exactly when
every nontrivial zero `ρ` has boost `(Re ρ − ½) log φ` equal to a whole number of golden rungs. On the strip this boost
lies strictly between `−½ log φ` and `½ log φ`, so the hypothesis is the statement that the boost is zero, `Re ρ = ½`:
the door is RH restated in rungs, not a weaker input. On the golden-rung route: the zero pairs read in rungs. -/
theorem riemannHypothesis_of_quantised_boost :
    _root_.RiemannHypothesis ↔
      ∀ u : RH.Thesis.Xi.XiZeros, ∃ n : ℤ, boost u.val goldenRatio = n * Real.log goldenRatio :=
  riemannHypothesis_iff_quantised_boost_at one_lt_goldenRatio
    (by nlinarith [goldenRatio_sq, one_lt_goldenRatio])

/-! ## §5 The Hecke walk at 2 on the golden sector -/

section Walk

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The fold line of a vector `w` for `B`: `(B w + φ w) / √5`. On the golden-rung route: the line where the Hecke walk
compresses by one rung per step. -/
noncomputable def foldLine (B : Matrix m m ℝ) (w : m → ℝ) : m → ℝ :=
  (Real.sqrt 5)⁻¹ • (B *ᵥ w + goldenRatio • w)

/-- The twin line of `w` for `B`: `(φ⁻¹ w − B w) / √5`. On the golden-rung route: the line where the Hecke walk
stretches by one rung per step. -/
noncomputable def twinLine (B : Matrix m m ℝ) (w : m → ℝ) : m → ℝ :=
  (Real.sqrt 5)⁻¹ • (goldenRatio⁻¹ • w - B *ᵥ w)

/-- **The golden sector splits.** If `(B² + B − 1) w = 0`, then `c = −B` satisfies the clock's relation on `w`,
`c (c w) = c w + w`; and `w` is the sum of its fold line `wp = (B w + φ w)/√5` and its twin line
`wm = (φ⁻¹ w − B w)/√5`, with `B wp = φ⁻¹ wp` and `B wm = (−φ) wm`. On the golden-rung route: the Hecke walk at 2 on
the golden sector is the golden step. -/
theorem golden_sector_split (B : Matrix m m ℝ) (w : m → ℝ) (hw : (B * B + B - 1) *ᵥ w = 0) :
    (-B) *ᵥ ((-B) *ᵥ w) = (-B) *ᵥ w + w ∧ w = foldLine B w + twinLine B w ∧
    B *ᵥ foldLine B w = goldenRatio⁻¹ • foldLine B w ∧ B *ᵥ twinLine B w = (-goldenRatio) • twinLine B w := by
  have hBB : B *ᵥ (B *ᵥ w) = w - B *ᵥ w := by
    rw [sub_mulVec, add_mulVec, one_mulVec, ← mulVec_mulVec] at hw
    rw [← sub_eq_zero, ← hw]; abel
  have hs : Real.sqrt 5 ≠ 0 := by positivity
  have hs2 : Real.sqrt 5 = goldenRatio - goldenConj := goldenRatio_sub_goldenConj.symm
  have hinv : goldenRatio⁻¹ = goldenRatio - 1 := RH.Connect.H4Fold.inv_gold_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [neg_mulVec, neg_mulVec, mulVec_neg, neg_neg, hBB]; abel
  · ext i
    simp only [foldLine, twinLine, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hinv]
    field_simp
    rw [hs2]; linear_combination (w i) * goldenRatio_add_goldenConj
  · ext i
    have hi := congrFun hBB i
    simp only [foldLine, mulVec_smul, mulVec_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
    rw [hi, hinv]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (Real.sqrt 5)⁻¹ * w i * goldenRatio_sq - (Real.sqrt 5)⁻¹ * w i / 2 * h5
  · ext i
    have hi := congrFun hBB i
    simp only [twinLine, mulVec_smul, mulVec_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi, hinv]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (-(Real.sqrt 5)⁻¹) * (B *ᵥ w) i * goldenRatio_sq
      + (Real.sqrt 5)⁻¹ * ((B *ᵥ w) i + w i) / 4 * h5

/-- An eigenvector of `B` is an eigenvector of `Bⁿ`. -/
theorem pow_mulVec_of_eigen (B : Matrix m m ℝ) (v : m → ℝ) (μ : ℝ) (h : B *ᵥ v = μ • v) (n : ℕ) :
    (B ^ n) *ᵥ v = μ ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ]

/-- **The walk, `n` steps.** If `(B² + B − 1) w = 0`, then `Bⁿ wp = φ⁻¹ⁿ wp` and `Bⁿ wm = (−φ)ⁿ wm`, with
`‖Bⁿ wp‖ = φ⁻¹ⁿ ‖wp‖` and `‖Bⁿ wm‖ = φⁿ ‖wm‖`; when the lines are not zero, `n` steps compress the fold line by
exactly `n log φ` nats and stretch the twin line by the same. On the golden-rung route: the Hecke walk at 2 moves the
two golden lines one rung per step in opposite directions. -/
theorem walk_pow (B : Matrix m m ℝ) (w : m → ℝ) (hw : (B * B + B - 1) *ᵥ w = 0) (n : ℕ) :
    (B ^ n) *ᵥ foldLine B w = goldenRatio⁻¹ ^ n • foldLine B w ∧
    (B ^ n) *ᵥ twinLine B w = (-goldenRatio) ^ n • twinLine B w ∧
    ‖(B ^ n) *ᵥ foldLine B w‖ = goldenRatio⁻¹ ^ n * ‖foldLine B w‖ ∧
    ‖(B ^ n) *ᵥ twinLine B w‖ = goldenRatio ^ n * ‖twinLine B w‖ ∧
    (foldLine B w ≠ 0 → compression (‖(B ^ n) *ᵥ foldLine B w‖ / ‖foldLine B w‖) = n * Real.log goldenRatio) ∧
    (twinLine B w ≠ 0 →
      compression (‖(B ^ n) *ᵥ twinLine B w‖ / ‖twinLine B w‖) = -(n * Real.log goldenRatio)) := by
  obtain ⟨-, -, hp, hm⟩ := golden_sector_split B w hw
  have h1 := pow_mulVec_of_eigen B _ _ hp n
  have h2 := pow_mulVec_of_eigen B _ _ hm n
  have n1 : ‖(B ^ n) *ᵥ foldLine B w‖ = goldenRatio⁻¹ ^ n * ‖foldLine B w‖ := by
    rw [h1, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos (inv_pos.2 goldenRatio_pos)]
  have n2 : ‖(B ^ n) *ᵥ twinLine B w‖ = goldenRatio ^ n * ‖twinLine B w‖ := by
    rw [h2, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos goldenRatio_pos]
  refine ⟨h1, h2, n1, n2, fun h0 => ?_, fun h0 => ?_⟩
  · rw [n1, mul_div_assoc, div_self (norm_ne_zero_iff.2 h0), mul_one, compression_inv_pow]
  · rw [n2, mul_div_assoc, div_self (norm_ne_zero_iff.2 h0), mul_one, compression, Real.log_pow]

end Walk

section Level23

/-- The Brandt matrix of the Hecke operator at 2 at level 23, `c23.B`, as a real matrix. On the golden-rung route: the
walk at the Golay prime. -/
noncomputable def B23 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (RH.FillM8.c23.B i j : ℝ)

/-- An integer vector of the golden sector at level 23, `(−3, 2, 0)`. -/
noncomputable def w23 : Fin 3 → ℝ := ![-3, 2, 0]

theorem vec3_two (a b c : ℝ) : ![a, b, c] 2 = c := rfl

theorem B23_mulVec_w23 : B23 *ᵥ w23 = ![0, 2, -1] := by
  ext i; fin_cases i <;> norm_num [B23, w23, mulVec, dotProduct, Fin.sum_univ_three, RH.FillM8.c23, RH.FillM8.mkMat, vec3_two]

theorem B23_mulVec_v23 : B23 *ᵥ ![0, 2, -1] = ![-3, 0, 1] := by
  ext i; fin_cases i <;> norm_num [B23, mulVec, dotProduct, Fin.sum_univ_three, RH.FillM8.c23, RH.FillM8.mkMat, vec3_two]

theorem gold_w23 : (B23 * B23 + B23 - 1) *ᵥ w23 = 0 := by
  rw [sub_mulVec, add_mulVec, one_mulVec, ← mulVec_mulVec, B23_mulVec_w23, B23_mulVec_v23]
  ext i; fin_cases i <;> simp [w23]

/-- **The golden sector at the Golay prime.** On the Brandt matrix of `T₂` at level 23, the integer vector
`w = (−3, 2, 0)` lies in the kernel of `B² + B − 1`; its fold line and twin line are both nonzero, with
`B wp = φ⁻¹ wp` and `B wm = (−φ) wm`, and `n` steps of the walk compress the fold line by `n log φ` nats and stretch
the twin line by the same. On the golden-rung route: the golden sector at 23 is one fold line and one twin line. -/
theorem golden_lines_23 :
    foldLine B23 w23 ≠ 0 ∧ twinLine B23 w23 ≠ 0 ∧
    B23 *ᵥ foldLine B23 w23 = goldenRatio⁻¹ • foldLine B23 w23 ∧
    B23 *ᵥ twinLine B23 w23 = (-goldenRatio) • twinLine B23 w23 ∧
    ∀ n : ℕ, compression (‖(B23 ^ n) *ᵥ foldLine B23 w23‖ / ‖foldLine B23 w23‖) = n * Real.log goldenRatio ∧
      compression (‖(B23 ^ n) *ᵥ twinLine B23 w23‖ / ‖twinLine B23 w23‖) = -(n * Real.log goldenRatio) := by
  have hs : 0 < (Real.sqrt 5)⁻¹ := by positivity
  have hφ := goldenRatio_pos
  have hφi : 0 < goldenRatio⁻¹ := inv_pos.2 hφ
  have hp0 : foldLine B23 w23 ≠ 0 := by
    intro h
    have e : foldLine B23 w23 0 = (Real.sqrt 5)⁻¹ * ((B23 *ᵥ w23) 0 + goldenRatio * w23 0) := rfl
    rw [B23_mulVec_w23, congrFun h 0] at e
    simp only [w23, Matrix.cons_val_zero, Pi.zero_apply] at e
    nlinarith
  have hm0 : twinLine B23 w23 ≠ 0 := by
    intro h
    have e : twinLine B23 w23 0 = (Real.sqrt 5)⁻¹ * (goldenRatio⁻¹ * w23 0 - (B23 *ᵥ w23) 0) := rfl
    rw [B23_mulVec_w23, congrFun h 0] at e
    simp only [w23, Matrix.cons_val_zero, Pi.zero_apply] at e
    nlinarith
  obtain ⟨-, -, hp, hm⟩ := golden_sector_split B23 w23 gold_w23
  exact ⟨hp0, hm0, hp, hm, fun n => ⟨(walk_pow B23 w23 gold_w23 n).2.2.2.2.1 hp0,
    (walk_pow B23 w23 gold_w23 n).2.2.2.2.2 hm0⟩⟩

end Level23

/-! ## §6 The fold matrix compresses by four rungs -/

section Fold

open RH.Connect.H4Fold

/-- **The determinant of Moxness's fold is four rungs.** `det H4fold = 2⁸ φ⁻⁴`, so per unit of `2⁸` the fold compresses
eight-dimensional volume by exactly `4 log φ` nats, one rung for each of the four golden directions. On the golden-rung
route: the fold is the golden step on four of the eight directions. -/
theorem det_H4fold_rungs :
    H4fold.det = 2 ^ 8 * goldenRatio⁻¹ ^ 4 ∧ compression (H4fold.det / 2 ^ 8) = 4 * Real.log goldenRatio := by
  have hd : H4fold.det = 2 ^ 8 * goldenRatio⁻¹ ^ 4 := by
    rw [H4fold, det_foldMat _ goldenRatio_sq, inv_gold_eq]; norm_num
  refine ⟨hd, ?_⟩
  rw [hd, mul_div_cancel_left₀ _ (by norm_num), compression_inv_pow]; norm_num

/-- **The eigenvalues of the fold.** At `t = φ`, the first four eigenvalues of `H4fold` (rows of `eVec`) have absolute
value `2` and the last four `2 φ⁻¹`; each golden direction is compressed by one rung, `log φ` nats, relative to the
others. On the golden-rung route. -/
theorem eVal_rungs (i : Fin 4) :
    |eVal goldenRatio (Fin.castAdd 4 i)| = 2 ∧ |eVal goldenRatio (Fin.natAdd 4 i)| = 2 * goldenRatio⁻¹ ∧
    compression (|eVal goldenRatio (Fin.natAdd 4 i)| / |eVal goldenRatio (Fin.castAdd 4 i)|) =
      Real.log goldenRatio := by
  have hg : 0 < goldenRatio - 1 := by linarith [one_lt_goldenRatio]
  have h2 : |eVal goldenRatio (Fin.castAdd 4 i)| = 2 := by
    fin_cases i <;> simp [eVal]
  have h3 : |eVal goldenRatio (Fin.natAdd 4 i)| = 2 * goldenRatio⁻¹ := by
    rw [inv_gold_eq]
    fin_cases i <;> simp [eVal, abs_mul, abs_of_pos hg]
  refine ⟨h2, h3, ?_⟩
  rw [h2, h3, mul_div_cancel_left₀ _ (by norm_num), compression, Real.log_inv]; ring

/-- **The twin of the fold.** The inverse of `H4fold` has determinant `2⁻⁸ φ⁴`: it stretches by the same four rungs,
`compression (2⁸ det H4fold⁻¹) = −4 log φ`. On the golden-rung route. -/
theorem det_H4fold_inv_rungs :
    (H4fold⁻¹).det = 2⁻¹ ^ 8 * goldenRatio ^ 4 ∧
    compression (2 ^ 8 * (H4fold⁻¹).det) = -(4 * Real.log goldenRatio) := by
  have hd : (H4fold⁻¹).det = 2⁻¹ ^ 8 * goldenRatio ^ 4 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', det_H4fold_rungs.1, mul_inv, inv_pow, inv_pow, inv_inv]
  refine ⟨hd, ?_⟩
  rw [hd, ← mul_assoc, ← mul_pow]; norm_num
  rw [compression, Real.log_pow]; push_cast; ring

end Fold

/-! ## §7 The golden fold on the levels where positivity is proved -/

section Positivity

open RH.Connect.H4Fold RH.Thesis

/-- The fold amplitude: the real quaternion `√(φ · weilForm x g) · 1`, the square root of `φ` times the Weil form along
the unit quaternion `1`. On the golden-rung route: the physical sheet of the Weil form as the clock's fold. -/
noncomputable def foldA (x : ℝ) (g : ℝ → ℝ) : Quaternion ℝ := ((Real.sqrt (goldenRatio * weilForm x g) : ℝ) : Quaternion ℝ)

/-- Where the Weil form is nonnegative it is the clock's fold of `foldA`: `weilForm x g = ‖A‖² − ‖ψ A‖²` and
`weilForm x g = φ⁻¹ ‖A‖²`. -/
theorem foldA_spec {x : ℝ} {g : ℝ → ℝ} (h : 0 ≤ weilForm x g) :
    weilForm x g = ‖foldA x g‖ ^ 2 - ‖clockInternal (foldA x g)‖ ^ 2 ∧
    weilForm x g = goldenRatio⁻¹ * ‖foldA x g‖ ^ 2 := by
  have hA : ‖foldA x g‖ ^ 2 = goldenRatio * weilForm x g := by
    rw [foldA, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (mul_nonneg goldenRatio_pos.le h)]
  have h2 : weilForm x g = goldenRatio⁻¹ * ‖foldA x g‖ ^ 2 := by
    rw [hA, ← mul_assoc, inv_mul_cancel₀ goldenRatio_pos.ne', one_mul]
  exact ⟨(clock_fold_hW_iff (fun x g => foldA x g) x g).2 h2, h2⟩

/-- **The Weil form is the clock's fold on `(1, 7/2]`, with no hypothesis.** There is `A : ℝ → (ℝ → ℝ) → ℍ` (namely
`A x g = √(φ · weilForm x g) · 1`, the square root of `φ` times the form along the unit quaternion `1`) such that for
every `1 < x ≤ 7/2` and every window `g` of level `x`, `weilForm x g = ‖A x g‖² − ‖ψ A x g‖²`, hence
`weilForm x g = φ⁻¹ ‖A x g‖²`: on these levels the internal sheet is one rung (`log φ` nats) below the physical one.
It uses the proved positivity `weilForm_nonneg_of_le_seven_halves`; any nonnegative form has this shape. On the
golden-fold window route (the door `zeta_ne_zero_of_clock_fold`). -/
theorem fold_form_le_seven_halves : ∃ A : ℝ → (ℝ → ℝ) → Quaternion ℝ,
    ∀ x : ℝ, 1 < x → x ≤ 7 / 2 → ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g = ‖A x g‖ ^ 2 - ‖clockInternal (A x g)‖ ^ 2 ∧
      weilForm x g = goldenRatio⁻¹ * ‖A x g‖ ^ 2 :=
  ⟨foldA, fun _ hx hx' g hg =>
    foldA_spec (RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves hx hx' g hg)⟩

/-- **The clock-fold door asked only above `7/2`.** If some `A` makes the Weil form the clock's fold,
`weilForm x g = ‖A x g‖² − ‖ψ A x g‖²`, for every level `x > 7/2` and every window of level `x`, then `ζ` has no zero
right of `½`. The levels `(1, 7/2]` are supplied by `fold_form_le_seven_halves`. The hypothesis amounts to Weil
positivity at every level above `7/2` (by `clock_fold_hW_iff`, it says `weilForm x g = φ⁻¹ ‖A x g‖² ≥ 0`). On the
golden-fold window route. -/
theorem zeta_ne_zero_of_clock_fold_above (A : ℝ → (ℝ → ℝ) → Quaternion ℝ)
    (hW : ∀ x : ℝ, 7 / 2 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g = ‖A x g‖ ^ 2 - ‖clockInternal (A x g)‖ ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  classical
  apply zeta_ne_zero_of_clock_fold (fun x g => if x ≤ 7 / 2 then foldA x g else A x g)
  intro x hx g hg
  by_cases h : x ≤ 7 / 2
  · simp only [if_pos h]
    exact (foldA_spec (RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves hx h g hg)).1
  · simp only [if_neg h]
    exact hW x (not_le.1 h) g hg

/-- The same door ending in `RiemannHypothesis`, through `RH.riemann_hypothesis_of_zeta_ne_zero`. On the golden-fold
window route. -/
theorem riemannHypothesis_of_clock_fold_above (A : ℝ → (ℝ → ℝ) → Quaternion ℝ)
    (hW : ∀ x : ℝ, 7 / 2 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g = ‖A x g‖ ^ 2 - ‖clockInternal (A x g)‖ ^ 2) : _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero (zeta_ne_zero_of_clock_fold_above A hW)

end Positivity

end RH.GoldenRungs

#print axioms RH.GoldenRungs.unit_rungs
#print axioms RH.GoldenRungs.rapidity_quantised
#print axioms RH.GoldenRungs.clock_pow_fold
#print axioms RH.GoldenRungs.clockInternal_iterate
#print axioms RH.GoldenRungs.compression_clock
#print axioms RH.GoldenRungs.re_eq_half_of_boost_rung
#print axioms RH.GoldenRungs.re_eq_half_of_boost_rungs_on_interval
#print axioms RH.GoldenRungs.riemannHypothesis_of_quantised_boost
#print axioms RH.GoldenRungs.riemannHypothesis_iff_quantised_boost_at
#print axioms RH.GoldenRungs.walk_pow
#print axioms RH.GoldenRungs.golden_lines_23
#print axioms RH.GoldenRungs.det_H4fold_rungs
#print axioms RH.GoldenRungs.det_H4fold_inv_rungs
#print axioms RH.GoldenRungs.fold_form_le_seven_halves
#print axioms RH.GoldenRungs.zeta_ne_zero_of_clock_fold_above
#print axioms RH.GoldenRungs.riemannHypothesis_of_clock_fold_above

-- VENDORED from intake/raw/plans_2026-11-16/odd_sector_three/DiagLemmas.lean@218ae3162 (whole file, sealed as it is; source sha256 a5993a3468daa563865bd164e1ef5c8c06075fc4dc30aeb128a6b952e9c45f53): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-16). Builds on `DkExact` and `KValues` (this folder) and the sealed constants of the level-3 kernel
-- certificate (`Vendor.Nov08.Lvl3FarFloor`). Compile with `test.sh`. Intake only: not built, not in the DAG.
import Vendor.Whole.Nov16.DkExact
import Vendor.Whole.Nov16.KValues

/-!
# The diagonal entries of the door's form at level 3: the pieces

`dEntry k = c_L + W_k/2 + p_k − (log 2/√2) cos(πk log 2/L)` at `L = log 3` is the `k`-th diagonal entry of the door's form
(`form_three_ge`). By `diag_exact` it is `k(ω)/2 + V_k + p_k − S cos θ_k`, `ω = πk/L`, `V_k = Σ_m (−1)^k e^{−a_m L} a_m/(a_m² + ω²)`,
`e^{−a_m L} = 9^{−m}/√3` (`exp_aE_log3`), `p_k = (4/√3)(−1)^k/(1 + 4ω²)` (`poleCos_three`). Lower bounds of each piece from
rational enclosures of `ω²`, `1/√3`, `S` and the cosine: `series_ge_even`, `series_ge_odd`, `pole_ge_even`, `pole_ge_odd`,
`cos_mode_le`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.OddThree

open RH.DoorH3 Finset

/-- The `k`-th diagonal entry of the door's form at level 3. -/
def dEntry (k : ℤ) : ℝ :=
  cArch (Real.log 3) + levyCos (Real.log 3) k / 2 + poleCos (Real.log 3) k
    - Real.log 2 / Real.sqrt 2 * Real.cos (Real.pi * k * Real.log 2 / Real.log 3)

/-- The boundary series `V_k = c_L + W_k/2 − k(πk/L)/2` at `L = log 3`. -/
def Vser (k : ℤ) : ℝ :=
  cArch (Real.log 3) + levyCos (Real.log 3) k / 2 - RH.Thesis.archKernel (Real.pi * k / Real.log 3) / 2

lemma log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

lemma dEntry_eq (k : ℤ) : dEntry k = RH.Thesis.archKernel (Real.pi * k / Real.log 3) / 2 + Vser k
    + poleCos (Real.log 3) k - Real.log 2 / Real.sqrt 2 * Real.cos (Real.pi * k * Real.log 2 / Real.log 3) := by
  unfold dEntry Vser; ring

lemma exp_half_log3 : Real.exp (Real.log 3 / 2) = Real.sqrt 3 := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]; ring_nf

/-- `e^{−a_m log 3} = 9^{−m}/√3`. -/
lemma exp_aE_log3 (m : ℕ) : Real.exp (-aE m * Real.log 3) = (Real.sqrt 3)⁻¹ * (1 / 9) ^ m := by
  have e : -aE m * Real.log 3 = -(Real.log 3 / 2) + (m : ℝ) * (-Real.log 9) := by
    rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; unfold aE; push_cast; ring
  rw [e, Real.exp_add, Real.exp_neg, exp_half_log3, Real.exp_nat_mul, Real.exp_neg,
    Real.exp_log (by norm_num)]
  norm_num

/-- `4 sinh(log 3/2) = 4/√3`. -/
lemma four_sinh_half_log3 : 4 * Real.sinh (Real.log 3 / 2) = 4 * (Real.sqrt 3)⁻¹ := by
  rw [Real.sinh_eq, exp_half_log3, Real.exp_neg, exp_half_log3]
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  linarith

/-- `p_k = (4/√3)(−1)^k/(1 + 4(πk/log 3)²)`. -/
lemma poleCos_three (k : ℤ) :
    poleCos (Real.log 3) k = 4 * (Real.sqrt 3)⁻¹ * (-1 : ℝ) ^ k / (1 + 4 * (Real.pi * k / Real.log 3) ^ 2) := by
  rw [poleCos_eq log3_pos, four_sinh_half_log3]

lemma Vser_hasSum (k : ℤ) :
    HasSum (fun m : ℕ => (-1 : ℝ) ^ k * ((Real.sqrt 3)⁻¹ * (1 / 9) ^ m) * aE m / (aE m ^ 2 + (Real.pi * k / Real.log 3) ^ 2))
      (Vser k) := by
  have h := diag_exact log3_pos k
  simp only [exp_aE_log3] at h
  exact h

/-- **The series for even `k`, from below.** With `s ≤ 1/√3` and `ω² ≤ W`. -/
lemma series_ge_even {k : ℤ} (he : Even k) {s W : ℝ} (_hs0 : 0 ≤ s) (hs : s ≤ (Real.sqrt 3)⁻¹)
    (hW : (Real.pi * k / Real.log 3) ^ 2 ≤ W) (M : ℕ) :
    ∑ m ∈ range M, s * (1 / 9) ^ m * aE m / (aE m ^ 2 + W) ≤ Vser k := by
  have h := Vser_hasSum k
  rw [he.neg_one_zpow] at h
  have hpos : ∀ m : ℕ, 0 ≤ 1 * ((Real.sqrt 3)⁻¹ * (1 / 9) ^ m) * aE m / (aE m ^ 2 + (Real.pi * k / Real.log 3) ^ 2) :=
    fun m => by have := aE_pos m; positivity
  refine le_trans ?_ (sum_le_hasSum (range M) (fun m _ => hpos m) h)
  refine Finset.sum_le_sum fun m _ => ?_
  have ha := aE_pos m
  have hω : 0 ≤ (Real.pi * k / Real.log 3) ^ 2 := sq_nonneg _
  rw [one_mul]
  have h1 : s * (1 / 9) ^ m * aE m ≤ (Real.sqrt 3)⁻¹ * (1 / 9) ^ m * aE m := by gcongr
  have hd : 0 < aE m ^ 2 + (Real.pi * k / Real.log 3) ^ 2 := by have := sq_pos_of_pos ha; linarith
  have hdW : 0 ≤ aE m ^ 2 + W := by linarith
  calc s * (1 / 9) ^ m * aE m / (aE m ^ 2 + W)
      ≤ (Real.sqrt 3)⁻¹ * (1 / 9) ^ m * aE m / (aE m ^ 2 + W) := div_le_div_of_nonneg_right h1 hdW
    _ ≤ (Real.sqrt 3)⁻¹ * (1 / 9) ^ m * aE m / (aE m ^ 2 + (Real.pi * k / Real.log 3) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hd (by linarith)

/-- **The series for odd `k`, from below.** With `1/√3 ≤ s` and `W ≤ ω²`: `V_k ≥ −(Σ_{m<M} s 9^{−m} a_m/(a_m² + W) +
s 9^{−M} (9/8)/a_M)`. -/
lemma series_ge_odd {k : ℤ} (ho : Odd k) {s W : ℝ} (hs : (Real.sqrt 3)⁻¹ ≤ s) (hW0 : 0 ≤ W)
    (hW : W ≤ (Real.pi * k / Real.log 3) ^ 2) (M : ℕ) :
    -(∑ m ∈ range M, s * (1 / 9) ^ m * aE m / (aE m ^ 2 + W) + s * (1 / 9) ^ M * (9 / 8) / aE M) ≤ Vser k := by
  have h := (Vser_hasSum k).neg
  rw [ho.neg_one_zpow] at h
  set p : ℕ → ℝ := fun m => (Real.sqrt 3)⁻¹ * (1 / 9) ^ m * aE m / (aE m ^ 2 + (Real.pi * k / Real.log 3) ^ 2) with hp
  have hp' : HasSum p (-Vser k) := by
    refine h.congr_fun fun m => ?_
    simp only [hp]; ring
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have hpos : ∀ m, 0 ≤ p m := fun m => by have := aE_pos m; simp only [hp]; positivity
  -- head
  have hsplit := hp'.summable.sum_add_tsum_nat_add M
  rw [hp'.tsum_eq] at hsplit
  have hhead : ∑ m ∈ range M, p m ≤ ∑ m ∈ range M, s * (1 / 9) ^ m * aE m / (aE m ^ 2 + W) := by
    refine Finset.sum_le_sum fun m _ => ?_
    have ha := aE_pos m
    simp only [hp]
    calc (Real.sqrt 3)⁻¹ * (1 / 9) ^ m * aE m / (aE m ^ 2 + (Real.pi * k / Real.log 3) ^ 2)
        ≤ s * (1 / 9) ^ m * aE m / (aE m ^ 2 + (Real.pi * k / Real.log 3) ^ 2) := by gcongr
      _ ≤ s * (1 / 9) ^ m * aE m / (aE m ^ 2 + W) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  -- tail: `p (i + M) ≤ s (1/9)^M (1/9)^i / a_M`
  have hgeo : HasSum (fun i : ℕ => s * (1 / 9) ^ M / aE M * (1 / 9) ^ i) (s * (1 / 9) ^ M * (9 / 8) / aE M) := by
    have := (hasSum_geometric_of_lt_one (r := (1 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left (s * (1 / 9) ^ M / aE M)
    have e : s * (1 / 9) ^ M * (9 / 8) / aE M = s * (1 / 9) ^ M / aE M * (1 - 1 / 9)⁻¹ := by norm_num; ring
    rw [e]
    exact this
  have htail : ∑' i : ℕ, p (i + M) ≤ s * (1 / 9) ^ M * (9 / 8) / aE M := by
    refine hasSum_le (fun i => ?_) ((hp'.summable.comp_injective (add_left_injective M)).hasSum) hgeo
    have ha := aE_pos (i + M)
    have haM : aE M ≤ aE (i + M) := by unfold aE; push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    simp only [hp, Function.comp]
    have hω : 0 ≤ (Real.pi * k / Real.log 3) ^ 2 := sq_nonneg _
    have hq : aE (i + M) / (aE (i + M) ^ 2 + (Real.pi * k / Real.log 3) ^ 2) ≤ 1 / aE M := by
      rw [div_le_div_iff₀ (by positivity) (aE_pos M)]
      nlinarith
    calc (Real.sqrt 3)⁻¹ * (1 / 9) ^ (i + M) * aE (i + M) / (aE (i + M) ^ 2 + (Real.pi * k / Real.log 3) ^ 2)
        = (Real.sqrt 3)⁻¹ * (1 / 9) ^ (i + M) * (aE (i + M) / (aE (i + M) ^ 2 + (Real.pi * k / Real.log 3) ^ 2)) := by
          ring
      _ ≤ s * (1 / 9) ^ (i + M) * (1 / aE M) := by gcongr
      _ = s * (1 / 9) ^ M / aE M * (1 / 9) ^ i := by rw [pow_add]; ring
  linarith

/-- The pole entry for even `k`, from below: `4s/(1 + 4W) ≤ p_k` for `s ≤ 1/√3`, `ω² ≤ W`. -/
lemma pole_ge_even' {k : ℤ} (he : Even k) {s W : ℝ} (_hs0 : 0 ≤ s) (hs : s ≤ (Real.sqrt 3)⁻¹)
    (hW : (Real.pi * k / Real.log 3) ^ 2 ≤ W) : 4 * s / (1 + 4 * W) ≤ poleCos (Real.log 3) k := by
  rw [poleCos_three, he.neg_one_zpow, mul_one]
  have hω : 0 ≤ (Real.pi * k / Real.log 3) ^ 2 := sq_nonneg _
  calc 4 * s / (1 + 4 * W) ≤ 4 * (Real.sqrt 3)⁻¹ / (1 + 4 * W) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
    _ ≤ 4 * (Real.sqrt 3)⁻¹ / (1 + 4 * (Real.pi * k / Real.log 3) ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- The pole entry for odd `k`, from below: `−4s/(1 + 4W) ≤ p_k` for `1/√3 ≤ s`, `0 ≤ W ≤ ω²`. -/
lemma pole_ge_odd' {k : ℤ} (ho : Odd k) {s W : ℝ} (hs : (Real.sqrt 3)⁻¹ ≤ s) (hW0 : 0 ≤ W)
    (hW : W ≤ (Real.pi * k / Real.log 3) ^ 2) : -(4 * s / (1 + 4 * W)) ≤ poleCos (Real.log 3) k := by
  rw [poleCos_three, ho.neg_one_zpow]
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have h1 : 4 * (Real.sqrt 3)⁻¹ / (1 + 4 * (Real.pi * k / Real.log 3) ^ 2) ≤ 4 * s / (1 + 4 * W) := by
    calc 4 * (Real.sqrt 3)⁻¹ / (1 + 4 * (Real.pi * k / Real.log 3) ^ 2) ≤ 4 * s / (1 + 4 * (Real.pi * k / Real.log 3) ^ 2) := by
          gcongr
      _ ≤ 4 * s / (1 + 4 * W) := by apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have : 4 * (Real.sqrt 3)⁻¹ * (-1 : ℝ) / (1 + 4 * (Real.pi * k / Real.log 3) ^ 2)
      = -(4 * (Real.sqrt 3)⁻¹ / (1 + 4 * (Real.pi * k / Real.log 3) ^ 2)) := by ring
  rw [this]
  linarith

/-- **The prime 2's cosine from above.** If `c ≤ |k r − 2j| ≤ 1` for `r = log 2/log 3`, `0 ≤ c`, `π₀ ≤ π`, then
`cos(πk log 2/log 3) ≤ cosT M (π₀ c) + 2 (π₀ c)^{2M}/(2M)!` (for `π₀ c ≤ M`). -/
lemma cos_mode_le (k : ℕ) (j : ℤ) {c π₀ : ℝ} (hc0 : 0 ≤ c) (hπ0 : 0 ≤ π₀) (hπ : π₀ ≤ Real.pi)
    (hlo : c ≤ |(k : ℝ) * (Real.log 2 / Real.log 3) - 2 * j|) (hhi : |(k : ℝ) * (Real.log 2 / Real.log 3) - 2 * j| ≤ 1)
    (M : ℕ) (hM : π₀ * c ≤ M) :
    Real.cos (Real.pi * k * Real.log 2 / Real.log 3) ≤ cosT M (π₀ * c) + 2 * ((π₀ * c) ^ (2 * M) / ((2 * M).factorial : ℝ)) := by
  set x := (k : ℝ) * (Real.log 2 / Real.log 3) - 2 * j with hx
  have e : Real.pi * k * Real.log 2 / Real.log 3 = Real.pi * x + j * (2 * Real.pi) := by
    rw [hx]; field_simp; ring
  rw [e, Real.cos_add_int_mul_two_pi, ← Real.cos_abs, abs_mul, abs_of_pos Real.pi_pos]
  have hpi := Real.pi_pos
  have h1 : π₀ * c ≤ Real.pi * |x| := mul_le_mul hπ hlo hc0 hpi.le
  have h2 : Real.pi * |x| ≤ Real.pi := by nlinarith [abs_nonneg x]
  have h3 := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hπ0 hc0) h2 h1
  have h4 := cosT_bound M (π₀ * c) (by rw [abs_of_nonneg (mul_nonneg hπ0 hc0)]; exact hM)
  rw [abs_of_nonneg (mul_nonneg hπ0 hc0)] at h4
  have h5 := (abs_le.mp h4).2
  linarith

end RH.OddThree

#print axioms RH.OddThree.series_ge_even
#print axioms RH.OddThree.series_ge_odd
#print axioms RH.OddThree.pole_ge_even'
#print axioms RH.OddThree.pole_ge_odd'
#print axioms RH.OddThree.cos_mode_le

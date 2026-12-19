import YMCentre.Toy2D.CentreStrict

/-!
# Strict centre-sector positivity and the twist/flux decay (`YMCentre/Toy2D/CentreDecay.lean`)

[AUTHOR: Claude (CLAUDE-T11-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T11-A (i), draft in `scratch/claude/t11/`. Twisted SU(2) torus `torusZ m n β tw`
(`L_s = m+1 ≥ 1`, `L_t = n+1 ≥ 1`, area `A = L_s L_t`), every `β > 0`. Write `Z := Z_β^A`.

* `torusZe_zero_eq`/`torusZe_one_eq`: `Z_e(0) = Z (1 + N₀)`, `Z_e(1) = Z N₁`.
* **`torusZe_pos`**: `0 < Z_e(0)` (term `ĉ_0 = 1`) and `0 < Z_e(1)` (term `ĉ_1^A > 0`).
* **`torusZe_one_lt_zero`**: `Z_e(1) < Z_e(0)` (termwise `ĉ_{2j+1} < ĉ_{2j}`, strict), so
  `torusZe_ratio_lt_one`: `Z_e(1)/Z_e(0) < 1`, and `torusZ_one_pos`: `0 < Z[1] < Z[0]`.
* **`torusZe_flux_bounds`** (centre-odd / electric-flux free energy, two-sided):
  `(8/(β+16)) ĉ_1^A ≤ Z_e(1)/Z_e(0) ≤ ((β+6)/6) ĉ_1^A`.
* **`torusZ_twist_decay`** ('t Hooft twist ratio, two-sided, exponential form):
  `(8/(β+16)) e^{−σA} ≤ 1 − Z[1]/Z[0] ≤ ((β+6)/3) e^{−σA}` with `σ = −log ĉ_1 > 0`; so `Z[1]/Z[0] → 1`
  exponentially in `A`, at exactly the rate `σ` (upper and lower bound share it).
Gates. K1: everything here is a statement about the SU(2) coefficients `ĉ_k` and the `ℤ₂` grading
already in tree; it is NOT a K1 discriminator (see `U1Sectors`: the 2D U(1) torus has exact twins).
K2: `σ = −log ĉ_1`, `ĉ` = PATH_PLAN `cHat` verbatim (`ĉ_1` = fundamental, doubled-spin index 1).
K3: all `m n : ℕ`, i.e. every `L_s, L_t ≥ 1`, including `L_t = 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

variable (m n : ℕ) {β : ℝ}

theorem area_pos : 1 ≤ (m + 1) * (n + 1) :=
  Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero m) (Nat.succ_ne_zero n))

theorem torusZe_zero_eq (hβ : 0 < β) :
    torusZe m n β 0 = Zβ β ^ ((m + 1) * (n + 1)) * (1 + N0 β ((m + 1) * (n + 1))) := by
  have h := torusZe_zero_sub_one m n hβ
  have hZ : Zβ β ^ ((m + 1) * (n + 1)) ≠ 0 := pow_ne_zero _ (Zβ_pos β).ne'
  rw [sub_eq_iff_eq_add, div_eq_iff hZ] at h
  rw [h]; ring

theorem torusZe_one_eq (hβ : 0 < β) :
    torusZe m n β 1 = Zβ β ^ ((m + 1) * (n + 1)) * N1 β ((m + 1) * (n + 1)) := by
  have h := hasSum_torusZe m n hβ 1
  simp only [zmod_two_val_one] at h
  rw [← h.tsum_eq, tsum_mul_left, N1]

theorem torusZ_zero_eq_N (hβ : 0 < β) :
    torusZ m n β 0 = Zβ β ^ ((m + 1) * (n + 1)) *
      (1 + N0 β ((m + 1) * (n + 1)) + N1 β ((m + 1) * (n + 1))) := by
  rw [torusZ_eq_sum_Ze, sum_zmod_two, ZMod.val_zero, zmod_two_val_one, torusZe_zero_eq m n hβ,
    torusZe_one_eq m n hβ]
  simp only [mul_zero, pow_zero, one_mul]
  ring

theorem torusZ_one_eq_N (hβ : 0 < β) :
    torusZ m n β 1 = Zβ β ^ ((m + 1) * (n + 1)) *
      (1 + N0 β ((m + 1) * (n + 1)) - N1 β ((m + 1) * (n + 1))) := by
  rw [torusZ_eq_sum_Ze, sum_zmod_two, ZMod.val_zero, zmod_two_val_one, torusZe_zero_eq m n hβ,
    torusZe_one_eq m n hβ]
  simp only [mul_one, pow_zero, pow_one, one_mul]
  ring

theorem N0_nonneg (hβ : 0 < β) (A : ℕ) : 0 ≤ N0 β A :=
  tsum_nonneg fun _ => pow_nonneg (cHat_pos hβ _).le A

/-- **Strict sector positivity**: `0 < Z_e(0)` and `0 < Z_e(1)`. -/
theorem torusZe_pos (hβ : 0 < β) : 0 < torusZe m n β 0 ∧ 0 < torusZe m n β 1 := by
  have hZ := pow_pos (Zβ_pos β) ((m + 1) * (n + 1))
  have h1 := (N1_le hβ (area_pos m n)).1
  have hc := pow_pos (cHat_pos hβ 1) ((m + 1) * (n + 1))
  rw [torusZe_zero_eq m n hβ, torusZe_one_eq m n hβ]
  exact ⟨mul_pos hZ (by linarith [N0_nonneg hβ ((m + 1) * (n + 1))]), mul_pos hZ (hc.trans_le h1)⟩

/-- **Strict sector ordering** `Z_e(1) < Z_e(0)`: termwise `ĉ_{2j+1}^A < ĉ_{2j}^A`. -/
theorem torusZe_one_lt_zero (hβ : 0 < β) : torusZe m n β 1 < torusZe m n β 0 := by
  have h0 := hasSum_torusZe m n hβ 0
  have h1 := hasSum_torusZe m n hβ 1
  simp only [ZMod.val_zero, add_zero, zmod_two_val_one] at h0 h1
  set A := (m + 1) * (n + 1)
  have hZ := pow_pos (Zβ_pos β) A
  have hA : A ≠ 0 := Nat.one_le_iff_ne_zero.mp (area_pos m n)
  refine hasSum_lt (f := fun j : ℕ => Zβ β ^ A * cHat β (2 * j + 1) ^ A)
    (g := fun j : ℕ => Zβ β ^ A * cHat β (2 * j) ^ A) (i := 0) (fun j => ?_) ?_ h1 h0
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cHat_pos hβ _).le
      (cHat_succ_lt hβ (2 * j)).le A) hZ.le
  · simp only [mul_zero, zero_add]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (cHat_succ_lt hβ 0) (cHat_pos hβ 1).le hA) hZ

theorem torusZe_ratio_lt_one (hβ : 0 < β) : torusZe m n β 1 / torusZe m n β 0 < 1 :=
  (div_lt_one (torusZe_pos m n hβ).1).mpr (torusZe_one_lt_zero m n hβ)

/-- `0 < Z[1] < Z[0]`. -/
theorem torusZ_one_pos (hβ : 0 < β) : 0 < torusZ m n β 1 ∧ torusZ m n β 1 < torusZ m n β 0 := by
  have e0 : torusZ m n β 0 = torusZe m n β 0 + torusZe m n β 1 := by
    rw [torusZ_zero_eq_N m n hβ, torusZe_zero_eq m n hβ, torusZe_one_eq m n hβ]; ring
  have e1 : torusZ m n β 1 = torusZe m n β 0 - torusZe m n β 1 := by
    rw [torusZ_one_eq_N m n hβ, torusZe_zero_eq m n hβ, torusZe_one_eq m n hβ]; ring
  have := torusZe_one_lt_zero m n hβ
  have := (torusZe_pos m n hβ).2
  rw [e0, e1]
  constructor <;> linarith

theorem one_add_N0_le (hβ : 0 < β) {A : ℕ} (hA : 1 ≤ A) : 1 + N0 β A ≤ (β + 16) / 8 := by
  have h := N0_le hβ hA
  have hc : cHat β 2 ^ A ≤ 1 := pow_le_one₀ (cHat_pos hβ 2).le (cHat_two_lt_one hβ).le
  have hb : 0 ≤ (β + 8) / 8 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hc hb]

/-- `N₁ < 1 + N₀` on every torus (this is `Z_e(1) < Z_e(0)`). -/
theorem N1_lt_one_add_N0 (hβ : 0 < β) :
    N1 β ((m + 1) * (n + 1)) < 1 + N0 β ((m + 1) * (n + 1)) := by
  have h := torusZe_one_lt_zero m n hβ
  rw [torusZe_one_eq m n hβ, torusZe_zero_eq m n hβ] at h
  exact lt_of_mul_lt_mul_left h (pow_pos (Zβ_pos β) _).le

/-- Two-sector algebra: `a = 1 + N₀`, `b = N₁`, `c = ĉ_1^A`. -/
theorem sector_alg {a b c : ℝ} (hβ : 0 < β) (ha1 : 1 ≤ a) (hl : c ≤ b)
    (hu : b ≤ (β + 6) / 6 * c) (hK : a ≤ (β + 16) / 8) (hba : b < a) (hc : 0 < c) :
    (8 / (β + 16) * c ≤ b / a ∧ b / a ≤ (β + 6) / 6 * c) ∧
      (8 / (β + 16) * c ≤ 1 - (a - b) / (a + b) ∧ 1 - (a - b) / (a + b) ≤ (β + 6) / 3 * c) := by
  have ha : 0 < a := by linarith
  have hb : 0 < b := hc.trans_le hl
  have hab : 0 < a + b := by linarith
  have h16 : (β + 16) ≠ 0 := (by linarith : (0 : ℝ) < β + 16).ne'
  have hlow : 8 / (β + 16) * c ≤ b / a := by
    rw [le_div_iff₀ ha]
    calc 8 / (β + 16) * c * a ≤ 8 / (β + 16) * c * ((β + 16) / 8) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
      _ = c := by field_simp
      _ ≤ b := hl
  have hup : b / a ≤ (β + 6) / 6 * c := by
    rw [div_le_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left ha1 (show 0 ≤ (β + 6) / 6 * c by positivity)]
  have e : 1 - (a - b) / (a + b) = 2 * b / (a + b) := by
    rw [eq_div_iff hab.ne', sub_mul, div_mul_cancel₀ _ hab.ne']
    ring
  refine ⟨⟨hlow, hup⟩, ?_, ?_⟩
  · rw [e]
    refine hlow.trans ?_
    rw [div_le_div_iff₀ ha hab]
    nlinarith
  · rw [e, div_le_iff₀ hab]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ a + b by linarith)
      (show 0 ≤ (β + 6) / 3 * c by positivity)]

theorem sector_alg_torus (hβ : 0 < β) :
    (8 / (β + 16) * cHat β 1 ^ ((m + 1) * (n + 1)) ≤
        N1 β ((m + 1) * (n + 1)) / (1 + N0 β ((m + 1) * (n + 1))) ∧
      N1 β ((m + 1) * (n + 1)) / (1 + N0 β ((m + 1) * (n + 1))) ≤
        (β + 6) / 6 * cHat β 1 ^ ((m + 1) * (n + 1))) ∧
    (8 / (β + 16) * cHat β 1 ^ ((m + 1) * (n + 1)) ≤
        1 - (1 + N0 β ((m + 1) * (n + 1)) - N1 β ((m + 1) * (n + 1))) /
          (1 + N0 β ((m + 1) * (n + 1)) + N1 β ((m + 1) * (n + 1))) ∧
      1 - (1 + N0 β ((m + 1) * (n + 1)) - N1 β ((m + 1) * (n + 1))) /
          (1 + N0 β ((m + 1) * (n + 1)) + N1 β ((m + 1) * (n + 1))) ≤
        (β + 6) / 3 * cHat β 1 ^ ((m + 1) * (n + 1))) :=
  sector_alg hβ (le_add_of_nonneg_right (N0_nonneg hβ _)) (N1_le hβ (area_pos m n)).1
    (N1_le hβ (area_pos m n)).2 (one_add_N0_le hβ (area_pos m n)) (N1_lt_one_add_N0 m n hβ)
    (pow_pos (cHat_pos hβ 1) _)

/-- **Centre-odd (electric-flux) sector, two-sided**:
`(8/(β+16)) ĉ_1^A ≤ Z_e(1)/Z_e(0) ≤ ((β+6)/6) ĉ_1^A`. -/
theorem torusZe_flux_bounds (hβ : 0 < β) :
    8 / (β + 16) * cHat β 1 ^ ((m + 1) * (n + 1)) ≤ torusZe m n β 1 / torusZe m n β 0 ∧
      torusZe m n β 1 / torusZe m n β 0 ≤ (β + 6) / 6 * cHat β 1 ^ ((m + 1) * (n + 1)) := by
  have hZ : Zβ β ^ ((m + 1) * (n + 1)) ≠ 0 := pow_ne_zero _ (Zβ_pos β).ne'
  rw [torusZe_one_eq m n hβ, torusZe_zero_eq m n hβ, mul_div_mul_left _ _ hZ]
  exact (sector_alg_torus m n hβ).1

/-- The string-tension rate `σ = −log ĉ_1` is strictly positive, and `ĉ_1^A = e^{−σA}`. -/
theorem sigma_pos (hβ : 0 < β) : 0 < -Real.log (cHat β 1) :=
  neg_pos.mpr (Real.log_neg (cHat_pos hβ 1) (cHat_one_lt_one hβ))

theorem cHat_one_pow_eq_exp (hβ : 0 < β) (A : ℕ) :
    cHat β 1 ^ A = Real.exp (-(-Real.log (cHat β 1)) * (A : ℝ)) := by
  rw [neg_neg, mul_comm, ← Real.log_pow, Real.exp_log (pow_pos (cHat_pos hβ 1) A)]

/-- **'t Hooft twist decay, two-sided** (`σ = −log ĉ_1 > 0`, `A = L_s L_t`):
`(8/(β+16)) e^{−σA} ≤ 1 − Z[1]/Z[0] ≤ ((β+6)/3) e^{−σA}`. -/
theorem torusZ_twist_decay (hβ : 0 < β) :
    8 / (β + 16) * Real.exp (-(-Real.log (cHat β 1)) * (((m + 1) * (n + 1) : ℕ) : ℝ)) ≤
        1 - torusZ m n β 1 / torusZ m n β 0 ∧
      1 - torusZ m n β 1 / torusZ m n β 0 ≤
        (β + 6) / 3 * Real.exp (-(-Real.log (cHat β 1)) * (((m + 1) * (n + 1) : ℕ) : ℝ)) := by
  have hZ : Zβ β ^ ((m + 1) * (n + 1)) ≠ 0 := pow_ne_zero _ (Zβ_pos β).ne'
  rw [← cHat_one_pow_eq_exp hβ, torusZ_one_eq_N m n hβ, torusZ_zero_eq_N m n hβ,
    mul_div_mul_left _ _ hZ]
  exact (sector_alg_torus m n hβ).2

end YMCentre.Toy2D

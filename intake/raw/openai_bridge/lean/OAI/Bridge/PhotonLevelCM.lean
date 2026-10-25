import OAI.Bridge.PhotonTargetEta0

/-!
# The photon levels of `η₀`, constructed (2026-10-22)

Every theorem on photon levels (`TailOpenAI`, `TailEventually`, `LevelTower`, `PhotonLevelSignal`, …) takes
`levels : ℕ → PhotonLevel photonTargetEta0` as a hypothesis. This file constructs them.

The target `photonTargetEta0` (`PhotonTargetEta0`) is OpenAI's `ℤ[ω]` lattice theta: `Q = 3`, `b(n) = r(n)/6`,
`r(n) = #{(x, y) : x² − xy + y² = n}`, with the weight-1 law `θ_b(1/y) = y·θ_b(y)` coming from OpenAI's
`HeckeTheta.pair` (`theta_bEta0_fe`). A level needs weight 2: `θ_S(1/y) = y²·θ_S(y)`.

**The construction.** For `j ≥ 1` put `q = 3j` and `θ_S(t) = 36 · θ_b(t/√j) · θ_b(t√j)`. The weight-1 law, used at
`y√j` and `y/√j`, swaps the two factors under `t ↦ 1/t` and gives `θ_S(1/y) = y²·θ_S(y)`. In the variable
`e^{−2πt/√(3j)}` the product's coefficients are `S(n) = 36 Σ_{k + l = n, j | l} b(k) b(l/j)`. Below `n = j` only
`l = 0` occurs, so `S(n) = 36 b(0) b(n) = 6 b(n)`: the window is `N = j`.

* `card_fiber_le_sqrt`, `norm_bEta0_le_sqrt` (**proved**): `r(n) ≤ 3(2⌊√(4n)⌋ + 1)`, so `‖b(n)‖ ≤ 2(√n + 1)` (for each
  `x` at most two `y`, and `3x² ≤ 4n`).
* `photonLevel j` (**defined, all fields proved**): the level at `q = 3j`, window `N = j`, `C = 576`.
-/

namespace OAI

noncomputable section
open Filter Topology Complex Set
open scoped Real

namespace Bridge.PhotonLevelCM
open SevenEighths Bridge.CMStrip Bridge.CMStrip.ThetaAux Bridge.PhotonEta0 Bridge.PhotonLevels

/-! ## `r(n) = O(√n)` -/

lemma four_norm (x y : ℤ) : 4 * (x ^ 2 - x * y + y ^ 2) = 3 * x ^ 2 + (2 * y - x) ^ 2 := by ring

lemma sign_mem (z : ℤ) : Int.sign z ∈ Finset.Icc (-1 : ℤ) 1 := by
  rw [Finset.mem_Icc]
  rcases lt_trichotomy z 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
  · rw [h, Int.sign_zero]; norm_num
  · rw [Int.sign_eq_one_of_pos h]; norm_num

/-- **`r(n) ≤ 3(2⌊√(4n)⌋ + 1)`.** -/
theorem card_fiber_le_sqrt (n : ℕ) : Nat.card (normNat ⁻¹' {n}) ≤ 3 * (2 * Nat.sqrt (4 * n) + 1) := by
  set M : ℕ := Nat.sqrt (4 * n)
  set T : Finset (ℤ × ℤ) := Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-1 : ℤ) 1 with hT
  have hnorm : ∀ p ∈ normNat ⁻¹' {n}, p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = (n : ℤ) := fun p hp => by
    have hp' : normNat p = n := hp
    rw [← normNat_cast_int, hp']
  have hmem : ∀ p ∈ normNat ⁻¹' {n}, (p.1, Int.sign (2 * p.2 - p.1)) ∈ T := fun p hp => by
    have h4 := hnorm p hp
    have hx : 3 * p.1 ^ 2 ≤ 4 * (n : ℤ) := by
      have := four_norm p.1 p.2; rw [h4] at this; nlinarith [sq_nonneg (2 * p.2 - p.1)]
    have habs : p.1.natAbs ≤ M := by
      apply Nat.le_sqrt.mpr
      have : (p.1.natAbs : ℤ) * p.1.natAbs ≤ 4 * n := by
        rw [Int.natAbs_mul_self' p.1]; nlinarith [sq_nonneg p.1]
      exact_mod_cast this
    rw [hT, Finset.mem_product]
    refine ⟨?_, sign_mem _⟩
    rw [Finset.mem_Icc]
    have hab : |p.1| ≤ (M : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast habs
    exact abs_le.mp hab
  let f : (normNat ⁻¹' {n}) → (T : Set (ℤ × ℤ)) := fun p => ⟨_, hmem p.1 p.2⟩
  have hf : Function.Injective f := by
    rintro ⟨p, hp⟩ ⟨p', hp'⟩ h
    simp only [f, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 := four_norm p.1 p.2
    have e2 := four_norm p'.1 p'.2
    rw [hnorm p hp] at e1
    rw [hnorm p' hp'] at e2
    have hsq : (2 * p.2 - p.1) ^ 2 = (2 * p'.2 - p'.1) ^ 2 := by rw [h1] at e1 ⊢; linarith
    have habs : |2 * p.2 - p.1| = |2 * p'.2 - p'.1| := by
      rwa [sq_eq_sq_iff_abs_eq_abs] at hsq
    have hz : 2 * p.2 - p.1 = 2 * p'.2 - p'.1 := by
      rw [← Int.sign_mul_abs (2 * p.2 - p.1), ← Int.sign_mul_abs (2 * p'.2 - p'.1), h2, habs]
    have hy : p.2 = p'.2 := by rw [h1] at hz; linarith
    exact Subtype.ext (Prod.ext h1 hy)
  have hcard := Nat.card_le_card_of_injective f hf
  have hT' : Nat.card (T : Set (ℤ × ℤ)) = 3 * (2 * M + 1) := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hT, Finset.card_product, Int.card_Icc, Int.card_Icc]
    have e1 : (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, Int.toNat_natCast]
    norm_num
    ring
  rw [hT'] at hcard
  exact hcard

/-- **`‖b(n)‖ ≤ 2(√n + 1)`.** -/
theorem norm_bEta0_le_sqrt (n : ℕ) : ‖bEta0 n‖ ≤ 2 * (Real.sqrt n + 1) := by
  rw [norm_bEta0]
  have h := card_fiber_le_sqrt n
  have hs : (Nat.sqrt (4 * n) : ℝ) ≤ 2 * Real.sqrt n := by
    have := Real.nat_sqrt_le_real_sqrt (a := 4 * n)
    have h4 : Real.sqrt ((4 * n : ℕ) : ℝ) = 2 * Real.sqrt n := by
      push_cast
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith
  have hc : (Nat.card (normNat ⁻¹' {n}) : ℝ) ≤ 3 * (2 * (Nat.sqrt (4 * n) : ℝ) + 1) := by
    exact_mod_cast h
  have := Real.sqrt_nonneg n
  nlinarith

/-! ## The level coefficients -/

/-- `b` spread onto the multiples of `j`: `b(l/j)` if `j ∣ l`, else `0`. -/
def spread (j l : ℕ) : ℂ := if j ∣ l then bEta0 (l / j) else 0

/-- **The level coefficients** `S(n) = 36 Σ_{k + l = n} b(k) · spread_j(l)`. -/
def levelCoeff (j n : ℕ) : ℂ := 36 * ∑ kl ∈ Finset.antidiagonal n, bEta0 kl.1 * spread j kl.2

theorem spread_zero (j : ℕ) : spread j 0 = (6 : ℂ)⁻¹ := by
  simp [spread, bEta0_zero]

theorem norm_spread_le (j l : ℕ) : ‖spread j l‖ ≤ 2 * (Real.sqrt l + 1) := by
  unfold spread
  split_ifs
  · refine (norm_bEta0_le_sqrt _).trans ?_
    gcongr
    exact_mod_cast Nat.div_le_self l j
  · simp; positivity

/-- **The window:** below `n = j` the level coefficients are `6 b(n)`. -/
theorem levelCoeff_window {j n : ℕ} (hn : n < j) : levelCoeff j n = 6 * bEta0 n := by
  unfold levelCoeff
  rw [Finset.sum_eq_single (n, 0)]
  · rw [spread_zero]; ring
  · rintro ⟨k, l⟩ hkl hne
    rw [Finset.mem_antidiagonal] at hkl
    have hl : l ≠ 0 := by rintro rfl; simp at hkl; exact hne (by simp [hkl])
    have hlj : ¬ j ∣ l := fun hd => hl (Nat.eq_zero_of_dvd_of_lt hd (by omega))
    simp [spread, hlj]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by simp)) h

/-- **The difference bound:** `‖S(n) − 6 b(n)‖ ≤ 576 n²`, at every level. -/
theorem levelCoeff_diff_bound (j n : ℕ) : ‖levelCoeff j n - 6 * bEta0 n‖ ≤ 576 * (n : ℝ) ^ 2 := by
  have hmem : (n, 0) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (by simp)
  have hsplit : levelCoeff j n - 6 * bEta0 n =
      36 * ∑ kl ∈ (Finset.antidiagonal n).erase (n, 0), bEta0 kl.1 * spread j kl.2 := by
    unfold levelCoeff
    rw [← Finset.add_sum_erase _ _ hmem, spread_zero]
    ring
  rw [hsplit, norm_mul]
  have hterm : ∀ kl ∈ (Finset.antidiagonal n).erase (n, 0),
      ‖bEta0 kl.1 * spread j kl.2‖ ≤ 16 * (n : ℝ) := by
    intro kl hkl
    have hkl' := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hkl)
    have hk : kl.1 ≤ n := by omega
    have hl : kl.2 ≤ n := by omega
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exfalso
        have := Finset.mem_of_mem_erase hkl
        rw [Finset.mem_antidiagonal] at this
        exact (Finset.ne_of_mem_erase hkl) (Prod.ext (by omega) (by omega))
      · exact h
    have hsn : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn1)
    have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hb := (norm_bEta0_le_sqrt kl.1).trans
      (show 2 * (Real.sqrt kl.1 + 1) ≤ 2 * (Real.sqrt n + 1) by gcongr)
    have hs := (norm_spread_le j kl.2).trans
      (show 2 * (Real.sqrt kl.2 + 1) ≤ 2 * (Real.sqrt n + 1) by gcongr)
    rw [norm_mul]
    calc ‖bEta0 kl.1‖ * ‖spread j kl.2‖ ≤ (2 * (Real.sqrt n + 1)) * (2 * (Real.sqrt n + 1)) :=
          mul_le_mul hb hs (norm_nonneg _) (by positivity)
      _ ≤ 16 * (n : ℝ) := by nlinarith
  have hcard : ((Finset.antidiagonal n).erase (n, 0)).card = n := by
    rw [Finset.card_erase_of_mem hmem, Finset.Nat.card_antidiagonal]; simp
  calc ‖(36 : ℂ)‖ * ‖∑ kl ∈ (Finset.antidiagonal n).erase (n, 0), bEta0 kl.1 * spread j kl.2‖
      ≤ 36 * ∑ kl ∈ (Finset.antidiagonal n).erase (n, 0), ‖bEta0 kl.1 * spread j kl.2‖ := by
        rw [show ‖(36 : ℂ)‖ = 36 by norm_num]
        gcongr
        exact norm_sum_le _ _
    _ ≤ 36 * ∑ _kl ∈ (Finset.antidiagonal n).erase (n, 0), 16 * (n : ℝ) := by
        gcongr with kl hkl
        exact hterm kl hkl
    _ = 576 * (n : ℝ) ^ 2 := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring

/-! ## The weight-2 law: the level theta is a product of two target thetas -/

/-- The level's exponential `e_n = e^{−2πnt/√(3j)}`. -/
def ex (j : ℕ) (t : ℝ) (n : ℕ) : ℂ := ((Real.exp (-2 * π * n * t / Real.sqrt (3 * j)) : ℝ) : ℂ)

theorem ex_add (j : ℕ) (t : ℝ) (k l : ℕ) : ex j t (k + l) = ex j t k * ex j t l := by
  unfold ex
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  push_cast
  ring

theorem summable_of_poly {a : ℕ → ℂ} {A : ℝ} (ha : ∀ n, ‖a n‖ ≤ A * ((n : ℝ) ^ 2 + 1))
    {j : ℕ} (hj : 0 < j) {t : ℝ} (ht : 0 < t) : Summable fun n => ‖a n * ex j t n‖ := by
  have hq : (0 : ℝ) < 3 * j := by positivity
  have hr : 0 < 2 * π / Real.sqrt (3 * j) * t := mul_pos (rate_pos hq) ht
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (((Real.summable_pow_mul_exp_neg_nat_mul 2 hr).add
      (Real.summable_pow_mul_exp_neg_nat_mul 0 hr)).mul_left A)
  unfold ex
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, exp_term]
  have hA : 0 ≤ A := le_trans (norm_nonneg _) ((ha 0).trans (by simp))
  calc ‖a n‖ * Real.exp (-(2 * π / Real.sqrt (3 * j) * t) * n)
      ≤ A * ((n : ℝ) ^ 2 + 1) * Real.exp (-(2 * π / Real.sqrt (3 * j) * t) * n) := by gcongr; exact ha n
    _ = A * ((n : ℝ) ^ 2 * Real.exp (-(2 * π / Real.sqrt (3 * j) * t) * n) +
          (n : ℝ) ^ 0 * Real.exp (-(2 * π / Real.sqrt (3 * j) * t) * n)) := by ring

theorem bEta0_poly (n : ℕ) : ‖bEta0 n‖ ≤ 5 * ((n : ℝ) ^ 2 + 1) := by
  have h := bEta0_bound n
  rw [bEta0_zero, norm_inv, show ‖(6 : ℂ)‖ = 6 by norm_num] at h
  nlinarith [sq_nonneg (n : ℝ)]

theorem spread_poly (j n : ℕ) : ‖spread j n‖ ≤ 5 * ((n : ℝ) ^ 2 + 1) := by
  unfold spread
  split_ifs
  · refine (bEta0_poly _).trans ?_
    gcongr
    exact_mod_cast Nat.div_le_self n j
  · simp; positivity

theorem sqrt3j {j : ℕ} : Real.sqrt (3 * j) = Real.sqrt 3 * Real.sqrt j :=
  Real.sqrt_mul (by norm_num) _

/-- The first factor: `Σ b(k) e_k = θ_b(t/√j)`. -/
theorem theta_first {j : ℕ} (hj : 0 < j) (t : ℝ) :
    ∑' k, bEta0 k * ex j t k = theta bEta0 3 (t / Real.sqrt j) := by
  unfold theta ex
  congr 1; funext k
  congr 3
  have hsj : 0 < Real.sqrt j := Real.sqrt_pos.mpr (by exact_mod_cast hj)
  rw [sqrt3j]
  field_simp

/-- The second factor: `Σ spread(l) e_l = θ_b(t√j)`. -/
theorem theta_second {j : ℕ} (hj : 0 < j) (t : ℝ) :
    ∑' l, spread j l * ex j t l = theta bEta0 3 (t * Real.sqrt j) := by
  have hinj : Function.Injective (fun m : ℕ => j * m) := fun a b h => by
    simpa [Nat.mul_right_inj hj.ne'] using h
  rw [← hinj.tsum_eq (f := fun l => spread j l * ex j t l)]
  · unfold theta
    congr 1; funext m
    simp only [spread, Nat.dvd_mul_right, if_true, Nat.mul_div_cancel_left m hj, ex]
    congr 3
    have hsj : 0 < Real.sqrt j := Real.sqrt_pos.mpr (by exact_mod_cast hj)
    have hs3 : 0 < Real.sqrt 3 := by positivity
    have hjj := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) j)
    rw [sqrt3j]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (2 * π * (m : ℝ) * t * Real.sqrt 3) * hjj
  · intro l hl
    simp only [Function.mem_support, ne_eq] at hl
    by_cases hd : j ∣ l
    · obtain ⟨m, rfl⟩ := hd; exact ⟨m, rfl⟩
    · exact absurd (by simp [spread, hd]) hl

/-- **The level theta is `36 θ_b(t/√j) θ_b(t√j)`.** -/
theorem theta_level {j : ℕ} (hj : 0 < j) {t : ℝ} (ht : 0 < t) :
    theta (levelCoeff j) (3 * j) t = 36 * (theta bEta0 3 (t / Real.sqrt j) * theta bEta0 3 (t * Real.sqrt j)) := by
  rw [← theta_first hj, ← theta_second hj,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_of_poly bEta0_poly hj ht) (summable_of_poly (spread_poly j) hj ht),
    ← tsum_mul_left]
  unfold theta
  congr 1; funext n
  have h : ∑ kl ∈ Finset.antidiagonal n, bEta0 kl.1 * ex j t kl.1 * (spread j kl.2 * ex j t kl.2) =
      (∑ kl ∈ Finset.antidiagonal n, bEta0 kl.1 * spread j kl.2) * ex j t n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.mem_antidiagonal] at hkl
    rw [← hkl, ex_add]; ring
  rw [h, levelCoeff]
  unfold ex
  push_cast
  ring

/-- **The weight-2 law of the level** `θ_S(1/y) = y² θ_S(y)`, from the target's weight-1 law. -/
theorem levelCoeff_fricke {j : ℕ} (hj : 0 < j) {y : ℝ} (hy : 0 < y) :
    theta (levelCoeff j) (3 * j) (1 / y) = ((y : ℂ) ^ 2) * theta (levelCoeff j) (3 * j) y := by
  have hsj : 0 < Real.sqrt j := Real.sqrt_pos.mpr (by exact_mod_cast hj)
  rw [theta_level hj (by positivity), theta_level hj hy]
  have e1 : 1 / y / Real.sqrt j = 1 / (y * Real.sqrt j) := by field_simp
  have e2 : 1 / y * Real.sqrt j = 1 / (y / Real.sqrt j) := by field_simp
  rw [e1, e2, theta_bEta0_fe (by positivity), theta_bEta0_fe (by positivity)]
  have hsj' : ((Real.sqrt j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsj.ne'
  push_cast
  field_simp

/-! ## The photon levels -/

/-- **The photon level of `η₀` at `q = 3j`**: window `N = j`, constant `C = 576`. -/
def photonLevel (j : ℕ) (hj : 0 < j) : PhotonLevel photonTargetEta0 where
  S := levelCoeff j
  q := 3 * j
  q_pos := by positivity
  Q_le := by
    show (3 : ℝ) ≤ 3 * j
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  N := j
  N_pos := hj
  window := fun _ hn => levelCoeff_window hn
  C := 576
  diff_bound := levelCoeff_diff_bound j
  fricke := fun _ hy => levelCoeff_fricke hj hy

/-- **The photon tower of levels**, `k ↦ photonLevel (k + 1)`: `q_k = 3(k + 1)`, `N_k = k + 1`. -/
def photonLevels (k : ℕ) : PhotonLevel photonTargetEta0 := photonLevel (k + 1) k.succ_pos

theorem photonLevels_N : Tendsto (fun k => (photonLevels k).N) atTop atTop :=
  tendsto_add_atTop_nat 1

theorem photonLevels_q : Tendsto (fun k => (photonLevels k).q) atTop atTop := by
  show Tendsto (fun k : ℕ => (3 : ℝ) * ((k + 1 : ℕ) : ℝ)) atTop atTop
  exact (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop (by norm_num)

/-! ## The uniform coefficient bound `‖S(n)‖ ≤ 600 n^{3/2}` -/

lemma four_norm' (x y : ℤ) : 4 * (x ^ 2 - x * y + y ^ 2) = 3 * y ^ 2 + (2 * x - y) ^ 2 := by ring

lemma natAbs_le_of_three_sq {x : ℤ} {n : ℕ} (h : 3 * x ^ 2 ≤ 4 * (n : ℤ)) : x.natAbs ≤ Nat.sqrt (4 * n) := by
  apply Nat.le_sqrt.mpr
  have : (x.natAbs : ℤ) * x.natAbs ≤ 4 * n := by
    rw [Int.natAbs_mul_self' x]; nlinarith [sq_nonneg x]
  exact_mod_cast this

/-- **The lattice-point count** `Σ_{k ≤ n} r(k) ≤ (2⌊√(4n)⌋ + 1)²`. -/
theorem sum_card_fiber_le (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.card (normNat ⁻¹' {k}) ≤ (2 * Nat.sqrt (4 * n) + 1) ^ 2 := by
  set M : ℕ := Nat.sqrt (4 * n)
  set box : Finset (ℤ × ℤ) := Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M with hbox
  have hcoord : ∀ x : ℤ, x.natAbs ≤ M → x ∈ Finset.Icc (-(M : ℤ)) M := fun x hx => by
    rw [Finset.mem_Icc]
    have hab : |x| ≤ (M : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hx
    exact abs_le.mp hab
  have hin : ∀ p : ℤ × ℤ, normNat p ≤ n → p ∈ box := fun p hp => by
    have hpi : p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 ≤ (n : ℤ) := by rw [← normNat_cast_int]; exact_mod_cast hp
    have hx : 3 * p.1 ^ 2 ≤ 4 * (n : ℤ) := by
      have := four_norm p.1 p.2; nlinarith [sq_nonneg (2 * p.2 - p.1)]
    have hy : 3 * p.2 ^ 2 ≤ 4 * (n : ℤ) := by
      have := four_norm' p.1 p.2; nlinarith [sq_nonneg (2 * p.1 - p.2)]
    rw [hbox, Finset.mem_product]
    exact ⟨hcoord _ (natAbs_le_of_three_sq hx), hcoord _ (natAbs_le_of_three_sq hy)⟩
  have hfib : ∀ k ∈ Finset.range (n + 1),
      Nat.card (normNat ⁻¹' {k}) = (box.filter (fun p => normNat p = k)).card := fun k hk => by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hset : normNat ⁻¹' {k} = ↑(box.filter (fun p => normNat p = k)) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_filter, Set.mem_setOf_eq]
      exact ⟨fun h => ⟨hin p (h ▸ hkn), h⟩, fun h => h.2⟩
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hdisj : ∀ k ∈ Finset.range (n + 1), ∀ l ∈ Finset.range (n + 1), k ≠ l →
      Disjoint (box.filter (fun p => normNat p = k)) (box.filter (fun p => normNat p = l)) :=
    fun k _ l _ hkl => Finset.disjoint_filter.mpr fun p _ h1 h2 => hkl (h1 ▸ h2)
  rw [Finset.sum_congr rfl hfib, ← Finset.card_biUnion hdisj]
  calc ((Finset.range (n + 1)).biUnion fun k => box.filter (fun p => normNat p = k)).card
      ≤ box.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun k _ => Finset.filter_subset _ _)
    _ = (2 * M + 1) ^ 2 := by
        rw [hbox, Finset.card_product, Int.card_Icc]
        have e1 : (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [e1, Int.toNat_natCast]; ring

/-- `Σ_{k ≤ n} ‖b(k)‖ ≤ 25n/6` for `n ≥ 1`. -/
theorem sum_norm_bEta0_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), ‖bEta0 k‖ ≤ 25 * (n : ℝ) / 6 := by
  simp_rw [norm_bEta0]
  rw [← Finset.sum_div]
  have h := sum_card_fiber_le n
  have hc : (∑ k ∈ Finset.range (n + 1), (Nat.card (normNat ⁻¹' {k}) : ℝ)) ≤
      (2 * (Nat.sqrt (4 * n) : ℝ) + 1) ^ 2 := by exact_mod_cast h
  have hs : (Nat.sqrt (4 * n) : ℝ) ≤ 2 * Real.sqrt n := by
    have := Real.nat_sqrt_le_real_sqrt (a := 4 * n)
    have h4 : Real.sqrt ((4 * n : ℕ) : ℝ) = 2 * Real.sqrt n := by
      push_cast
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith
  have hsn : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hM0 : (0 : ℝ) ≤ Nat.sqrt (4 * n) := Nat.cast_nonneg _
  have : (2 * (Nat.sqrt (4 * n) : ℝ) + 1) ^ 2 ≤ 25 * n := by nlinarith
  rw [div_le_div_iff_of_pos_right (by norm_num)]
  linarith

theorem rpow_three_halves (n : ℕ) : (n : ℝ) ^ ((3 : ℝ) / 2) = n * Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn', Real.rpow_one, Real.sqrt_eq_rpow]

/-- **The uniform bound** `‖S_j(n)‖ ≤ 600 n^{3/2}`, at every level `j` (so `α = 3/2 < 2`). -/
theorem norm_levelCoeff_le (j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ‖levelCoeff j n‖ ≤ 600 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [rpow_three_halves]
  have hsn : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hspread : ∀ kl ∈ Finset.antidiagonal n, ‖spread j kl.2‖ ≤ 2 * (Real.sqrt n + 1) := fun kl hkl => by
    have hl : kl.2 ≤ n := by rw [Finset.mem_antidiagonal] at hkl; omega
    exact (norm_spread_le j kl.2).trans (by gcongr)
  have hsum : ∑ kl ∈ Finset.antidiagonal n, ‖bEta0 kl.1‖ = ∑ k ∈ Finset.range (n + 1), ‖bEta0 k‖ :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ => ‖bEta0 a‖) n
  unfold levelCoeff
  rw [norm_mul, show ‖(36 : ℂ)‖ = 36 by norm_num]
  calc 36 * ‖∑ kl ∈ Finset.antidiagonal n, bEta0 kl.1 * spread j kl.2‖
      ≤ 36 * ∑ kl ∈ Finset.antidiagonal n, ‖bEta0 kl.1‖ * (2 * (Real.sqrt n + 1)) := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kl hkl => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hspread kl hkl) (norm_nonneg _)
    _ = 72 * (Real.sqrt n + 1) * ∑ k ∈ Finset.range (n + 1), ‖bEta0 k‖ := by
        rw [← Finset.sum_mul, hsum]; ring
    _ ≤ 72 * (Real.sqrt n + 1) * (25 * (n : ℝ) / 6) := by
        gcongr; exact sum_norm_bEta0_le hn
    _ ≤ 600 * ((n : ℝ) * Real.sqrt n) := by
        have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith

/-- **The photon levels meet `hS`** with `A = 600`, `α = 3/2`. -/
theorem photonLevels_coeff_bound : ∀ k n, 1 ≤ n →
    ‖(photonLevels k).S n‖ ≤ 600 * (n : ℝ) ^ ((3 : ℝ) / 2) :=
  fun k _ hn => norm_levelCoeff_le (k + 1) hn

end Bridge.PhotonLevelCM

end

end OAI

#print axioms OAI.Bridge.PhotonLevelCM.norm_bEta0_le_sqrt
#print axioms OAI.Bridge.PhotonLevelCM.levelCoeff_window
#print axioms OAI.Bridge.PhotonLevelCM.levelCoeff_diff_bound
#print axioms OAI.Bridge.PhotonLevelCM.levelCoeff_fricke
#print axioms OAI.Bridge.PhotonLevelCM.photonLevel
#print axioms OAI.Bridge.PhotonLevelCM.photonLevels_q
#print axioms OAI.Bridge.PhotonLevelCM.photonLevels_coeff_bound

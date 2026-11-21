/-! ## N4s: the Stepanov count is the bound (explicit witnesses, with a hook for the multiplicity) -/

/-- The multiplicity window of the size windows, `x^{1/2−ε} ≤ m ≤ x^{1/2+ε/2}`. On the proof path it is the hook where a
constructed multiplicity (a cyclic code's, an auxiliary's) is plugged into `stepanovAt_of_le_mult`. -/
def MultWindow (ε x : ℝ) (m : ℕ) : Prop := x ^ ((1 : ℝ) / 2 - ε) ≤ m ∧ (m : ℝ) ≤ x ^ ((1 : ℝ) / 2 + ε / 2)

/-- **The Stepanov count from the bound, at a given multiplicity.** For any `m` in the multiplicity window, the witnesses
`n = nT = nT2 = ⌈x m⌉`, `b = 1`, `k = x m`, `aE = Err = 0`, `S = 4 o x^{1/2+ε}` satisfy the size windows, and the count
inequality is then `G ≤ 4(o + 1) x^{1/2+ε} + 4/x`; so `G ≤ 4(o + 1) x^{1/2+ε}` gives `StepanovAt`. On the proof path it shows
that the count carries no content beyond the bound on `G`: N4s is N4 (`windowBound_iff_stepanov`). -/
theorem stepanovAt_of_le_mult {o : ℕ} {C ε x G : ℝ} (m : ℕ) (hm : MultWindow ε x m) (hC : 0 ≤ C) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (hx : 3 ≤ x) (hbig : 26 ≤ x ^ (3 * ε / 8))
    (hG : G ≤ 4 * o * x ^ ((1 : ℝ) / 2 + ε) + 4 * x ^ ((1 : ℝ) / 2 + ε)) : StepanovAt o C ε x G := by
  obtain ⟨hm1, hm2⟩ := hm
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hu1 : 1 ≤ x ^ ((1 : ℝ) / 2 - ε) := Real.one_le_rpow hx1 (by linarith)
  have hmR : (1 : ℝ) ≤ m := hu1.trans hm1
  set n : ℕ := ⌈x * m⌉₊ with hn
  have hn1 : x * m ≤ n := Nat.le_ceil _
  have hnR : (1 : ℝ) ≤ n := by nlinarith
  have hn0 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hX : 0 ≤ x ^ ((1 : ℝ) / 2 + ε) := (Real.rpow_pos_of_pos hx0 _).le
  refine ⟨n, n, n, m, 1, x * m, 0, 0, 4 * o * x ^ ((1 : ℝ) / 2 + ε),
    ⟨hx, hε, hC, hn0, one_pos, le_rfl, by positivity, ?_, ?_, le_rfl, hm1, hm2, le_rfl, ?_, ?_, hbig⟩, le_rfl, ?_⟩
  · have : x ^ (-(ε / 8)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    nlinarith
  · rw [div_self (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  · nlinarith
  · positivity
  · rw [div_self (by positivity)]
    have hA : G - 4 * o * x ^ ((1 : ℝ) / 2 + ε) - 4 * x ^ ((1 : ℝ) / 2 + ε) ≤ 0 := by linarith
    have h1 : (n : ℝ) * m * 1 * (1 / 2) * (G - 4 * o * x ^ ((1 : ℝ) / 2 + ε) - 4 * x ^ ((1 : ℝ) / 2 + ε)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hA
    have h2 : 0 ≤ 2 * (n : ℝ) * m * 1 / x := by positivity
    linarith

/-- A multiplicity in the window exists once `x^{3ε/8} ≥ 26`, `ε ≤ ½`, `x ≥ 1`: `m = ⌈x^{1/2−ε}⌉`. -/
theorem exists_multWindow {ε x : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hx1 : 1 ≤ x) (hbig : 26 ≤ x ^ (3 * ε / 8)) :
    ∃ m : ℕ, MultWindow ε x m := by
  have hx0 : 0 < x := by linarith
  have hu1 : 1 ≤ x ^ ((1 : ℝ) / 2 - ε) := Real.one_le_rpow hx1 (by linarith)
  refine ⟨⌈x ^ ((1 : ℝ) / 2 - ε)⌉₊, Nat.le_ceil _, ?_⟩
  have hlt := Nat.ceil_lt_add_one (show 0 ≤ x ^ ((1 : ℝ) / 2 - ε) by linarith)
  have h32 : 26 ≤ x ^ (3 * ε / 2) := hbig.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hs : x ^ ((1 : ℝ) / 2 + ε / 2) = x ^ ((1 : ℝ) / 2 - ε) * x ^ (3 * ε / 2) := by
    rw [← Real.rpow_add hx0]; ring_nf
  rw [hs]
  nlinarith

/-- `stepanovAt_of_le_mult` with the multiplicity `⌈x^{1/2−ε}⌉`. -/
theorem stepanovAt_of_le {o : ℕ} {C ε x G : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hx : 3 ≤ x)
    (hbig : 26 ≤ x ^ (3 * ε / 8))
    (hG : G ≤ 4 * o * x ^ ((1 : ℝ) / 2 + ε) + 4 * x ^ ((1 : ℝ) / 2 + ε)) : StepanovAt o C ε x G := by
  obtain ⟨m, hm⟩ := exists_multWindow hε hε2 (by linarith) hbig
  exact stepanovAt_of_le_mult m hm hC hε hε2 hx hbig hG

/-- The statement of N4s at one primitive character. -/
def StepanovOnWindows (ψ : PChar) : Prop :=
  ∃ C ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
    HasWindows {x | StepanovAt (Level.cyc ψ).o C ε x ((Level.cyc ψ).Gm x)} (3 / 2)

/-- **N4s at `ψ` from a bound on windows at `ψ`.** If for every small `ε > 0` the points with
`Gm x ≤ 4(o + 1) x^{1/2+ε}` have windows `[Y, Y^{3/2}]`, the Stepanov count holds on windows (`C = 0`, `ε₁ = ½`). -/
theorem stepanovOnWindows_of_le (ψ : PChar) (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    HasWindows {x | (Level.cyc ψ).Gm x ≤ 4 * (Level.cyc ψ).o * x ^ ((1 : ℝ) / 2 + ε)
      + 4 * x ^ ((1 : ℝ) / 2 + ε)} (3 / 2)) : StepanovOnWindows ψ := by
  refine ⟨0, 1 / 2, by norm_num, fun ε hε hε1 => ?_⟩
  obtain ⟨x3, hx3⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 3 * ε / 8)).eventually_ge_atTop 26)
  refine (h ε hε hε1).mono (x0 := max x3 3) fun x hx hS => ?_
  exact stepanovAt_of_le le_rfl hε hε1.le (le_of_max_le_right hx) (hx3 x (le_of_max_le_left hx)) hS

/-- **N4s from N4.** The bound on windows gives the Stepanov count on windows. -/
theorem stepanov_on_windows_of_windowBound (h : WindowBound) (ψ : PChar) : StepanovOnWindows ψ :=
  stepanovOnWindows_of_le ψ fun ε hε _ => (h ψ (1 / 2 + ε) (by linarith)).mono (x0 := 0) fun x hx hS => by
    have hX : 0 ≤ x ^ ((1 : ℝ) / 2 + ε) := Real.rpow_nonneg hx _
    have ho : (0 : ℝ) ≤ (Level.cyc ψ).o := Nat.cast_nonneg _
    have : (Level.cyc ψ).Gm x ≤ x ^ ((1 : ℝ) / 2 + ε) := hS
    show (Level.cyc ψ).Gm x ≤ _
    nlinarith

/-- **N4s is N4.** -/
theorem windowBound_iff_stepanov : WindowBound ↔ ∀ ψ : PChar, StepanovOnWindows ψ :=
  ⟨stepanov_on_windows_of_windowBound, windowBound_of_stepanov⟩

/-! ## N4s at a real coin, from the Brandt side -/

/-- A Dirichlet character with values `0, ±1` at the naturals has square `1`. -/
theorem sq_eq_one_of_values {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, χ n = (c n : ℂ)) (h3 : ∀ n, c n = 0 ∨ c n = 1 ∨ c n = -1) : χ ^ 2 = 1 := by
  refine MulChar.ext fun u => ?_
  rw [MulChar.pow_apply' χ two_ne_zero, MulChar.one_apply_coe]
  have hu : (u : ZMod M) = ((u : ZMod M).val : ℕ) := (ZMod.natCast_zmod_val _).symm
  have hne : χ u ≠ 0 := (χ.map_unit u).ne_zero
  rw [hu] at hne ⊢
  rw [hc] at hne ⊢
  rcases h3 ((u : ZMod M).val) with h | h | h <;> rw [h] at hne ⊢ <;> simp_all

/-- At a real coin (`ψ² = 1`, `ψ` not the trivial character) the cyclic level is `{1, ψ}` and `o = 2`. -/
theorem Level.cyc_of_sq (ψ : PChar) (hsq : ψ.χ ^ 2 = 1) (h1 : ψ ≠ PChar.one) :
    (Level.cyc ψ).Nt = {ψ} ∧ (Level.cyc ψ).o = 2 := by
  classical
  have hne : ψ.χ ≠ 1 := PChar.chi_ne_one h1
  have hord : orderOf ψ.χ = 2 := orderOf_eq_prime hsq hne
  refine ⟨?_, ?_⟩
  · ext φ
    simp only [Level.Nt, Level.cyc, Level.ofSub, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hφ1, χ, hχ, rfl⟩
      rw [Subgroup.mem_zpowers_iff_mem_range_orderOf, hord] at hχ
      simp only [Finset.mem_image, Finset.mem_range] at hχ
      obtain ⟨k, hk, rfl⟩ := hχ
      interval_cases k
      · exact absurd (by rw [pow_zero, PChar.of_one]) hφ1
      · rw [pow_one, PChar.of_self]
    · rintro rfl
      exact ⟨h1, ψ.χ, Subgroup.mem_zpowers _, ψ.of_self⟩
  · show Nat.card (Subgroup.zpowers ψ.χ) = 2
    rw [Nat.card_zpowers, hord]

/-- **The cyclic level of a real coin.** `Gm x = Gz x + (1/7) Re gChi(ψ, x)`. -/
theorem Level.Gm_cyc_of_sq (ψ : PChar) (hsq : ψ.χ ^ 2 = 1) (h1 : ψ ≠ PChar.one) (x : ℝ) :
    (Level.cyc ψ).Gm x = RH.GzDoor.Gz x + (1 / 7) * (gChiL ψ.χ x).re := by
  obtain ⟨hNt, ho⟩ := Level.cyc_of_sq ψ hsq h1
  unfold Level.Gm
  rw [hNt, Finset.sum_singleton, Level.wt_cyc, ho]
  norm_num

/-- The coin's tails `Gz − Re gChi(ψ)` (the Riesz sum of `Λ(n)(1 − ψ(n)) ≥ 0` less its main terms) and heads
`Gz + Re gChi(ψ)`. -/
def tailsF (ψ : PChar) (x : ℝ) : ℝ := RH.GzDoor.Gz x - (gChiL ψ.χ x).re

/-- The coin's heads `Gz + Re gChi(ψ)`. -/
def headsF (ψ : PChar) (x : ℝ) : ℝ := RH.GzDoor.Gz x + (gChiL ψ.χ x).re

/-- **The real coin's level in tails and heads.** `Gm = (8/7) Gz − (1/7) tails = (6/7) Gz + (1/7) heads`; tails and heads
add up to `2 Gz`. On the proof path: an upper bound on `Gm` is an upper bound on `Gz` together with a lower bound on the
tails. -/
theorem Level.Gm_cyc_coin (ψ : PChar) (hsq : ψ.χ ^ 2 = 1) (h1 : ψ ≠ PChar.one) (x : ℝ) :
    (Level.cyc ψ).Gm x = (8 / 7) * RH.GzDoor.Gz x - (1 / 7) * tailsF ψ x ∧
    (Level.cyc ψ).Gm x = (6 / 7) * RH.GzDoor.Gz x + (1 / 7) * headsF ψ x ∧
    tailsF ψ x + headsF ψ x = 2 * RH.GzDoor.Gz x := by
  rw [Level.Gm_cyc_of_sq ψ hsq h1]
  unfold tailsF headsF
  refine ⟨by ring, by ring, by ring⟩

/-- **Door at a real coin: `Gz` from above and the tails from below.** If for small `ε` the points with
`Gz ≤ x^{1/2+ε}` and `tails ≥ −x^{1/2+ε}` have windows, the coin's cyclic level has the Stepanov count on windows. -/
theorem stepanovOnWindows_coin (ψ : PChar) (hsq : ψ.χ ^ 2 = 1) (h1 : ψ ≠ PChar.one)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → HasWindows {x | RH.GzDoor.Gz x ≤ x ^ ((1 : ℝ) / 2 + ε) ∧
      -x ^ ((1 : ℝ) / 2 + ε) ≤ tailsF ψ x} (3 / 2)) : StepanovOnWindows ψ := by
  refine stepanovOnWindows_of_le ψ fun ε hε hε1 => (h ε hε hε1).mono (x0 := 0) fun x hx ⟨hg, ht⟩ => ?_
  obtain ⟨hGm, -⟩ := Level.Gm_cyc_coin ψ hsq h1 x
  have ho : (Level.cyc ψ).o = 2 := (Level.cyc_of_sq ψ hsq h1).2
  have hX : 0 ≤ x ^ ((1 : ℝ) / 2 + ε) := Real.rpow_nonneg hx _
  show (Level.cyc ψ).Gm x ≤ _
  rw [hGm, ho]
  push_cast
  nlinarith

import Mathlib

/-!
# Late generations: the sine integral, the lone tooth, and parity

A zero's smoothed step in the generation-`c` comb is `H(x) = 1/2 + Si(x)/π` with
`Si(x) = ∫₀ˣ sinc t dt`.

* `Si_neg`: `Si` is odd.
* `pair_pos_even`, `pair_neg_odd`: each double hump `[nπ, (n+2)π]` has sign `(-1)^n`
  (pair a hump with the next one: the integrand becomes `sin s (1/s - 1/(s+π))`).
* `Si_pos`: `Si x > 0` for `x > 0` (the Gibbs ratchet for one tooth).
* `Si_lt_pi`: `Si x < π` for all `x`.
* `lone_tooth`: `H` stays in `(-1/2, 3/2)` and equals `1/2` only at `0`, below it for `x < 0` and above
  it for `x > 0`: a lone tooth crosses exactly its own level, once, forward, and never reaches the next.
* `H_add_H_neg`: `H x + H (-x) = 1` (parity), and `comb_symmetric`: a mirror-symmetric arrangement
  sits exactly on a crest.
-/

open Real intervalIntegral

namespace Generations

/-- The sine integral `Si x = ∫₀ˣ sin t / t dt` (using Mathlib's continuous `sinc`). -/
noncomputable def Si (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, sinc t

lemma sinc_ii (a b : ℝ) : IntervalIntegrable sinc MeasureTheory.volume a b :=
  continuous_sinc.intervalIntegrable a b

lemma Si_zero : Si 0 = 0 := by simp [Si]

lemma Si_neg (x : ℝ) : Si (-x) = -Si x := by
  unfold Si
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) (fun t => sinc t)
  simp only [sinc_neg, neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

/-- `Si y - Si x = ∫ₓʸ sinc`. -/
lemma Si_sub (x y : ℝ) : Si y - Si x = ∫ t in x..y, sinc t := by
  unfold Si; exact intervalIntegral.integral_interval_sub_left (sinc_ii 0 y) (sinc_ii 0 x)

/-- For `s > 0`, `sinc s + sinc (s + π) = sin s * (1/s - 1/(s+π))`. -/
lemma sinc_pair {s : ℝ} (hs : 0 < s) : sinc s + sinc (s + π) = sin s * (1 / s - 1 / (s + π)) := by
  have hs' : s + π ≠ 0 := by linarith [pi_pos]
  rw [sinc_of_ne_zero hs.ne', sinc_of_ne_zero hs', sin_add_pi]
  ring

/-- Two consecutive humps starting at `a`: `∫ₐ^{a+2π} sinc = ∫ₐ^{a+π} (sinc s + sinc (s+π))`. -/
lemma double_hump (a : ℝ) :
    ∫ t in a..(a + 2 * π), sinc t = ∫ s in a..(a + π), (sinc s + sinc (s + π)) := by
  have h2 : ∫ x in (a + π)..(a + 2 * π), sinc x = ∫ s in a..(a + π), sinc (s + π) := by
    rw [intervalIntegral.integral_comp_add_right (fun x => sinc x) π]
    congr 1; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (sinc_ii a (a + π)) (sinc_ii (a + π) (a + 2 * π)), h2]
  exact (intervalIntegral.integral_add (sinc_ii a (a + π))
    ((continuous_sinc.comp (continuous_add_right π)).intervalIntegrable _ _)).symm

lemma sin_nonneg_even {j : ℕ} {s : ℝ} (h1 : 2 * j * π ≤ s) (h2 : s ≤ (2 * j + 1) * π) : 0 ≤ sin s := by
  have : sin s = sin (s - j * (2 * π)) := (sin_sub_nat_mul_two_pi s j).symm
  rw [this]; apply sin_nonneg_of_nonneg_of_le_pi <;> nlinarith [pi_pos]

lemma sin_nonpos_odd {j : ℕ} {s : ℝ} (h1 : (2 * j + 1) * π ≤ s) (h2 : s ≤ (2 * j + 2) * π) :
    sin s ≤ 0 := by
  have := sin_nonneg_even (j := j) (s := s - π) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  rw [sin_sub_pi] at this; linarith

lemma sin_even_mid (j : ℕ) : sin (2 * j * π + π / 2) = 1 := by
  rw [show 2 * (j : ℝ) * π + π / 2 = π / 2 + j * (2 * π) by ring, sin_add_nat_mul_two_pi, sin_pi_div_two]

lemma sin_odd_mid (j : ℕ) : sin ((2 * j + 1) * π + π / 2) = -1 := by
  rw [show (2 * (j : ℝ) + 1) * π + π / 2 = (π / 2 + j * (2 * π)) + π by ring, sin_add_pi,
    sin_add_nat_mul_two_pi, sin_pi_div_two]

lemma pair_cont : Continuous (fun s => sinc s + sinc (s + π)) :=
  continuous_sinc.add (continuous_sinc.comp (continuous_add_right π))

/-- Even double humps are positive. -/
theorem pair_pos_even (j : ℕ) : 0 < ∫ t in (2 * j * π)..(2 * j * π + 2 * π), sinc t := by
  rw [double_hump]
  have hpi := pi_pos
  apply intervalIntegral.integral_pos (by linarith) pair_cont.continuousOn
  · intro s hs
    have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs.1
    rw [sinc_pair hs0]
    apply mul_nonneg (sin_nonneg_even (le_of_lt hs.1) (by linarith [hs.2]))
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hs0 (by linarith)
  · refine ⟨2 * j * π + π / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hc : 0 < 2 * (j : ℝ) * π + π / 2 := by positivity
    rw [sinc_pair hc, sin_even_mid, one_mul, sub_pos]
    exact one_div_lt_one_div_of_lt hc (by linarith)

/-- Odd double humps are negative. -/
theorem pair_neg_odd (j : ℕ) :
    ∫ t in ((2 * j + 1) * π)..((2 * j + 1) * π + 2 * π), sinc t < 0 := by
  rw [double_hump]
  have hpi := pi_pos
  have key : 0 < ∫ s in ((2 * j + 1) * π)..((2 * j + 1) * π + π), -(sinc s + sinc (s + π)) := by
    apply intervalIntegral.integral_pos (by linarith) pair_cont.neg.continuousOn
    · intro s hs
      have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs.1
      rw [sinc_pair hs0, neg_nonneg]
      apply mul_nonpos_of_nonpos_of_nonneg (sin_nonpos_odd (le_of_lt hs.1) (by linarith [hs.2]))
      rw [sub_nonneg]; exact one_div_le_one_div_of_le hs0 (by linarith)
    · refine ⟨(2 * j + 1) * π + π / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have hc : 0 < (2 * (j : ℝ) + 1) * π + π / 2 := by positivity
      rw [sinc_pair hc, sin_odd_mid, neg_pos]
      have : 1 / ((2 * (j : ℝ) + 1) * π + π / 2 + π) < 1 / ((2 * j + 1) * π + π / 2) :=
        one_div_lt_one_div_of_lt hc (by linarith)
      linarith
  rw [intervalIntegral.integral_neg] at key; linarith

lemma Si_even_succ (j : ℕ) :
    Si (2 * ((j + 1 : ℕ) : ℝ) * π) = Si (2 * j * π) + ∫ t in (2 * j * π)..(2 * j * π + 2 * π), sinc t := by
  have := Si_sub (2 * j * π) (2 * ((j + 1 : ℕ) : ℝ) * π)
  rw [show 2 * ((j + 1 : ℕ) : ℝ) * π = 2 * j * π + 2 * π by push_cast; ring] at this ⊢
  linarith

lemma Si_odd_succ (j : ℕ) :
    Si ((2 * ((j + 1 : ℕ) : ℝ) + 1) * π)
      = Si ((2 * j + 1) * π) + ∫ t in ((2 * j + 1) * π)..((2 * j + 1) * π + 2 * π), sinc t := by
  have := Si_sub ((2 * j + 1) * π) ((2 * ((j + 1 : ℕ) : ℝ) + 1) * π)
  rw [show (2 * ((j + 1 : ℕ) : ℝ) + 1) * π = (2 * j + 1) * π + 2 * π by push_cast; ring] at this ⊢
  linarith

/-- `Si (2kπ) > 0` for `k ≥ 1`. -/
theorem Si_even_pos (k : ℕ) (hk : 1 ≤ k) : 0 < Si (2 * k * π) := by
  induction k with
  | zero => omega
  | succ j ih =>
    rw [Si_even_succ]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa [Si_zero] using pair_pos_even 0
    · linarith [ih hj, pair_pos_even j]

/-- `Si ((2k+1)π) ≤ Si π`. -/
theorem Si_odd_le (k : ℕ) : Si ((2 * k + 1) * π) ≤ Si π := by
  induction k with
  | zero => simp
  | succ j ih => rw [Si_odd_succ]; linarith [pair_neg_odd j]

/-- `Si π < π`. -/
theorem Si_pi_lt : Si π < π := by
  have hpi := pi_pos
  have h : 0 < ∫ t in (0 : ℝ)..π, (1 - sinc t) := by
    apply intervalIntegral.integral_pos hpi (continuous_const.sub continuous_sinc).continuousOn
    · intro s _; linarith [sinc_le_one s]
    · refine ⟨π / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [sinc_of_ne_zero (by positivity), sin_pi_div_two, sub_pos]
      rw [div_lt_one (by positivity)]; linarith [pi_gt_three]
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 π) (sinc_ii 0 π)] at h
  simp at h; unfold Si; linarith

/-- On an even hump `[2jπ, (2j+1)π]` the sine integral is nondecreasing. -/
lemma Si_mono_even {j : ℕ} {x y : ℝ} (hx : 2 * j * π ≤ x) (hxy : x ≤ y) (hy : y ≤ (2 * j + 1) * π) :
    Si x ≤ Si y := by
  have := Si_sub x y
  have : 0 ≤ ∫ t in x..y, sinc t := intervalIntegral.integral_nonneg hxy fun s hs => by
    have hs0 : 0 ≤ s := le_trans (by positivity) (hx.trans hs.1)
    rcases hs0.lt_or_eq with hpos | hzero
    · rw [sinc_of_ne_zero hpos.ne']
      exact div_nonneg (sin_nonneg_even (hx.trans hs.1) (hs.2.trans hy)) hpos.le
    · rw [← hzero, sinc_zero]; norm_num
  linarith

/-- On an odd hump `[(2j+1)π, (2j+2)π]` the sine integral is nonincreasing. -/
lemma Si_anti_odd {j : ℕ} {x y : ℝ} (hx : (2 * j + 1) * π ≤ x) (hxy : x ≤ y) (hy : y ≤ (2 * j + 2) * π) :
    Si y ≤ Si x := by
  have hpi := pi_pos
  have := Si_sub x y
  have : ∫ t in x..y, sinc t ≤ 0 := by
    have h := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (f := fun t => -sinc t) hxy fun s hs => by
      show 0 ≤ -sinc s
      have hs0 : 0 < s := lt_of_lt_of_le (by positivity) (hx.trans hs.1)
      rw [sinc_of_ne_zero hs0.ne', neg_nonneg]
      exact div_nonpos_of_nonpos_of_nonneg (sin_nonpos_odd (hx.trans hs.1) (hs.2.trans hy)) hs0.le
    rw [intervalIntegral.integral_neg] at h; linarith
  linarith

/-- Every `x ≥ 0` lies on some hump `[nπ, (n+1)π]`. -/
lemma exists_hump {x : ℝ} (hx : 0 ≤ x) : ∃ n : ℕ, n * π ≤ x ∧ x ≤ (n + 1) * π := by
  have hpi := pi_pos
  refine ⟨⌊x / π⌋₊, ?_, ?_⟩
  · have := Nat.floor_le (div_nonneg hx hpi.le); rwa [le_div_iff₀ hpi] at this
  · have := Nat.lt_floor_add_one (x / π); rw [div_lt_iff₀ hpi] at this; linarith

/-- **Si is positive on (0, ∞).** -/
theorem Si_pos {x : ℝ} (hx : 0 < x) : 0 < Si x := by
  have hpi := pi_pos
  obtain ⟨n, hn1, hn2⟩ := exists_hump hx.le
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · push_cast at hn1 hn2
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · -- first hump: the integrand is positive on (0, x]
      unfold Si
      apply intervalIntegral.integral_pos hx continuous_sinc.continuousOn
      · intro s hs
        rw [sinc_of_ne_zero hs.1.ne']
        exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hs.1.le (by push_cast at hn2; linarith [hs.2]))
          hs.1.le
      · refine ⟨0, ⟨le_refl _, hx.le⟩, by simp⟩
    · have h1 := Si_even_pos j hj
      have h2 := Si_mono_even (j := j) (x := 2 * j * π) (y := x) (le_refl _) (by linarith) (by linarith)
      linarith
  · push_cast at hn1 hn2
    have h1 := Si_even_pos (j + 1) (by omega)
    have h2 := Si_anti_odd (j := j) (x := x) (y := 2 * ((j + 1 : ℕ) : ℝ) * π) (by linarith)
      (by push_cast; linarith) (by push_cast; linarith)
    linarith

/-- **Si stays below π.** -/
theorem Si_lt_pi (x : ℝ) : Si x < π := by
  have hpi := pi_pos
  rcases le_or_gt 0 x with hx | hx
  · obtain ⟨n, hn1, hn2⟩ := exists_hump hx
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · push_cast at hn1 hn2
      have h1 := Si_mono_even (j := j) (x := x) (y := (2 * j + 1) * π) (by linarith) (by linarith) (le_refl _)
      linarith [Si_odd_le j, Si_pi_lt]
    · push_cast at hn1 hn2
      have h1 := Si_anti_odd (j := j) (x := (2 * j + 1) * π) (y := x) (le_refl _) (by linarith) (by linarith)
      linarith [Si_odd_le j, Si_pi_lt]
  · have := Si_pos (neg_pos.mpr hx)
    rw [Si_neg] at this; linarith

theorem neg_pi_lt_Si (x : ℝ) : -π < Si x := by
  have := Si_lt_pi (-x); rw [Si_neg] at this; linarith

/-- A zero's smoothed step: `H x = 1/2 + Si x / π`. -/
noncomputable def H (x : ℝ) : ℝ := 1 / 2 + Si x / π

/-- **Parity.** `H x + H (-x) = 1`. -/
theorem H_add_H_neg (x : ℝ) : H x + H (-x) = 1 := by
  unfold H; rw [Si_neg]; ring

/-- **Lone tooth.** `H` stays strictly between the neighbouring levels `-1/2` and `3/2`, equals its
own level `1/2` only at `0`, is below it before and above it after. -/
theorem lone_tooth (x : ℝ) :
    -1 / 2 < H x ∧ H x < 3 / 2 ∧ (H x = 1 / 2 ↔ x = 0) ∧ (0 < x → 1 / 2 < H x) ∧ (x < 0 → H x < 1 / 2) := by
  have hpi := pi_pos
  have hlt := Si_lt_pi x
  have hgt := neg_pi_lt_Si x
  unfold H
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : -1 < Si x / π := by rw [lt_div_iff₀ hpi]; linarith
    linarith
  · have : Si x / π < 1 := by rw [div_lt_iff₀ hpi]; linarith
    linarith
  · constructor
    · intro h
      have h0 : Si x = 0 := by
        have : Si x / π = 0 := by linarith
        rcases div_eq_zero_iff.mp this with h | h
        · exact h
        · exact absurd h hpi.ne'
      by_contra hx
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · have := Si_pos (neg_pos.mpr hneg); rw [Si_neg] at this; linarith
      · linarith [Si_pos hpos]
    · rintro rfl; simp [Si_zero]
  · intro hx; have := div_pos (Si_pos hx) hpi; linarith
  · intro hx
    have h := Si_pos (neg_pos.mpr hx); rw [Si_neg] at h
    have : Si x / π < 0 := div_neg_of_neg_of_pos (by linarith) hpi
    linarith

/-- **Parity lemma for arrangements.** If the points `y i` are mirror-symmetric about `u`
(an involution `σ` with `y (σ i) = 2u - y i`), the smoothed count at `u` is exactly `n/2`. -/
theorem comb_symmetric {n : ℕ} (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (u c : ℝ)
    (hsym : ∀ i, y (σ i) = 2 * u - y i) :
    ∑ i, H (c * (u - y i)) = n / 2 := by
  have h1 : ∑ i, H (c * (u - y i)) = ∑ i, H (c * (u - y (σ i))) :=
    (Equiv.sum_comp σ (fun i => H (c * (u - y i)))).symm
  have h2 : ∑ i, H (c * (u - y (σ i))) = ∑ i, (1 - H (c * (u - y i))) := by
    congr 1; ext i
    rw [hsym i, show c * (u - (2 * u - y i)) = -(c * (u - y i)) by ring]
    linarith [H_add_H_neg (c * (u - y i))]
  rw [Finset.sum_sub_distrib] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
  linarith

end Generations

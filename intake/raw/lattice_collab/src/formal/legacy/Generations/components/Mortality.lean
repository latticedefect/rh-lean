import Mathlib

/-!
# Late generations: mortality of births (zeros on the line)

Comb at generation `c` for points `y_1 < … < y_n` (simple zeros on the line):
`comb y c u = Σ_k H (c (u - y_k))`, `H = 1/2 + Si/π`.

**Mortality theorem.** If consecutive points are at least `g > 0` apart, then for every
`c ≥ 10 (n+1) / g` each level `m + 1/2` is crossed only inside the main lobe of the `m`-th point,
where the comb is strictly increasing. Hence no level is crossed twice: every birth has died.

The Dirichlet tail `|Si x - π/2| ≤ 2/x` is the proved theorem `Si_sub_pi_div_two` (Dirichlet.lean).
-/

open Real intervalIntegral

namespace Generations

/-! ### More facts about `Si` -/

lemma hasDerivAt_Si (x : ℝ) : HasDerivAt Si (sinc x) x :=
  (continuous_sinc.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma sinc_ge_two_div_pi {x : ℝ} (hx : |x| ≤ π / 2) : 2 / π ≤ sinc x := by
  have hpi := pi_pos
  have key : ∀ z : ℝ, 0 < z → z ≤ π / 2 → 2 / π ≤ sinc z := by
    intro z hz hz2
    rw [sinc_of_ne_zero hz.ne', le_div_iff₀ hz]
    have := mul_le_sin hz.le hz2
    linarith
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [← sinc_neg]; exact key (-x) (by linarith) (by rw [abs_of_neg h] at hx; linarith)
  · rw [sinc_zero, div_le_one hpi]; linarith [pi_gt_three]
  · exact key x h (by rwa [abs_of_pos h] at hx)

lemma abs_sinc_le_inv {x : ℝ} (hx : x ≠ 0) : |sinc x| ≤ 1 / |x| := by
  rw [sinc_of_ne_zero hx, abs_div, div_le_div_iff_of_pos_right (abs_pos.mpr hx)]
  exact abs_sin_le_one x

lemma abs_Si_le (x : ℝ) : |Si x| ≤ |x| := by
  unfold Si
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := 1) (f := sinc)
    (fun t _ => by rw [Real.norm_eq_abs]; exact abs_sinc_le_one t)
  simpa using this

lemma Si_le_Si_pi {x : ℝ} (hx : 0 ≤ x) : Si x ≤ Si π := by
  have hpi := pi_pos
  obtain ⟨n, hn1, hn2⟩ := exists_hump hx
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · push_cast at hn1 hn2
    have := Si_mono_even (j := j) (x := x) (y := (2 * j + 1) * π) (by linarith) (by linarith) (le_refl _)
    linarith [Si_odd_le j]
  · push_cast at hn1 hn2
    have := Si_anti_odd (j := j) (x := (2 * j + 1) * π) (y := x) (le_refl _) (by linarith) (by linarith)
    linarith [Si_odd_le j]

lemma Si_pi_le : Si π ≤ π / 2 + 2 / π := by
  have hpi := pi_pos
  have h1 : ∫ t in (0 : ℝ)..(π / 2), sinc t ≤ π / 2 := by
    have := intervalIntegral.integral_mono_on (a := 0) (b := π / 2) (f := sinc) (g := fun _ => (1 : ℝ))
      (by linarith) (sinc_ii _ _) (continuous_const.intervalIntegrable _ _) (fun t _ => sinc_le_one t)
    simpa using this
  have h2 : ∫ t in (π / 2)..π, sinc t ≤ ∫ t in (π / 2)..π, 2 / π * sin t :=
    intervalIntegral.integral_mono_on (by linarith) (sinc_ii _ _)
      ((continuous_const.mul continuous_sin).intervalIntegrable _ _) fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        rw [sinc_of_ne_zero ht0.ne', div_le_iff₀ ht0]
        have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht0.le ht.2
        have h21 : 1 ≤ 2 / π * t := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hpi]; linarith [ht.1]
        nlinarith
  have h3 : ∫ t in (π / 2)..π, 2 / π * sin t = 2 / π := by
    rw [intervalIntegral.integral_const_mul, integral_sin, cos_pi_div_two, cos_pi]; ring
  have := Si_sub 0 π
  rw [Si_zero, sub_zero, ← intervalIntegral.integral_add_adjacent_intervals (sinc_ii 0 (π / 2))
    (sinc_ii (π / 2) π)] at this
  linarith

lemma Si_pi_div_two_ge : 1 ≤ Si (π / 2) := by
  have hpi := pi_pos
  unfold Si
  have := intervalIntegral.integral_mono_on (a := 0) (b := π / 2) (f := fun _ => 2 / π) (g := sinc)
    (by linarith) (continuous_const.intervalIntegrable _ _) (sinc_ii _ _)
    (fun t ht => sinc_ge_two_div_pi (by rw [abs_of_nonneg ht.1]; exact ht.2))
  simp at this; field_simp at this ⊢; linarith

lemma Si_two_pi_ge : 1 / 2 ≤ Si (2 * π) := by
  have hpi := pi_pos
  have hdh := double_hump 0
  simp only [zero_add] at hdh
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := π / 2) (c := π)
    (pair_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (pair_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
  have hA : ∫ s in (0 : ℝ)..(π / 2), (1 / π : ℝ) ≤ ∫ s in (0 : ℝ)..(π / 2), (sinc s + sinc (s + π)) :=
    intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith)
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (pair_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      fun s hs => by
        have h1 := sinc_ge_two_div_pi (x := s) (by rw [abs_of_nonneg hs.1]; exact hs.2)
        have hsp : 0 < s + π := by linarith [hs.1]
        have h2 : -(1 / π) ≤ sinc (s + π) := by
          rw [sinc_of_ne_zero hsp.ne', sin_add_pi, neg_div, neg_le_neg_iff,
            div_le_div_iff₀ hsp hpi]
          nlinarith [sin_le_one s, hs.1, sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2])]
        have : 2 / π - 1 / π = 1 / π := by ring
        linarith
  have hB : 0 ≤ ∫ s in (π / 2)..π, (sinc s + sinc (s + π)) :=
    intervalIntegral.integral_nonneg (by linarith) fun s hs => by
      have hs0 : 0 < s := by linarith [hs.1]
      rw [sinc_pair hs0]
      exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hs0.le hs.2)
        (sub_nonneg.mpr (one_div_le_one_div_of_le hs0 (by linarith)))
  have hval : ∫ s in (0 : ℝ)..(π / 2), (1 / π : ℝ) = 1 / 2 := by
    simp; field_simp
  have := Si_sub 0 (2 * π)
  rw [Si_zero, sub_zero] at this
  rw [this, hdh, ← hsplit]
  linarith

lemma Si_even_ge (k : ℕ) (hk : 1 ≤ k) : 1 / 2 ≤ Si (2 * k * π) := by
  induction k with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using Si_two_pi_ge
    · rw [Si_even_succ]; linarith [ih hj, pair_pos_even j]

/-- Beyond `π/2`, `Si ≥ 1/2`. -/
lemma Si_ge_half {x : ℝ} (hx : π / 2 ≤ x) : 1 / 2 ≤ Si x := by
  have hpi := pi_pos
  obtain ⟨n, hn1, hn2⟩ := exists_hump (by linarith : (0 : ℝ) ≤ x)
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · push_cast at hn1 hn2
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have := Si_mono_even (j := 0) (x := π / 2) (y := x) (by simp; linarith) hx (by simpa using hn2)
      linarith [Si_pi_div_two_ge]
    · have := Si_mono_even (j := j) (x := 2 * j * π) (y := x) (le_refl _) (by linarith) (by linarith)
      linarith [Si_even_ge j hj]
  · push_cast at hn1 hn2
    have := Si_anti_odd (j := j) (x := x) (y := 2 * ((j + 1 : ℕ) : ℝ) * π) (by linarith)
      (by push_cast; linarith) (by push_cast; linarith)
    linarith [Si_even_ge (j + 1) (by omega)]

/-! ### The step `H` near and far from its own point -/

lemma H_near {x : ℝ} (hx : |x| ≤ π / 2) : 0 ≤ H x ∧ H x ≤ 1 := by
  have hpi := pi_pos
  have h := (abs_Si_le x).trans hx
  have h1 := neg_abs_le (Si x)
  have h2 := le_abs_self (Si x)
  unfold H
  constructor
  · have : -(1 / 2) ≤ Si x / π := by rw [le_div_iff₀ hpi]; linarith
    linarith
  · have : Si x / π ≤ 1 / 2 := by rw [div_le_iff₀ hpi]; linarith
    linarith

lemma H_far_pos {x : ℝ} (hx : π / 2 ≤ x) : 1 / 2 + 1 / (2 * π) ≤ H x ∧ H x ≤ 1 + 2 / π ^ 2 := by
  have hpi := pi_pos
  have h1 := Si_ge_half hx
  have h2 := (Si_le_Si_pi (by linarith : (0 : ℝ) ≤ x)).trans Si_pi_le
  unfold H
  constructor
  · have : 1 / (2 * π) ≤ Si x / π := by
      rw [div_le_div_iff₀ (by positivity) hpi]; nlinarith
    linarith
  · have e : (1 / 2 + 2 / π ^ 2) * π = π / 2 + 2 / π := by field_simp
    have : Si x / π ≤ 1 / 2 + 2 / π ^ 2 := by rw [div_le_iff₀ hpi, e]; linarith
    linarith

lemma H_far_neg {x : ℝ} (hx : x ≤ -(π / 2)) : -(2 / π ^ 2) ≤ H x ∧ H x ≤ 1 / 2 - 1 / (2 * π) := by
  have h := H_far_pos (x := -x) (by linarith)
  have hp := H_add_H_neg x
  constructor <;> linarith [h.1, h.2]

/-- Away from its own point the step is within `2/(π|x|)` of the exact unit step. -/
lemma H_err {x : ℝ} (hx : x ≠ 0) :
    |H x - (if 0 < x then 1 else 0)| ≤ 2 / (π * |x|) := by
  have hpi := pi_pos
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [if_neg (not_lt.mpr hneg.le), abs_of_neg hneg]
    have h := Si_sub_pi_div_two (x := -x) (by linarith)
    rw [Si_neg] at h
    have hx' : 0 < -x := by linarith
    have e : H x - 0 = -((-Si x - π / 2) / π) := by unfold H; field_simp; ring
    rw [e, abs_neg, abs_div, abs_of_pos hpi, div_le_div_iff₀ hpi (by positivity)]
    have h' : |-Si x - π / 2| * (-x) ≤ 2 := by
      have := mul_le_mul_of_nonneg_right h hx'.le
      rwa [div_mul_cancel₀ _ hx'.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_left h' hpi.le]
  · rw [if_pos hpos, abs_of_pos hpos]
    have h := Si_sub_pi_div_two hpos
    have e : H x - 1 = (Si x - π / 2) / π := by unfold H; field_simp; ring
    rw [e, abs_div, abs_of_pos hpi, div_le_div_iff₀ hpi (by positivity)]
    have h' : |Si x - π / 2| * x ≤ 2 := by
      have := mul_le_mul_of_nonneg_right h hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_left h' hpi.le]

/-! ### Two numeric facts about `π` -/

lemma two_div_pi_sq_lt : 2 / π ^ 2 < 1 / 4 := by
  have := pi_gt_three
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith

lemma two_fifteenths_lt : 2 / 15 < 1 / (2 * π) := by
  have := pi_lt_d2
  have := pi_pos
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith

/-! ### The comb -/

/-- The generation-`c` comb of the points `y`: the smoothed count of points below `u`. -/
noncomputable def comb {n : ℕ} (y : Fin n → ℝ) (c u : ℝ) : ℝ := ∑ k, H (c * (u - y k))

lemma hasDerivAt_H_comp (c y u : ℝ) :
    HasDerivAt (fun u => H (c * (u - y))) (c * sinc (c * (u - y)) / π) u := by
  have hlin : HasDerivAt (fun u => c * (u - y)) c u := by
    simpa using ((hasDerivAt_id u).sub_const y).const_mul c
  have h1 : HasDerivAt (fun u => Si (c * (u - y))) (sinc (c * (u - y)) * c) u :=
    (hasDerivAt_Si _).comp u hlin
  have h2 : HasDerivAt (fun u => 1 / 2 + Si (c * (u - y)) / π) (sinc (c * (u - y)) * c / π) u :=
    (h1.div_const π).const_add (1 / 2)
  unfold H
  convert h2 using 1
  ring

lemma hasDerivAt_comb {n : ℕ} (y : Fin n → ℝ) (c u : ℝ) :
    HasDerivAt (comb y c) (∑ k, c * sinc (c * (u - y k)) / π) u := by
  unfold comb
  exact HasDerivAt.fun_sum fun k _ => hasDerivAt_H_comp c (y k) u

/-- **Mortality (late generations).** For points at mutual distance `≥ g`, once
`c ≥ 10 (n+1) / g`, any crossing of a level `m + 1/2` lies in the main lobe of the `m`-th point,
where the comb is strictly increasing. -/
theorem mortality {n : ℕ} (y : Fin n → ℝ) (hy : StrictMono y) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ i j, i ≠ j → g ≤ |y i - y j|)
    {c : ℝ} (hc : 10 * (n + 1) / g ≤ c) (m : ℤ) (u : ℝ) (hu : comb y c u = m + 1 / 2) :
    ∃ j : Fin n, (m : ℝ) = (j : ℕ) ∧ |u - y j| < π / (2 * c) ∧
      StrictMonoOn (comb y c) (Set.Icc (y j - π / (2 * c)) (y j + π / (2 * c))) := by
  have hpi := pi_pos
  have hpi3 := pi_gt_three
  have hpi4 := pi_lt_d2
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hcg : 10 * ((n : ℝ) + 1) ≤ c * g := by rwa [div_le_iff₀ hg] at hc
  have hδg : π / (2 * c) ≤ g / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  -- there is at least one point
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    exfalso
    simp only [comb, Finset.univ_eq_empty, Finset.sum_empty] at hu
    have : (2 * m + 1 : ℝ) = 0 := by linarith
    have : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast this
    omega
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun k => |u - y k|)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  -- every other point is at distance `≥ g/2` from `u`
  have hfar : ∀ k, k ≠ j → g / 2 ≤ |u - y k| := by
    intro k hk
    have h1 := hgap k j hk
    have h2 : |u - y j| ≤ |u - y k| := hj k (Finset.mem_univ k)
    have h3 : |y k - y j| ≤ |u - y j| + |u - y k| := by
      calc |y k - y j| = |(u - y j) - (u - y k)| := by ring_nf
        _ ≤ |u - y j| + |u - y k| := abs_sub _ _
    linarith
  -- decomposition of the comb
  have hdecomp : comb y c u = H (c * (u - y j)) + ∑ k ∈ Finset.univ.erase j, H (c * (u - y k)) := by
    unfold comb; exact (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  set M : ℕ := ((Finset.univ.erase j).filter (fun k => y k < u)).card with hM
  -- each other point contributes its unit step up to `4/(π c g)`
  have hterm : ∀ k ∈ Finset.univ.erase j,
      |H (c * (u - y k)) - (if 0 < c * (u - y k) then (1 : ℝ) else 0)| ≤ 4 / (π * c * g) := by
    intro k hk
    have hd := hfar k (Finset.ne_of_mem_erase hk)
    have hd0 : 0 < |u - y k| := by linarith
    have hx0 : c * (u - y k) ≠ 0 := mul_ne_zero hc0.ne' (abs_pos.mp hd0)
    refine (H_err hx0).trans ?_
    rw [abs_mul, abs_of_pos hc0]
    -- 2/(π c |u - y_k|) ≤ 2/(π c (g/2)) = 4/(π c g)
    have h1 : 2 / (π * (c * |u - y k|)) ≤ 2 / (π * (c * (g / 2))) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hc0.le) hpi.le
    have h2 : 2 / (π * (c * (g / 2))) = 4 / (π * c * g) := by field_simp; ring
    linarith
  have hsum : (M : ℝ) = ∑ k ∈ Finset.univ.erase j, (if 0 < c * (u - y k) then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole, hM]
    congr 2
    apply Finset.filter_congr
    intro k _
    constructor
    · intro hk; exact mul_pos hc0 (by linarith)
    · intro hk
      by_contra h
      push_neg at h
      have : c * (u - y k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0.le (by linarith)
      linarith
  have hE : |∑ k ∈ Finset.univ.erase j, H (c * (u - y k)) - M| ≤ 4 * n / (π * c * g) := by
    rw [hsum, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.univ.erase j, (H (c * (u - y k)) - if 0 < c * (u - y k) then 1 else 0)|
        ≤ ∑ k ∈ Finset.univ.erase j, |H (c * (u - y k)) - if 0 < c * (u - y k) then 1 else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.univ.erase j, 4 / (π * c * g) := Finset.sum_le_sum hterm
      _ = ((n - 1 : ℕ) : ℝ) * (4 / (π * c * g)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin]
      _ ≤ (n : ℝ) * (4 / (π * c * g)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (by positivity)
      _ = 4 * n / (π * c * g) := by ring
  have hEsmall : 4 * (n : ℝ) / (π * c * g) < 2 / 15 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 30 * ((n : ℝ) + 1) ≤ π * (c * g) := by nlinarith
    nlinarith
  -- comb = M + R with R = H_j + error, and R is a half-integer
  have hRval : H (c * (u - y j)) + (∑ k ∈ Finset.univ.erase j, H (c * (u - y k)) - M)
      = ((m - M : ℤ) : ℝ) + 1 / 2 := by
    push_cast; linarith [hdecomp]
  have hRerr := abs_le.mp (hE.trans hEsmall.le)
  have h215 : (0 : ℝ) < 1 / (2 * π) - 2 / 15 := by linarith [two_fifteenths_lt]
  by_cases hnear : |u - y j| < π / (2 * c)
  · -- the crossing is in the main lobe of `y j`, at level `j`
    have hxj : |c * (u - y j)| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos hc0]
      calc c * |u - y j| ≤ c * (π / (2 * c)) := mul_le_mul_of_nonneg_left hnear.le hc0.le
        _ = π / 2 := by field_simp
    have hHn := H_near hxj
    have hz : m - (M : ℤ) = 0 := by
      have h1 : ((m - M : ℤ) : ℝ) < 1 := by linarith [hHn.2, hRerr.2]
      have h2 : (-1 : ℝ) < ((m - M : ℤ) : ℝ) := by linarith [hHn.1, hRerr.1]
      have h1' : m - (M : ℤ) < 1 := by exact_mod_cast h1
      have h2' : -1 < m - (M : ℤ) := by exact_mod_cast h2
      omega
    -- the other points below `u` are exactly those of smaller index
    have hMj : M = (j : ℕ) := by
      rw [hM]
      have : (Finset.univ.erase j).filter (fun k => y k < u) = Finset.Iio j := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
        constructor
        · rintro ⟨hkj, hku⟩
          by_contra hlt
          push_neg at hlt
          have hgt : j < k := lt_of_le_of_ne hlt (Ne.symm hkj)
          have h1 := hgap k j hkj
          rw [abs_of_pos (sub_pos.mpr (hy hgt))] at h1
          have h2 := abs_lt.mp hnear
          linarith
        · intro hkj
          refine ⟨ne_of_lt hkj, ?_⟩
          have h1 := hgap k j (ne_of_lt hkj)
          rw [abs_of_neg (sub_neg.mpr (hy hkj))] at h1
          have h2 := abs_lt.mp hnear
          linarith
      rw [this, Fin.card_Iio]
    refine ⟨j, ?_, hnear, ?_⟩
    · have hmM : m = (M : ℤ) := by omega
      rw [hmM, hMj]; norm_cast
    · -- on the main lobe the own term beats all the others
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact fun v _ => (hasDerivAt_comb y c v).continuousAt.continuousWithinAt
      · intro v hv
        rw [interior_Icc] at hv
        have hvj' : |v - y j| ≤ π / (2 * c) := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
        rw [(hasDerivAt_comb y c v).deriv, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hvj : |c * (v - y j)| ≤ π / 2 := by
          rw [abs_mul, abs_of_pos hc0]
          calc c * |v - y j| ≤ c * (π / (2 * c)) := mul_le_mul_of_nonneg_left hvj' hc0.le
            _ = π / 2 := by field_simp
        -- own term ≥ 2c/π²
        have hmain : 2 * c / π ^ 2 ≤ c * sinc (c * (v - y j)) / π := by
          have h1 : c * (2 / π) ≤ c * sinc (c * (v - y j)) :=
            mul_le_mul_of_nonneg_left (sinc_ge_two_div_pi hvj) hc0.le
          have h2 : 2 * c / π ^ 2 = c * (2 / π) / π := by field_simp
          rw [h2]
          exact div_le_div_of_nonneg_right h1 hpi.le
        -- each other term ≥ -2/(π g)
        have hb : ∀ k ∈ Finset.univ.erase j, -(2 / (π * g)) ≤ c * sinc (c * (v - y k)) / π := by
          intro k hk
          have hk' : k ≠ j := Finset.ne_of_mem_erase hk
          have hgk := hgap k j hk'
          have h3 : |y k - y j| ≤ |v - y j| + |v - y k| := by
            calc |y k - y j| = |(v - y j) - (v - y k)| := by ring_nf
              _ ≤ |v - y j| + |v - y k| := abs_sub _ _
          have hvd : g / 2 ≤ |v - y k| := by linarith
          have hvd0 : 0 < |v - y k| := by linarith
          have hx0 : c * (v - y k) ≠ 0 := mul_ne_zero hc0.ne' (abs_pos.mp hvd0)
          have hs : -(1 / |c * (v - y k)|) ≤ sinc (c * (v - y k)) :=
            (abs_le.mp (abs_sinc_le_inv hx0)).1
          rw [abs_mul, abs_of_pos hc0] at hs
          have h1 : c * -(1 / (c * |v - y k|)) ≤ c * sinc (c * (v - y k)) :=
            mul_le_mul_of_nonneg_left hs hc0.le
          have h2 : c * -(1 / (c * |v - y k|)) = -(1 / |v - y k|) := by field_simp
          have h3' : 1 / |v - y k| ≤ 2 / g := by
            rw [div_le_div_iff₀ hvd0 hg]; linarith
          have h4 : -(2 / g) ≤ c * sinc (c * (v - y k)) := by linarith
          have h5 : -(2 / (π * g)) = -(2 / g) / π := by field_simp
          rw [h5]
          exact div_le_div_of_nonneg_right h4 hpi.le
        have hothers : (n : ℝ) * -(2 / (π * g)) ≤ ∑ k ∈ Finset.univ.erase j, c * sinc (c * (v - y k)) / π := by
          calc (n : ℝ) * -(2 / (π * g)) ≤ ((n - 1 : ℕ) : ℝ) * -(2 / (π * g)) := by
                apply mul_le_mul_of_nonpos_right (by exact_mod_cast Nat.sub_le n 1)
                have : 0 ≤ 2 / (π * g) := by positivity
                linarith
            _ = ∑ k ∈ Finset.univ.erase j, -(2 / (π * g)) := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j),
                  Finset.card_univ, Fintype.card_fin]
            _ ≤ _ := Finset.sum_le_sum hb
        have hng : (n : ℝ) * π < c * g := by
          have : (n : ℝ) * π ≤ (n : ℝ) * 3.15 := mul_le_mul_of_nonneg_left hpi4.le (by positivity)
          nlinarith
        have hfinal : (n : ℝ) * (2 / (π * g)) < 2 * c / π ^ 2 := by
          have e1 : (n : ℝ) * (2 / (π * g)) = 2 * (n * π) / (π ^ 2 * g) := by field_simp
          have e2 : 2 * c / π ^ 2 = 2 * (c * g) / (π ^ 2 * g) := by field_simp
          rw [e1, e2]
          apply div_lt_div_of_pos_right _ (by positivity)
          linarith
        have : (n : ℝ) * -(2 / (π * g)) = -((n : ℝ) * (2 / (π * g))) := by ring
        linarith
  · -- far from every point: no half-integer level can be met
    exfalso
    push_neg at hnear
    have hxj : π / 2 ≤ |c * (u - y j)| := by
      rw [abs_mul, abs_of_pos hc0]
      calc π / 2 = c * (π / (2 * c)) := by field_simp
        _ ≤ c * |u - y j| := mul_le_mul_of_nonneg_left hnear hc0.le
    rcases le_or_gt 0 (c * (u - y j)) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hxj
      have hH := H_far_pos hxj
      have hπ2 := two_div_pi_sq_lt
      have h1 : ((m - M : ℤ) : ℝ) < 1 := by linarith [hH.2, hRerr.2]
      have h2 : (0 : ℝ) < ((m - M : ℤ) : ℝ) := by linarith [hH.1, hRerr.1]
      have h1' : m - (M : ℤ) < 1 := by exact_mod_cast h1
      have h2' : 0 < m - (M : ℤ) := by exact_mod_cast h2
      omega
    · rw [abs_of_neg hneg] at hxj
      have hH := H_far_neg (x := c * (u - y j)) (by linarith)
      have hπ2 := two_div_pi_sq_lt
      have h1 : ((m - M : ℤ) : ℝ) < 0 := by linarith [hH.2, hRerr.2]
      have h2 : (-1 : ℝ) < ((m - M : ℤ) : ℝ) := by linarith [hH.1, hRerr.1]
      have h1' : m - (M : ℤ) < 0 := by exact_mod_cast h1
      have h2' : -1 < m - (M : ℤ) := by exact_mod_cast h2
      omega

/-- **No births survive (late generations).** For points on the line at mutual distance `≥ g`,
once `c ≥ 10 (n+1) / g` every level `m + 1/2` is reached at most once. -/
theorem no_births {n : ℕ} (y : Fin n → ℝ) (hy : StrictMono y) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ i j, i ≠ j → g ≤ |y i - y j|)
    {c : ℝ} (hc : 10 * (n + 1) / g ≤ c) (m : ℤ) :
    {u : ℝ | comb y c u = m + 1 / 2}.Subsingleton := by
  intro a ha b hb
  obtain ⟨ja, hma, hna, hmonoa⟩ := mortality y hy hg hgap hc m a ha
  obtain ⟨jb, hmb, hnb, -⟩ := mortality y hy hg hgap hc m b hb
  have hj : ja = jb := by
    apply Fin.ext; exact_mod_cast hma.symm.trans hmb
  subst hj
  apply hmonoa.injOn
  · exact ⟨by linarith [(abs_lt.mp hna).1], by linarith [(abs_lt.mp hna).2]⟩
  · exact ⟨by linarith [(abs_lt.mp hnb).1], by linarith [(abs_lt.mp hnb).2]⟩
  · exact ha.trans hb.symm

end Generations

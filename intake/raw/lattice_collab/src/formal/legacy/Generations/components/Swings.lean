import Mathlib

/-!
# Late generations: backward swings stay below half a level (zeros on the line)

Comb model, as in `Mortality.lean`: `comb y c u = Σ_k H (c (u - y_k))` with `H = 1/2 + Si/π`, for points
`y_1 < … < y_n` on the line at mutual distance `≥ g`. One level of the comb is one half-turn `π` of the
phase: crests are the integer levels, teeth the half-integer levels.

* `Si_ge_one`: `Si x ≥ 1` for `x ≥ π/2` (monotone humps plus the Dirichlet tail `|Si x - π/2| ≤ 2/x`).
* `comb_near_count`: away from the main lobes the comb is within `2/π² + 4n/(π c g)` of the integer
  `below y u` (the number of points below `u`).
* `comb_strictMonoOn_lobe`: on each main lobe `|u - y_j| ≤ π/(2c)` the comb is strictly increasing.
* **`comb_backward_swing_le`**: for every `u₁ ≤ u₂`, `comb(u₁) - comb(u₂) ≤ 2(2/π² + 4n/(π c g))`.
* **`comb_backward_swing_lt_half`**: once `c ≥ 40 (n+1)/g`, every backward swing is `< 1/2` level,
  i.e. `< 0.5π` of phase (`comb_backward_swing_lt_half_pi`).
* **`comb_backward_near_crest`**: once `c ≥ 40 (n+1)/g`, wherever the comb is not increasing it lies
  within `0.28` of a crest (an integer level), i.e. within `0.28π` of phase; so backward motion never
  touches a tooth level.

Scope: this is the zero-side model (finitely many separated zeros on the line). It is not a statement
about ζ's prime-built phase, for which any such bound at late depth implies RH
(`riemannHypothesis_of_swingTarget`).
-/

open Real

namespace Generations

/-! ### The sine integral beyond the main lobe -/

lemma Si_ge_one {x : ℝ} (hx : π / 2 ≤ x) : 1 ≤ Si x := by
  have hpi := pi_pos
  have hpi3 := pi_gt_three
  -- `π/2 - 1/π ≥ 1`
  have hkey : 1 ≤ π / 2 - 1 / π := by
    rw [div_sub_div _ _ (by norm_num : (2 : ℝ) ≠ 0) hpi.ne', le_div_iff₀ (by positivity)]
    nlinarith
  rcases le_or_gt x π with h1 | h1
  · have := Si_mono_even (j := 0) (x := π / 2) (y := x) (by simp; positivity) hx (by simpa using h1)
    linarith [Si_pi_div_two_ge]
  rcases le_or_gt x (2 * π) with h2 | h2
  · have hanti := Si_anti_odd (j := 0) (x := x) (y := 2 * π) (by simpa using h1.le) h2
      (by norm_num)
    have htail := Si_sub_pi_div_two (x := 2 * π) (by positivity)
    have e : 2 / (2 * π) = 1 / π := by field_simp
    rw [e] at htail
    have := (abs_le.mp htail).1
    linarith
  · have htail := Si_sub_pi_div_two (x := x) (by linarith)
    have h3 : 2 / x ≤ 1 / π := by
      rw [div_le_div_iff₀ (by linarith) hpi]; linarith
    have := (abs_le.mp htail).1
    linarith

/-- Beyond its main lobe on the right, the step is within `2/π²` of `1`. -/
lemma H_far_pos' {x : ℝ} (hx : π / 2 ≤ x) : |H x - 1| ≤ 2 / π ^ 2 := by
  have hpi := pi_pos
  have hpi4 := pi_lt_d2
  have hup := (Si_le_Si_pi (by linarith : (0 : ℝ) ≤ x)).trans Si_pi_le
  have hlo := Si_ge_one hx
  have e : H x - 1 = (Si x - π / 2) / π := by unfold H; field_simp; ring
  rw [e, abs_div, abs_of_pos hpi, div_le_iff₀ hpi]
  have e2 : 2 / π ^ 2 * π = 2 / π := by field_simp
  rw [e2, abs_le]
  constructor
  · -- `1 - π/2 ≥ -2/π`, i.e. `π² - 2π ≤ 4`
    have : π / 2 - 1 ≤ 2 / π := by
      rw [le_div_iff₀ hpi]; nlinarith
    linarith
  · linarith

/-- Beyond its main lobe on the left, the step is within `2/π²` of `0`. -/
lemma H_far_neg' {x : ℝ} (hx : x ≤ -(π / 2)) : |H x| ≤ 2 / π ^ 2 := by
  have h := H_far_pos' (x := -x) (by linarith)
  have hp := H_add_H_neg x
  rw [show H x = -(H (-x) - 1) by linarith, abs_neg]
  exact h

/-! ### Counting points below a height -/

/-- The number of points strictly below `u`. -/
noncomputable def below {n : ℕ} (y : Fin n → ℝ) (u : ℝ) : ℕ :=
  (Finset.univ.filter (fun k => y k < u)).card

lemma below_mono {n : ℕ} (y : Fin n → ℝ) {u v : ℝ} (huv : u ≤ v) : below y u ≤ below y v := by
  unfold below
  exact Finset.card_le_card fun k hk => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; linarith

lemma below_eq_sum {n : ℕ} (y : Fin n → ℝ) (u : ℝ) :
    (below y u : ℝ) = ∑ k, (if y k < u then (1 : ℝ) else 0) := by
  unfold below
  rw [Finset.sum_boole]

/-! ### Away from the main lobes the comb sits near an integer -/

theorem comb_near_count {n : ℕ} (y : Fin n → ℝ) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ i j, i ≠ j → g ≤ |y i - y j|) {c : ℝ} (hc0 : 0 < c)
    {u : ℝ} (hu : ∀ k, π / (2 * c) ≤ |u - y k|) :
    |comb y c u - (below y u : ℝ)| ≤ 2 / π ^ 2 + 4 * n / (π * c * g) := by
  have hpi := pi_pos
  have hdiff : comb y c u - (below y u : ℝ) =
      ∑ k, (H (c * (u - y k)) - if y k < u then (1 : ℝ) else 0) := by
    rw [below_eq_sum, comb, ← Finset.sum_sub_distrib]
  rw [hdiff]
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0; simp; positivity
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun k => |u - y k|)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hfar : ∀ k, k ≠ j → g / 2 ≤ |u - y k| := by
    intro k hk
    have h1 := hgap k j hk
    have h2 : |u - y j| ≤ |u - y k| := hj k (Finset.mem_univ k)
    have h3 : |y k - y j| ≤ |u - y j| + |u - y k| := by
      calc |y k - y j| = |(u - y j) - (u - y k)| := by ring_nf
        _ ≤ |u - y j| + |u - y k| := abs_sub _ _
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hown : |H (c * (u - y j)) - if y j < u then (1 : ℝ) else 0| ≤ 2 / π ^ 2 := by
    have hδ := hu j
    have e : c * (π / (2 * c)) = π / 2 := by field_simp
    by_cases hlt : y j < u
    · rw [if_pos hlt]
      apply H_far_pos'
      rw [abs_of_pos (sub_pos.mpr hlt)] at hδ
      have := mul_le_mul_of_nonneg_left hδ hc0.le
      linarith
    · rw [if_neg hlt, sub_zero]
      push_neg at hlt
      apply H_far_neg'
      rw [abs_of_nonpos (by linarith)] at hδ
      have := mul_le_mul_of_nonneg_left hδ hc0.le
      linarith
  have hterm : ∀ k ∈ Finset.univ.erase j,
      |H (c * (u - y k)) - if y k < u then (1 : ℝ) else 0| ≤ 4 / (π * c * g) := by
    intro k hk
    have hd := hfar k (Finset.ne_of_mem_erase hk)
    have hd0 : 0 < |u - y k| := by linarith
    have hx0 : c * (u - y k) ≠ 0 := mul_ne_zero hc0.ne' (abs_pos.mp hd0)
    have hif : (if y k < u then (1 : ℝ) else 0) = if 0 < c * (u - y k) then 1 else 0 := by
      by_cases h : y k < u
      · rw [if_pos h, if_pos (mul_pos hc0 (sub_pos.mpr h))]
      · rw [if_neg h, if_neg]
        push_neg at h ⊢
        exact mul_nonpos_of_nonneg_of_nonpos hc0.le (by linarith)
    rw [hif]
    refine (H_err hx0).trans ?_
    rw [abs_mul, abs_of_pos hc0]
    have h1 : 2 / (π * (c * |u - y k|)) ≤ 2 / (π * (c * (g / 2))) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hc0.le) hpi.le
    have h2 : 2 / (π * (c * (g / 2))) = 4 / (π * c * g) := by field_simp; ring
    linarith
  have hothers : |∑ k ∈ Finset.univ.erase j, (H (c * (u - y k)) - if y k < u then (1 : ℝ) else 0)|
      ≤ 4 * n / (π * c * g) := by
    calc |∑ k ∈ Finset.univ.erase j, (H (c * (u - y k)) - if y k < u then (1 : ℝ) else 0)|
        ≤ ∑ k ∈ Finset.univ.erase j, |H (c * (u - y k)) - if y k < u then (1 : ℝ) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.univ.erase j, 4 / (π * c * g) := Finset.sum_le_sum hterm
      _ = ((n - 1 : ℕ) : ℝ) * (4 / (π * c * g)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin]
      _ ≤ (n : ℝ) * (4 / (π * c * g)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (by positivity)
      _ = 4 * n / (π * c * g) := by ring
  exact (abs_add_le _ _).trans (add_le_add hown hothers)

/-! ### On a main lobe the comb is strictly increasing -/

lemma comb_deriv_pos_near {n : ℕ} (y : Fin n → ℝ) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ i j, i ≠ j → g ≤ |y i - y j|) {c : ℝ} (hc : 10 * (n + 1) / g ≤ c)
    (j : Fin n) {v : ℝ} (hvj' : |v - y j| ≤ π / (2 * c)) :
    0 < ∑ k, c * sinc (c * (v - y k)) / π := by
  have hpi := pi_pos
  have hpi4 := pi_lt_d2
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hcg : 10 * ((n : ℝ) + 1) ≤ c * g := by rwa [div_le_iff₀ hg] at hc
  have hδg : π / (2 * c) ≤ g / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hvj : |c * (v - y j)| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos hc0]
    calc c * |v - y j| ≤ c * (π / (2 * c)) := mul_le_mul_of_nonneg_left hvj' hc0.le
      _ = π / 2 := by field_simp
  have hmain : 2 * c / π ^ 2 ≤ c * sinc (c * (v - y j)) / π := by
    have h1 : c * (2 / π) ≤ c * sinc (c * (v - y j)) :=
      mul_le_mul_of_nonneg_left (sinc_ge_two_div_pi hvj) hc0.le
    have h2 : 2 * c / π ^ 2 = c * (2 / π) / π := by field_simp
    rw [h2]
    exact div_le_div_of_nonneg_right h1 hpi.le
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
  have hothers : (n : ℝ) * -(2 / (π * g)) ≤
      ∑ k ∈ Finset.univ.erase j, c * sinc (c * (v - y k)) / π := by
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

theorem comb_strictMonoOn_lobe {n : ℕ} (y : Fin n → ℝ) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ i j, i ≠ j → g ≤ |y i - y j|) {c : ℝ} (hc : 10 * (n + 1) / g ≤ c) (j : Fin n) :
    StrictMonoOn (comb y c) (Set.Icc (y j - π / (2 * c)) (y j + π / (2 * c))) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun v _ => (hasDerivAt_comb y c v).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Icc] at hv
    rw [(hasDerivAt_comb y c v).deriv]
    exact comb_deriv_pos_near y hg hgap hc j (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩)

/-- The edges of a main lobe lie outside every main lobe. -/
lemma offLobe_of_edge {n : ℕ} (y : Fin n → ℝ) {g : ℝ} (hgap : ∀ i j, i ≠ j → g ≤ |y i - y j|)
    {δ : ℝ} (hδg : δ ≤ g / 4) (j : Fin n) {v : ℝ} (hv : |v - y j| = δ) : ∀ k, δ ≤ |v - y k| := by
  intro k
  by_cases hk : k = j
  · subst hk; rw [hv]
  · have h1 := hgap k j hk
    have h3 : |y k - y j| ≤ |v - y j| + |v - y k| := by
      calc |y k - y j| = |(v - y j) - (v - y k)| := by ring_nf
        _ ≤ |v - y j| + |v - y k| := abs_sub _ _
    have hδ0 : 0 ≤ δ := hv ▸ abs_nonneg _
    linarith

/-! ### The swing bound -/

/-- **Backward swings in the comb.** For points on the line at mutual distance `≥ g`, once
`c ≥ 10 (n+1)/g`: for all `u₁ ≤ u₂`, `comb(u₁) - comb(u₂) ≤ 2 (2/π² + 4n/(π c g))`. -/
theorem comb_backward_swing_le {n : ℕ} (y : Fin n → ℝ) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ i j, i ≠ j → g ≤ |y i - y j|) {c : ℝ} (hc : 10 * (n + 1) / g ≤ c)
    {u₁ u₂ : ℝ} (h12 : u₁ ≤ u₂) :
    comb y c u₁ - comb y c u₂ ≤ 2 * (2 / π ^ 2 + 4 * n / (π * c * g)) := by
  have hpi := pi_pos
  have hpi4 := pi_lt_d2
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hcg : 10 * ((n : ℝ) + 1) ≤ c * g := by rwa [div_le_iff₀ hg] at hc
  have hδg : π / (2 * c) ≤ g / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hδ0 : 0 < π / (2 * c) := by positivity
  have hD0 : 0 ≤ 2 / π ^ 2 + 4 * n / (π * c * g) := by positivity
  have hnear : ∀ u, (∀ k, π / (2 * c) ≤ |u - y k|) →
      |comb y c u - (below y u : ℝ)| ≤ 2 / π ^ 2 + 4 * n / (π * c * g) :=
    fun u hu => comb_near_count y hg hgap hc0 hu
  have hmono := comb_strictMonoOn_lobe y hg hgap hc
  -- both ends away from the main lobes
  have hA : ∀ v₁ v₂, v₁ ≤ v₂ → (∀ k, π / (2 * c) ≤ |v₁ - y k|) →
      (∀ k, π / (2 * c) ≤ |v₂ - y k|) →
      comb y c v₁ - comb y c v₂ ≤ 2 * (2 / π ^ 2 + 4 * n / (π * c * g)) := by
    intro v₁ v₂ hv h1 h2
    have e1 := abs_le.mp (hnear v₁ h1)
    have e2 := abs_le.mp (hnear v₂ h2)
    have hb : (below y v₁ : ℝ) ≤ below y v₂ := by exact_mod_cast below_mono y hv
    linarith [e1.2, e2.1]
  -- left end away from the main lobes
  have hB : ∀ v₁ u, v₁ ≤ u → (∀ k, π / (2 * c) ≤ |v₁ - y k|) →
      comb y c v₁ - comb y c u ≤ 2 * (2 / π ^ 2 + 4 * n / (π * c * g)) := by
    intro v₁ u hv h1
    by_cases hu : ∀ k, π / (2 * c) ≤ |u - y k|
    · exact hA v₁ u hv h1 hu
    · push_neg at hu
      obtain ⟨k, hk⟩ := hu
      have hk' := abs_lt.mp hk
      have hbedge : |(y k - π / (2 * c)) - y k| = π / (2 * c) := by
        rw [show (y k - π / (2 * c)) - y k = -(π / (2 * c)) by ring, abs_neg, abs_of_pos hδ0]
      have hboff := offLobe_of_edge y hgap hδg k hbedge
      have huI : u ∈ Set.Icc (y k - π / (2 * c)) (y k + π / (2 * c)) :=
        ⟨by linarith, by linarith⟩
      by_cases hvb : v₁ ≤ y k - π / (2 * c)
      · have hbI : y k - π / (2 * c) ∈ Set.Icc (y k - π / (2 * c)) (y k + π / (2 * c)) :=
          ⟨le_rfl, by linarith⟩
        have hle : comb y c (y k - π / (2 * c)) ≤ comb y c u :=
          (hmono k).monotoneOn hbI huI (by linarith)
        linarith [hA v₁ (y k - π / (2 * c)) hvb h1 hboff]
      · push_neg at hvb
        have hvI : v₁ ∈ Set.Icc (y k - π / (2 * c)) (y k + π / (2 * c)) :=
          ⟨hvb.le, by linarith⟩
        have hle : comb y c v₁ ≤ comb y c u := (hmono k).monotoneOn hvI huI hv
        linarith
  by_cases h1 : ∀ k, π / (2 * c) ≤ |u₁ - y k|
  · exact hB u₁ u₂ h12 h1
  · push_neg at h1
    obtain ⟨j, hj⟩ := h1
    have hj' := abs_lt.mp hj
    have haedge : |(y j + π / (2 * c)) - y j| = π / (2 * c) := by
      rw [show (y j + π / (2 * c)) - y j = π / (2 * c) by ring, abs_of_pos hδ0]
    have haoff := offLobe_of_edge y hgap hδg j haedge
    have hu1I : u₁ ∈ Set.Icc (y j - π / (2 * c)) (y j + π / (2 * c)) :=
      ⟨by linarith, by linarith⟩
    by_cases hu2 : u₂ ≤ y j + π / (2 * c)
    · have hu2I : u₂ ∈ Set.Icc (y j - π / (2 * c)) (y j + π / (2 * c)) := ⟨by linarith, hu2⟩
      have hle : comb y c u₁ ≤ comb y c u₂ := (hmono j).monotoneOn hu1I hu2I h12
      linarith
    · push_neg at hu2
      have haI : y j + π / (2 * c) ∈ Set.Icc (y j - π / (2 * c)) (y j + π / (2 * c)) :=
        ⟨by linarith, le_rfl⟩
      have hle : comb y c u₁ ≤ comb y c (y j + π / (2 * c)) :=
        (hmono j).monotoneOn hu1I haI (by linarith)
      linarith [hB (y j + π / (2 * c)) u₂ hu2.le haoff]

/-! ### The numbers: `< 1/2` level of swing, `< 0.28` level of reach -/

lemma tail_const_lt {n : ℕ} {c g : ℝ} (hg : 0 < g) (hc : 40 * (n + 1) / g ≤ c) :
    4 * (n : ℝ) / (π * c * g) < 1 / (10 * π) := by
  have hpi := pi_pos
  have hcg : 40 * ((n : ℝ) + 1) ≤ c * g := by rwa [div_le_iff₀ hg] at hc
  have hc0 : 0 < c * g := by nlinarith
  have hc0' : 0 < c := by
    by_contra h; push_neg at h; nlinarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma ten_le_forty {n : ℕ} {c g : ℝ} (hg : 0 < g) (hc : 40 * (n + 1) / g ≤ c) :
    10 * (n + 1) / g ≤ c :=
  le_trans (div_le_div_of_nonneg_right (by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) hg.le) hc

lemma swing_numeric : 4 / π ^ 2 + 1 / (5 * π) < 1 / 2 := by
  have h := pi_gt_d2
  have h1 : 4 / π ^ 2 < 4 / 3.14 ^ 2 := div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith)
  have h2 : 1 / (5 * π) < 1 / (5 * 3.14) := div_lt_div_of_pos_left one_pos (by norm_num) (by linarith)
  have h3 : (4 : ℝ) / 3.14 ^ 2 + 1 / (5 * 3.14) < 1 / 2 := by norm_num
  linarith

lemma reach_numeric : 2 / π ^ 2 + 1 / (10 * π) < 0.28 := by
  have h := pi_gt_d2
  have h1 : 2 / π ^ 2 < 2 / 3.14 ^ 2 := div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith)
  have h2 : 1 / (10 * π) < 1 / (10 * 3.14) := div_lt_div_of_pos_left one_pos (by norm_num) (by linarith)
  have h3 : (2 : ℝ) / 3.14 ^ 2 + 1 / (10 * 3.14) < 0.28 := by norm_num
  linarith

/-- **Backward swings stay below half a level.** For points on the line at mutual distance `≥ g`,
once `c ≥ 40 (n+1)/g`, every backward swing of the comb is less than `1/2` (half a tooth spacing). -/
theorem comb_backward_swing_lt_half {n : ℕ} (y : Fin n → ℝ) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ i j, i ≠ j → g ≤ |y i - y j|) {c : ℝ} (hc : 40 * (n + 1) / g ≤ c)
    {u₁ u₂ : ℝ} (h12 : u₁ ≤ u₂) : comb y c u₁ - comb y c u₂ < 1 / 2 := by
  have h := comb_backward_swing_le y hg hgap (ten_le_forty hg hc) h12
  have hE := tail_const_lt hg hc
  have e : 2 * (1 / (10 * π)) = 1 / (5 * π) := by field_simp; ring
  have e2 : 2 * (2 / π ^ 2) = 4 / π ^ 2 := by ring
  linarith [swing_numeric]

/-- The same in phase units (one level = `π`): every backward swing is `< 0.5π`. -/
theorem comb_backward_swing_lt_half_pi {n : ℕ} (y : Fin n → ℝ) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ i j, i ≠ j → g ≤ |y i - y j|) {c : ℝ} (hc : 40 * (n + 1) / g ≤ c)
    {u₁ u₂ : ℝ} (h12 : u₁ ≤ u₂) : π * comb y c u₁ - π * comb y c u₂ < π / 2 := by
  have h := comb_backward_swing_lt_half y hg hgap hc h12
  have hpi := pi_pos
  nlinarith

/-- **Backward motion stays near a crest.** For points on the line at mutual distance `≥ g`, once
`c ≥ 40 (n+1)/g`: wherever the comb is not increasing (`deriv ≤ 0`), it lies within `0.28` of the crest
`below y u` (an integer level), i.e. within `0.28π` of phase; in particular it is never on a tooth
level `m + 1/2`. -/
theorem comb_backward_near_crest {n : ℕ} (y : Fin n → ℝ) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ i j, i ≠ j → g ≤ |y i - y j|) {c : ℝ} (hc : 40 * (n + 1) / g ≤ c)
    {u : ℝ} (hd : deriv (comb y c) u ≤ 0) :
    |comb y c u - (below y u : ℝ)| < 0.28 ∧ ∀ m : ℤ, comb y c u ≠ m + 1 / 2 := by
  have hpi := pi_pos
  have hpi4 := pi_lt_d2
  have hc10 := ten_le_forty hg hc
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc10
  have hcg : 10 * ((n : ℝ) + 1) ≤ c * g := by rwa [div_le_iff₀ hg] at hc10
  have hδg : π / (2 * c) ≤ g / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hoff : ∀ k, π / (2 * c) ≤ |u - y k| := by
    intro k
    by_contra hk
    push_neg at hk
    have hpos := comb_deriv_pos_near y hg hgap hc10 k hk.le
    rw [(hasDerivAt_comb y c u).deriv] at hd
    linarith
  have hnear := comb_near_count y hg hgap hc0 hoff
  have hE := tail_const_lt hg hc
  have hreach : |comb y c u - (below y u : ℝ)| < 0.28 := by linarith [reach_numeric]
  refine ⟨hreach, fun m hm => ?_⟩
  rw [hm] at hreach
  have hk : ((m - (below y u : ℤ) : ℤ) : ℝ) + 1 / 2 = (m : ℝ) + 1 / 2 - (below y u : ℝ) := by
    push_cast; ring
  rw [← hk] at hreach
  rcases le_or_gt 0 (m - (below y u : ℤ)) with h0 | h0
  · have : (0 : ℝ) ≤ ((m - (below y u : ℤ) : ℤ) : ℝ) := by exact_mod_cast h0
    rw [abs_of_pos (by linarith)] at hreach
    linarith
  · have : ((m - (below y u : ℤ) : ℤ) : ℝ) ≤ -1 := by
      have : m - (below y u : ℤ) ≤ -1 := by omega
      exact_mod_cast this
    rw [abs_of_neg (by linarith)] at hreach
    linarith

end Generations

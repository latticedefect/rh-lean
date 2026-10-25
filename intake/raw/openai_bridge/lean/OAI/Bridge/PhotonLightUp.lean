import OAI.Bridge.PhotonContinuation

/-!
# The level zeros: they light up at the zeros of `L(η₀)` and die everywhere else (2026-10-22)

As the photon levels tighten (`k → ∞`, window `N_k → ∞`), `R_k = L(η₀) + D_k` with `D_k → 0` locally uniformly on
`0 < Re s < 4` (`TailOpenAI.LevelContinuation`, proved for the constructed levels:
`PhotonContinuation.levelContinuation_photonLevels`). This file states exactly what that does to the level zeros.

* `eventually_zeroFree` (**where nothing is**): on a compact `K` where `L(η₀)` has no zero, the levels are
  eventually zero-free.
* `limit_of_zeros` (**the zeros that persist**): a limit of level zeros (along any subsequence) is a zero of `L(η₀)`.
* `zeros_light_up` (**they light up**): every zero `ρ` of `L(η₀)` in the strip is lit by level zeros — for every
  `ε > 0`, infinitely many levels have a zero within `ε` of `ρ` (Hurwitz, `Bridge.Hurwitz.hurwitz_ne_zero_local`).
* `strip_zeroFree_iff` (**the exact statement**): `L(η₀)` has no zero in `½ < Re s < 1` iff the levels are eventually
  zero-free on every compact part of that strip.

Measured on the constructed levels `photonLevel j` (side notes `wigner/sweep.py`, box `[0.05, 1.5] × [0.5, 16]`):
L(η₀)'s zeros `½ + 8.0397i, 11.2492i, 14.1347i, 15.7046i` light up from the right at `j = 3, 4, 6, 6` and lock onto
the line, `|Re − ½| = 6.8e−8, 2.0e−7, 5.4e−5, 1.7e−5` at `j = 16` and `≤ 4.8e−9` at `j = 32`; every level zero with
`Re s > 0.55` is gone by `j = 8`. The levels `j = 1, 2, 4` are pure Eisenstein (`j = 1`:
`F_1 = 2ζ(s)ζ(s−1)(1 − 3^{1−s})`, to 12 digits), with exact zeros at `3/2 + iγ` from `ζ(s−1)`.

`strip_zeroFree_iff` says what those pictures prove and what they do not: zero-freeness at every height is the
strip RH for `L(η₀)`; the measurements show it below height 16.
-/

namespace OAI

noncomputable section
open Filter Topology Complex Metric Set

namespace Bridge.PhotonLightUp
open SevenEighths SevenEighths.HeckeFamily Bridge.PhotonLevels Bridge.PhotonEta0 Bridge.TailOpenAI
  Bridge.Hurwitz Bridge.PhotonLevelCM

variable (levels : ℕ → PhotonLevel photonTargetEta0)

lemma L_differentiableAt {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : DifferentiableAt ℂ (LFunction η₀) z :=
  LFunction_differentiableAt η₀ h0 (Or.inl h1)

lemma ne_zero_of_re_pos {z : ℂ} (h : 0 < z.re) : z ≠ 0 := by
  intro h0; rw [h0, Complex.zero_re] at h; exact lt_irrefl _ h

/-- **Where nothing is.** On a compact set inside the strip, away from `s = 1`, where `L(η₀)` has no zero, the
levels are eventually zero-free. -/
theorem eventually_zeroFree (hcont : LevelContinuation levels) {K : Set ℂ} (hK : IsCompact K)
    (hKs : ∀ z ∈ K, 0 < z.re ∧ z.re < 4 ∧ z ≠ 1) (hL : ∀ z ∈ K, LFunction η₀ z ≠ 0) :
    ∀ᶠ k in atTop, ∀ z ∈ K, z ≠ 2 → (levels k).R z ≠ 0 := by
  obtain ⟨D, _, hRD, hconv⟩ := hcont
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · exact Eventually.of_forall fun k z hz => by simp [hK0] at hz
  have hLc : ContinuousOn (fun z => ‖LFunction η₀ z‖) K := fun z hz =>
    (L_differentiableAt (ne_zero_of_re_pos (hKs z hz).1) (hKs z hz).2.2).continuousAt.norm.continuousWithinAt
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hKne hLc
  have hm : 0 < ‖LFunction η₀ w‖ := norm_pos_iff.mpr (hL w hw)
  have hKH : K ⊆ H0 := fun z hz => ⟨(hKs z hz).1, (hKs z hz).2.1⟩
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_H0).mp hconv K hKH hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ hm] with k hk z hz hz2
  have hd := hk z hz
  rw [dist_eq_norm, zero_sub, norm_neg] at hd
  have hmz : ‖LFunction η₀ w‖ ≤ ‖LFunction η₀ z‖ := hmin hz
  rw [hRD k z (hKs z hz).1 (hKs z hz).2.2 hz2]
  intro h0
  have : ‖LFunction η₀ z‖ = ‖D k z‖ := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
  linarith

/-- **The zeros that persist are zeros of `L(η₀)`.** If level zeros `z n` of `levels (φ n)` (`φ → ∞`) converge to
`ρ` in the strip, `ρ ≠ 1`, then `L(η₀, ρ) = 0`. -/
theorem limit_of_zeros (hcont : LevelContinuation levels) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {z : ℕ → ℂ} {ρ : ℂ} (hρ : 0 < ρ.re ∧ ρ.re < 4) (hρ1 : ρ ≠ 1) (hz : Tendsto z atTop (𝓝 ρ))
    (hzero : ∀ᶠ n in atTop, 0 < (z n).re ∧ z n ≠ 1 ∧ z n ≠ 2 ∧ (levels (φ n)).R (z n) = 0) :
    LFunction η₀ ρ = 0 := by
  obtain ⟨D, _, hRD, hconv⟩ := hcont
  -- `D_{φ n}(z n) → 0`
  have hconvφ : TendstoLocallyUniformlyOn (fun n => D (φ n)) (fun _ => 0) atTop H0 := by
    intro u hu x hx
    obtain ⟨t, ht, h⟩ := hconv u hu x hx
    exact ⟨t, ht, hφ.eventually h⟩
  have hzH : Tendsto z atTop (𝓝[H0] ρ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, hz.eventually (isOpen_H0.mem_nhds hρ)⟩
  have hD0 : Tendsto (fun n => D (φ n) (z n)) atTop (𝓝 0) :=
    hconvφ.tendsto_comp continuousWithinAt_const hρ hzH
  -- `L(z n) → L(ρ)`
  have hLc : Tendsto (fun n => LFunction η₀ (z n)) atTop (𝓝 (LFunction η₀ ρ)) :=
    ((L_differentiableAt (ne_zero_of_re_pos hρ.1) hρ1).continuousAt).tendsto.comp hz
  -- and `L(z n) = −D_{φ n}(z n)` eventually
  have heq : (fun n => LFunction η₀ (z n)) =ᶠ[atTop] fun n => -D (φ n) (z n) := by
    filter_upwards [hzero] with n hn
    have h := hRD (φ n) (z n) hn.1 hn.2.1 hn.2.2.1
    rw [hn.2.2.2] at h
    linear_combination -h
  have := (hD0.neg).congr' heq.symm
  rw [neg_zero] at this
  exact tendsto_nhds_unique hLc this

/-- **They light up.** Every zero `ρ` of `L(η₀)` in the strip is lit by the levels: for every `ε > 0`, infinitely many
levels have a zero within `ε` of `ρ`. -/
theorem zeros_light_up (hcont : LevelContinuation levels) {ρ : ℂ} (hρ : 0 < ρ.re ∧ ρ.re < 4) (hρ1 : ρ ≠ 1)
    (hLρ : LFunction η₀ ρ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ∃ z, dist z ρ < ε ∧ z ≠ 1 ∧ z ≠ 2 ∧ (levels k).R z = 0 := by
  obtain ⟨D, hDd, hRD, hconv⟩ := hcont
  have hρ0 : ρ ≠ 0 := ne_zero_of_re_pos hρ.1
  have hρ2 : ρ ≠ 2 := by
    intro h
    exact LFunction_ne_zero_of_one_lt_re η₀ (by rw [h]; norm_num) hLρ
  -- a small ball around `ρ` inside the strip, away from `1` and `2`
  set r : ℝ := min (min ε (dist ρ 1)) (min (dist ρ 2) (min ρ.re (4 - ρ.re))) with hr
  have hr0 : 0 < r := by
    have h1 : 0 < dist ρ 1 := dist_pos.mpr hρ1
    have h2 : 0 < dist ρ 2 := dist_pos.mpr hρ2
    have h3 : 0 < 4 - ρ.re := by linarith [hρ.2]
    simp only [hr, lt_min_iff]
    exact ⟨⟨hε, h1⟩, h2, hρ.1, h3⟩
  have hrε : r ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hball : ∀ z ∈ ball ρ r, 0 < z.re ∧ z.re < 4 ∧ z ≠ 1 ∧ z ≠ 2 := by
    intro z hz
    have hd : dist z ρ < r := hz
    have hre : |z.re - ρ.re| < r := by
      calc |z.re - ρ.re| = |(z - ρ).re| := by simp
        _ ≤ ‖z - ρ‖ := Complex.abs_re_le_norm _
        _ = dist z ρ := (dist_eq_norm z ρ).symm
        _ < r := hd
    have hr3 : r ≤ ρ.re := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr4 : r ≤ 4 - ρ.re := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hr1 : r ≤ dist ρ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hr2 : r ≤ dist ρ 2 := (min_le_right _ _).trans (min_le_left _ _)
    obtain ⟨hre1, hre2⟩ := abs_lt.mp hre
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · intro h; rw [h] at hd; rw [dist_comm] at hd; linarith
    · intro h; rw [h] at hd; rw [dist_comm] at hd; linarith
  by_contra hnot
  rw [not_frequently] at hnot
  -- then `L + D_k` is eventually zero-free on the ball, so by Hurwitz `L ≠ 0` on the ball: contradiction at `ρ`
  set U := ball ρ r
  have hU : IsOpen U := isOpen_ball
  have hUc : IsPreconnected U := (convex_ball ρ r).isPreconnected
  have hUH : U ⊆ H0 := fun z hz => ⟨(hball z hz).1, (hball z hz).2.1⟩
  have hF : ∀ k, DifferentiableOn ℂ (fun z => LFunction η₀ z + D k z) U := fun k z hz =>
    ((L_differentiableAt (ne_zero_of_re_pos (hball z hz).1) (hball z hz).2.2.1).differentiableWithinAt).add
      ((hDd k).mono hUH z hz)
  have hFne : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, LFunction η₀ z + D k z ≠ 0 := by
    intro K hKU _
    filter_upwards [hnot] with k hk z hz h0
    apply hk
    have hb := hball z (hKU hz)
    refine ⟨z, lt_of_lt_of_le (hKU hz) hrε, hb.2.2.1, hb.2.2.2, ?_⟩
    rw [hRD k z hb.1 hb.2.2.1 hb.2.2.2, h0]
  have hconvU : TendstoLocallyUniformlyOn (fun k z => LFunction η₀ z + D k z) (LFunction η₀) atTop U := by
    have hm := hconv.mono hUH
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hm ⊢
    intro δ hδ x hx
    obtain ⟨t, ht, h⟩ := hm δ hδ x hx
    refine ⟨t, ht, h.mono fun k hk y hy => ?_⟩
    have hky := hk y hy
    rw [dist_eq_norm, zero_sub, norm_neg] at hky
    rwa [dist_eq_norm, sub_add_cancel_left, norm_neg]
  have hρU : ρ ∈ U := mem_ball_self hr0
  -- a point of the ball where `L ≠ 0`: the zeros of `L` are isolated
  have hLdU : DifferentiableOn ℂ (LFunction η₀) U := fun z hz =>
    (L_differentiableAt (ne_zero_of_re_pos (hball z hz).1) (hball z hz).2.2.1).differentiableWithinAt
  have hLa : AnalyticAt ℂ (LFunction η₀) ρ := hLdU.analyticAt (hU.mem_nhds hρU)
  obtain ⟨z₁, hz₁U, hz₁⟩ : ∃ z₁ ∈ U, LFunction η₀ z₁ ≠ 0 := by
    rcases hLa.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      -- then the regularized `(s − 1)L(s)`, analytic on the strip, vanishes near `ρ`, hence at `2`
      have hH : IsPreconnected H0 :=
        ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 4)).isPreconnected
      have hRd : DifferentiableOn ℂ (HeckeReciprocal.regularizedL η₀) {z : ℂ | z ≠ 0} := fun z hz =>
        (HeckeReciprocal.regularizedL_differentiableAt η₀ hz).differentiableWithinAt
      have hRa : AnalyticOnNhd ℂ (HeckeReciprocal.regularizedL η₀) H0 := fun z hz =>
        hRd.analyticAt (isOpen_ne.mem_nhds (ne_zero_of_re_pos hz.1))
      have hR0 : HeckeReciprocal.regularizedL η₀ =ᶠ[𝓝 ρ] 0 := by
        filter_upwards [h, isOpen_ne.mem_nhds hρ0, isOpen_ne.mem_nhds hρ1] with z hz hz0 hz1
        rw [HeckeReciprocal.regularizedL_eq η₀ hz0 hz1, hz, mul_zero, Pi.zero_apply]
      have h2 := hRa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hH hρ hR0
        (show (2 : ℂ) ∈ H0 by constructor <;> norm_num)
      rw [HeckeReciprocal.regularizedL_eq η₀ (by norm_num) (by norm_num), Pi.zero_apply] at h2
      have hL2 : LFunction η₀ 2 ≠ 0 := LFunction_ne_zero_of_one_lt_re η₀ (by norm_num)
      norm_num at h2
      exact hL2 h2
    · obtain ⟨z₁, hz₁, hz₁U⟩ := (h.and (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hρU))).exists
      exact ⟨z₁, hz₁U, hz₁⟩
  exact hurwitz_ne_zero_local hU hUc hF hFne hconvU hz₁U hz₁ ρ hρU hLρ

/-- **The exact statement.** `L(η₀)` has no zero in `½ < Re s < 1` iff the tightening levels are eventually zero-free
on every compact part of that strip. -/
theorem strip_zeroFree_iff (hcont : LevelContinuation levels) :
    (∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → LFunction η₀ s ≠ 0) ↔
      ∀ K ⊆ {s : ℂ | 1 / 2 < s.re ∧ s.re < 1}, IsCompact K →
        ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).R z ≠ 0 := by
  constructor
  · intro hL K hK hKc
    have hne1 : ∀ z ∈ K, z ≠ 1 := fun z hz h => by
      have := (hK hz).2; rw [h, Complex.one_re] at this; exact lt_irrefl _ this
    have hne2 : ∀ z ∈ K, z ≠ 2 := fun z hz h => by
      have := (hK hz).2; rw [h] at this; norm_num at this
    have hev := eventually_zeroFree levels hcont hKc
      (fun z hz => ⟨by linarith [(hK hz).1], by linarith [(hK hz).2], hne1 z hz⟩)
      (fun z hz => hL z (hK hz).1 (hK hz).2)
    filter_upwards [hev] with k hk z hz
    exact hk z hz (hne2 z hz)
  · intro hlev s hs1 hs2 hLs
    set ε : ℝ := min (s.re - 1 / 2) (1 - s.re) / 2 with hεdef
    have hε : 0 < ε := by
      have : 0 < min (s.re - 1 / 2) (1 - s.re) := lt_min (by linarith) (by linarith)
      positivity
    have hεa : ε < s.re - 1 / 2 := by
      have := min_le_left (s.re - 1 / 2) (1 - s.re); rw [hεdef]; linarith
    have hεb : ε < 1 - s.re := by
      have := min_le_right (s.re - 1 / 2) (1 - s.re); rw [hεdef]; linarith
    have hK : closedBall s ε ⊆ {s : ℂ | 1 / 2 < s.re ∧ s.re < 1} := by
      intro z hz
      have hd : dist z s ≤ ε := hz
      have hre : |z.re - s.re| ≤ ε := by
        calc |z.re - s.re| = |(z - s).re| := by simp
          _ ≤ ‖z - s‖ := Complex.abs_re_le_norm _
          _ = dist z s := (dist_eq_norm z s).symm
          _ ≤ ε := hd
      obtain ⟨h1, h2⟩ := abs_le.mp hre
      exact ⟨by linarith, by linarith⟩
    have hev := hlev _ hK (isCompact_closedBall s ε)
    have hs1' : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hs2; exact lt_irrefl _ hs2
    have hfr := zeros_light_up levels hcont ⟨by linarith, by linarith⟩ hs1' hLs hε
    obtain ⟨k, ⟨z, hz, _, _, hzero⟩, hk⟩ := (hfr.and_eventually hev).exists
    exact hk z (mem_closedBall.mpr hz.le) hzero

/-! ### On the constructed photon levels -/

theorem photonLevels_eventually_zeroFree {K : Set ℂ} (hK : IsCompact K)
    (hKs : ∀ z ∈ K, 0 < z.re ∧ z.re < 4 ∧ z ≠ 1) (hL : ∀ z ∈ K, LFunction η₀ z ≠ 0) :
    ∀ᶠ k in atTop, ∀ z ∈ K, z ≠ 2 → (photonLevels k).R z ≠ 0 :=
  eventually_zeroFree photonLevels PhotonContinuation.levelContinuation_photonLevels hK hKs hL

theorem photonLevels_limit_of_zeros {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {z : ℕ → ℂ} {ρ : ℂ}
    (hρ : 0 < ρ.re ∧ ρ.re < 4) (hρ1 : ρ ≠ 1) (hz : Tendsto z atTop (𝓝 ρ))
    (hzero : ∀ᶠ n in atTop, 0 < (z n).re ∧ z n ≠ 1 ∧ z n ≠ 2 ∧ (photonLevels (φ n)).R (z n) = 0) :
    LFunction η₀ ρ = 0 :=
  limit_of_zeros photonLevels PhotonContinuation.levelContinuation_photonLevels hφ hρ hρ1 hz hzero

theorem photonLevels_light_up {ρ : ℂ} (hρ : 0 < ρ.re ∧ ρ.re < 4) (hρ1 : ρ ≠ 1) (hLρ : LFunction η₀ ρ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ∃ z, dist z ρ < ε ∧ z ≠ 1 ∧ z ≠ 2 ∧ (photonLevels k).R z = 0 :=
  zeros_light_up photonLevels PhotonContinuation.levelContinuation_photonLevels hρ hρ1 hLρ hε

theorem photonLevels_strip_zeroFree_iff :
    (∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → LFunction η₀ s ≠ 0) ↔
      ∀ K ⊆ {s : ℂ | 1 / 2 < s.re ∧ s.re < 1}, IsCompact K →
        ∀ᶠ k in atTop, ∀ z ∈ K, (photonLevels k).R z ≠ 0 :=
  strip_zeroFree_iff photonLevels PhotonContinuation.levelContinuation_photonLevels

/-! ### Narrowed by OpenAI's theorem

Above `41999/48000` OpenAI proves `L(η₀) = ζ·L(χ₋₃) ≠ 0` (`ConnectPhoton.eta0_ne_zero_openai`), so there the levels'
zeros die unconditionally, and the open statement is only about `½ < Re s ≤ 41999/48000`. -/

/-- **Above OpenAI's boundary the level zeros die, unconditionally.** -/
theorem photonLevels_zeroFree_above_openai {K : Set ℂ} (hK : IsCompact K)
    (hKs : ∀ z ∈ K, (41999 / 48000 : ℝ) < z.re ∧ z.re < 4 ∧ z ≠ 1) :
    ∀ᶠ k in atTop, ∀ z ∈ K, z ≠ 2 → (photonLevels k).R z ≠ 0 :=
  photonLevels_eventually_zeroFree hK
    (fun z hz => ⟨by linarith [(hKs z hz).1], (hKs z hz).2.1, (hKs z hz).2.2⟩)
    (fun z hz => ConnectPhoton.eta0_ne_zero_openai (hKs z hz).1 (hKs z hz).2.2)

/-- **The narrowed statement.** `L(η₀)` has no zero in `½ < Re s ≤ 41999/48000` iff the levels are eventually
zero-free on every compact part of `½ < Re s < 1`. -/
theorem photonLevels_narrow_iff :
    (∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 41999 / 48000 → LFunction η₀ s ≠ 0) ↔
      ∀ K ⊆ {s : ℂ | 1 / 2 < s.re ∧ s.re < 1}, IsCompact K →
        ∀ᶠ k in atTop, ∀ z ∈ K, (photonLevels k).R z ≠ 0 := by
  rw [← photonLevels_strip_zeroFree_iff]
  constructor
  · intro h s hs1 hs2
    by_cases hθ : s.re ≤ 41999 / 48000
    · exact h s hs1 hθ
    · have h1 : s ≠ 1 := by intro h1; rw [h1, Complex.one_re] at hs2; exact lt_irrefl _ hs2
      exact ConnectPhoton.eta0_ne_zero_openai (by push Not at hθ; exact_mod_cast hθ) h1
  · intro h s hs1 hs2
    exact h s hs1 (by linarith)

/-- **RH from the levels.** If the tightening levels are eventually zero-free on every compact part of the strip,
Mathlib's `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_levels_zeroFree
    (h : ∀ K ⊆ {s : ℂ | 1 / 2 < s.re ∧ s.re < 1}, IsCompact K →
      ∀ᶠ k in atTop, ∀ z ∈ K, (photonLevels k).R z ≠ 0) :
    RiemannHypothesis := by
  have hL := photonLevels_strip_zeroFree_iff.mpr h
  apply Bridge.CMTower.riemannHypothesis_of_zeta_ne_zero
  intro s hs
  by_cases hs1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hs1
  push Not at hs1
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hs1' : s ≠ 1 := by intro h1; rw [h1, Complex.one_re] at hs1; exact lt_irrefl _ hs1
  have hη := hL s hs hs1
  rw [HeckeDirichlet.LFunction_eq_dirichlet_product (1 : DirichletCharacter ℂ 1) hs0 hs1'] at hη
  simpa only [DirichletCharacter.LFunction_modOne_eq] using (mul_ne_zero_iff.mp hη).1

/-- **RH from the narrowed strip.** `L(η₀) ≠ 0` on `½ < Re s ≤ 41999/48000` gives Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_narrow
    (h : ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 41999 / 48000 → LFunction η₀ s ≠ 0) : RiemannHypothesis :=
  riemannHypothesis_of_levels_zeroFree (photonLevels_narrow_iff.mp h)

end Bridge.PhotonLightUp

end

end OAI

#print axioms OAI.Bridge.PhotonLightUp.photonLevels_eventually_zeroFree
#print axioms OAI.Bridge.PhotonLightUp.photonLevels_limit_of_zeros
#print axioms OAI.Bridge.PhotonLightUp.photonLevels_light_up
#print axioms OAI.Bridge.PhotonLightUp.photonLevels_strip_zeroFree_iff
#print axioms OAI.Bridge.PhotonLightUp.photonLevels_zeroFree_above_openai
#print axioms OAI.Bridge.PhotonLightUp.photonLevels_narrow_iff
#print axioms OAI.Bridge.PhotonLightUp.riemannHypothesis_of_levels_zeroFree
#print axioms OAI.Bridge.PhotonLightUp.riemannHypothesis_of_narrow

import Mathlib

/-!
# The general local loop law (V68)

`LocalLoop.lean` proved the loop law at the simple zeros on the critical line, where the bending
`b = ζ''(ρ)/ζ'(ρ)` has `Re b < 0` (the touchdown law). Here the same machinery is applied at ANY simple zero
`ρ ≠ 1` of ζ with `Re b ≠ 0`. The new ingredient is the reflection `g̃(w) = -conj g(-conj w)`: it keeps the
normalization `g̃(w) = w + …`, turns the bending `b` into `-conj b` (so it flips the sign of `Re b`), and maps the
line `Re w = s₀` to the line `Re w = -s₀`.

* `loop_right`, `loop_left_none`: for `Re b > 0` the model ties its loops on the RIGHT lines and none on the left.
* `general_loop_law_cw` (`Re b < 0`): own loops of ζ on `σ = Re ρ - τ²`, none on `σ = Re ρ + ε`.
* `general_loop_law_ccw` (`Re b > 0`): own loops on `σ = Re ρ + τ²`, none on `σ = Re ρ - ε`.
* `own_loop_right_of_offline`: a simple zero with `Re ρ > 1/2` and `Re b ≠ 0` ties its own loop on every line
  `σ = Re ρ ± τ²` of one side, all of them strictly between `1/2` and `1`: the trail `T_σ` crosses itself
  around height `Im ρ`.
-/

open Complex Real Set Filter Topology

namespace Generations

/-- Conjugation commutes with interval integrals. -/
lemma gl_integral_conj (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, (starRingEnd ℂ) (f x) = (starRingEnd ℂ) (∫ x in a..b, f x) := by
  simp only [intervalIntegral, integral_conj, map_sub]

/-- The reflection of a germ: `g̃(w) = -conj g(-conj w)`. -/
noncomputable def loopReflect (g : ℂ → ℂ) (w : ℂ) : ℂ := -(starRingEnd ℂ) (g (-(starRingEnd ℂ) w))

lemma continuous_loopReflect {g : ℂ → ℂ} (hg : Continuous g) : Continuous (loopReflect g) :=
  (Complex.continuous_conj.comp (hg.comp Complex.continuous_conj.neg)).neg

/-- The reflection keeps the normalization and turns the bending `b` into `-conj b`. -/
lemma loopReflect_taylor {g : ℂ → ℂ} {b : ℂ} {C r : ℝ}
    (htay : ∀ w : ℂ, ‖w‖ ≤ r → ‖g w - (w + b / 2 * w ^ 2)‖ ≤ C * ‖w‖ ^ 3) :
    ∀ w : ℂ, ‖w‖ ≤ r → ‖loopReflect g w - (w + -(starRingEnd ℂ) b / 2 * w ^ 2)‖ ≤ C * ‖w‖ ^ 3 := by
  intro w hw
  have hn : ‖-(starRingEnd ℂ) w‖ = ‖w‖ := by rw [norm_neg, Complex.norm_conj]
  have h := htay (-(starRingEnd ℂ) w) (by rw [hn]; exact hw)
  rw [hn] at h
  have e : loopReflect g w - (w + -(starRingEnd ℂ) b / 2 * w ^ 2) =
      -(starRingEnd ℂ) (g (-(starRingEnd ℂ) w) -
        (-(starRingEnd ℂ) w + b / 2 * (-(starRingEnd ℂ) w) ^ 2)) := by
    simp only [loopReflect, map_sub, map_add, map_neg, map_mul, map_div₀, map_pow, Complex.conj_conj, map_ofNat]
    ring
  rw [e, norm_neg, Complex.norm_conj]
  exact h

/-- On a vertical line the reflection reads `g̃(s₀ + iv) = -conj g(-s₀ + iv)`. -/
lemma loopReflect_line (g : ℂ → ℂ) (s₀ v : ℝ) :
    loopReflect g ((s₀ : ℂ) + v * I) = -(starRingEnd ℂ) (g (((-s₀ : ℝ) : ℂ) + v * I)) := by
  unfold loopReflect
  congr 3
  apply Complex.ext <;> simp

/-- The reflection maps the trail along `Re w = s₀` to the trail along `Re w = -s₀`. -/
lemma loopReflect_integral (g : ℂ → ℂ) (s₀ u₁ u₂ : ℝ) :
    ∫ v in u₁..u₂, loopReflect g ((s₀ : ℂ) + v * I) =
      -(starRingEnd ℂ) (∫ v in u₁..u₂, g (((-s₀ : ℝ) : ℂ) + v * I)) := by
  simp_rw [loopReflect_line]
  rw [intervalIntegral.integral_neg, gl_integral_conj]

/-- **Own loop on the right** (`Re b > 0`). For every small `τ > 0` the trail along `Re w = τ²` crosses itself around
`Im w = 0`. -/
theorem loop_right {g : ℂ → ℂ} (hg : Continuous g) {b : ℂ} (hb : 0 < b.re) {C r : ℝ} (hC : 0 ≤ C)
    (hr : 0 < r) (htay : ∀ w : ℂ, ‖w‖ ≤ r → ‖g w - (w + b / 2 * w ^ 2)‖ ≤ C * ‖w‖ ^ 3) :
    ∃ Λ > 0, ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ < τ₀ → ∃ u₁ u₂ : ℝ, -(Λ * τ) ≤ u₁ ∧ u₁ < 0 ∧ 0 < u₂ ∧
      u₂ ≤ Λ * τ ∧ ∫ v in u₁..u₂, g (((τ ^ 2 : ℝ) : ℂ) + v * I) = 0 := by
  have hb' : (-(starRingEnd ℂ) b).re < 0 := by simp; linarith
  obtain ⟨Λ, hΛ, τ₀, hτ₀, h⟩ := loop_left (continuous_loopReflect hg) hb' hC hr (loopReflect_taylor htay)
  refine ⟨Λ, hΛ, τ₀, hτ₀, fun τ hτ hτ₀' => ?_⟩
  obtain ⟨u₁, u₂, h1, h2, h3, h4, hint⟩ := h τ hτ hτ₀'
  refine ⟨u₁, u₂, h1, h2, h3, h4, ?_⟩
  rw [loopReflect_integral, neg_eq_zero, map_eq_zero, neg_neg] at hint
  exact hint

/-- **No own loop on the left** (`Re b > 0`). On every line `Re w = -ε`, `0 < ε < ε₀`, the trail is injective on
`[-δ, δ]`. -/
theorem loop_left_none {g : ℂ → ℂ} (hg : Continuous g) {b : ℂ} (hb : 0 < b.re) {C r : ℝ} (hC : 0 ≤ C)
    (hr : 0 < r) (htay : ∀ w : ℂ, ‖w‖ ≤ r → ‖g w - (w + b / 2 * w ^ 2)‖ ≤ C * ‖w‖ ^ 3) :
    ∃ δ > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ u₁ u₂ : ℝ, -δ ≤ u₁ → u₁ < u₂ → u₂ ≤ δ →
      ∫ v in u₁..u₂, g (((-ε : ℝ) : ℂ) + v * I) ≠ 0 := by
  have hb' : (-(starRingEnd ℂ) b).re < 0 := by simp; linarith
  obtain ⟨δ, hδ, ε₀, hε₀, h⟩ :=
    loop_right_none (continuous_loopReflect hg) hb' hC hr (loopReflect_taylor htay)
  refine ⟨δ, hδ, ε₀, hε₀, fun ε hε hεε₀ u₁ u₂ h1 h2 h3 h0 => h ε hε hεε₀ u₁ u₂ h1 h2 h3 ?_⟩
  rw [loopReflect_integral, h0, map_zero, neg_zero]

/-! ### From the model to ζ at any simple zero -/

/-- The rescaled zeta near ANY simple zero `ρ ≠ 1` satisfies the model hypotheses (the clamp radius stays below the
distance to the pole). -/
lemma zeta_model_data_gen {ρ : ℂ} (h1 : ρ ≠ 1) (hz : riemannZeta ρ = 0) (hz' : deriv riemannZeta ρ ≠ 0) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧
      Continuous (fun w => riemannZeta (ρ + ballClamp r w) / deriv riemannZeta ρ) ∧
      ∀ w : ℂ, ‖w‖ ≤ r →
        ‖riemannZeta (ρ + ballClamp r w) / deriv riemannZeta ρ -
          (w + deriv (deriv riemannZeta) ρ / deriv riemannZeta ρ / 2 * w ^ 2)‖ ≤ C * ‖w‖ ^ 3 := by
  obtain ⟨C₀, r₀, hC₀, hr₀, htay⟩ := analyticAt_taylor2 (loop_analyticAt_zeta h1)
  have hd : 0 < ‖ρ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  have hr : 0 < min r₀ (‖ρ - 1‖ / 2) := lt_min hr₀ (by positivity)
  have hrd : min r₀ (‖ρ - 1‖ / 2) < ‖ρ - 1‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨C₀ / ‖deriv riemannZeta ρ‖, min r₀ (‖ρ - 1‖ / 2), by positivity, hr, ?_, ?_⟩
  · refine Continuous.div_const ?_ _
    refine continuous_iff_continuousAt.mpr fun w => ?_
    have hne : ρ + ballClamp (min r₀ (‖ρ - 1‖ / 2)) w ≠ 1 := by
      intro h
      have e : ballClamp (min r₀ (‖ρ - 1‖ / 2)) w = -(ρ - 1) := by linear_combination h
      have h3 := norm_ballClamp_le hr w
      rw [e, norm_neg] at h3
      linarith
    exact ContinuousAt.comp (g := riemannZeta) (f := fun w => ρ + ballClamp (min r₀ (‖ρ - 1‖ / 2)) w) (x := w)
      (differentiableAt_riemannZeta hne).continuousAt
      (continuous_const.add (continuous_ballClamp hr)).continuousAt
  · intro w hw
    rw [ballClamp_of_le hr hw]
    have hT := htay w (hw.trans (min_le_left _ _))
    rw [hz] at hT
    have e : riemannZeta (ρ + w) / deriv riemannZeta ρ -
        (w + deriv (deriv riemannZeta) ρ / deriv riemannZeta ρ / 2 * w ^ 2) =
        (riemannZeta (ρ + w) - (0 + deriv riemannZeta ρ * w + deriv (deriv riemannZeta) ρ / 2 * w ^ 2)) /
          deriv riemannZeta ρ := by
      field_simp
      ring
    rw [e, norm_div, div_le_iff₀ (norm_pos_iff.mpr hz')]
    calc _ ≤ C₀ * ‖w‖ ^ 3 := hT
      _ = C₀ / ‖deriv riemannZeta ρ‖ * ‖w‖ ^ 3 * ‖deriv riemannZeta ρ‖ := by field_simp

/-- Transport of a vanishing integral of the rescaled germ to a vanishing integral of ζ. -/
lemma gl_transport {ρ A : ℂ} (hA : A ≠ 0) {r s₀ u₁ u₂ : ℝ} (hr : 0 < r) (hu : u₁ ≤ u₂)
    (hbox : ∀ v ∈ Icc u₁ u₂, |s₀| + |v| ≤ r) :
    (∫ v in u₁..u₂, riemannZeta (ρ + ballClamp r ((s₀ : ℂ) + v * I)) / A) = 0 ↔
      ∫ u in (ρ.im + u₁)..(ρ.im + u₂), riemannZeta (((ρ.re + s₀ : ℝ) : ℂ) + u * I) = 0 := by
  have hcongr : Set.EqOn (fun v : ℝ => riemannZeta (ρ + ballClamp r ((s₀ : ℂ) + v * I)) / A)
      (fun v : ℝ => riemannZeta (((ρ.re + s₀ : ℝ) : ℂ) + ((ρ.im + v : ℝ) : ℂ) * I) / A) (Set.uIcc u₁ u₂) := by
    intro v hv
    rw [Set.uIcc_of_le hu] at hv
    have hn : ‖(s₀ : ℂ) + v * I‖ ≤ r := (loop_norm_path s₀ v).trans (hbox v hv)
    simp only
    rw [ballClamp_of_le hr hn]
    congr 2
    apply Complex.ext <;> simp
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div, div_eq_zero_iff, or_iff_left hA]
  have hsub := intervalIntegral.integral_comp_add_left
    (fun u : ℝ => riemannZeta (((ρ.re + s₀ : ℝ) : ℂ) + (u : ℂ) * I)) ρ.im (a := u₁) (b := u₂)
  simp only at hsub
  rw [hsub]

/-- The loop window of the model, transported to ζ. -/
lemma gl_loop_to_zeta {ρ A : ℂ} (hA : A ≠ 0) {r Λ τ s₀ u₁ u₂ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hs : |s₀| = τ ^ 2) (hτr : τ * (Λ + 1) ≤ r) (h1 : -(Λ * τ) ≤ u₁) (h2 : u₁ < 0) (h3 : 0 < u₂)
    (h4 : u₂ ≤ Λ * τ) (hint : ∫ v in u₁..u₂, riemannZeta (ρ + ballClamp r ((s₀ : ℂ) + v * I)) / A = 0) :
    ∫ u in (ρ.im + u₁)..(ρ.im + u₂), riemannZeta (((ρ.re + s₀ : ℝ) : ℂ) + u * I) = 0 := by
  refine (gl_transport hA hr (by linarith) ?_).mp hint
  intro v hv
  have hv' : |v| ≤ Λ * τ := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hτ2 : τ ^ 2 ≤ τ := by nlinarith
  rw [hs]
  nlinarith

/-- The no-loop window of the model, transported to ζ. -/
lemma gl_none_to_zeta {ρ A : ℂ} (hA : A ≠ 0) {r δ ε : ℝ} (hr : 0 < r) (hδ : δ ≤ r / 2) (hε : |ε| ≤ r / 2)
    (hnone : ∀ u₁ u₂ : ℝ, -δ ≤ u₁ → u₁ < u₂ → u₂ ≤ δ →
      ∫ v in u₁..u₂, riemannZeta (ρ + ballClamp r ((ε : ℂ) + v * I)) / A ≠ 0) :
    ∀ t₁ t₂ : ℝ, ρ.im - δ ≤ t₁ → t₁ < t₂ → t₂ ≤ ρ.im + δ →
      ∫ u in t₁..t₂, riemannZeta (((ρ.re + ε : ℝ) : ℂ) + u * I) ≠ 0 := by
  intro t₁ t₂ h1 hlt h2 h0
  have hbox : ∀ v ∈ Icc (t₁ - ρ.im) (t₂ - ρ.im), |ε| + |v| ≤ r := by
    intro v hv
    have : |v| ≤ δ := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    linarith
  apply hnone (t₁ - ρ.im) (t₂ - ρ.im) (by linarith) (by linarith) (by linarith)
  rw [gl_transport hA hr (by linarith) hbox]
  simpa using h0

/-- **General local loop law, clockwise case.** At a simple zero `ρ ≠ 1` with bending `Re (ζ''/ζ')(ρ) < 0`:
own loops on the lines `σ = Re ρ - τ²` around height `Im ρ`, and none on the lines `σ = Re ρ + ε`. -/
theorem general_loop_law_cw {ρ : ℂ} (h1 : ρ ≠ 1) (hz : riemannZeta ρ = 0) (hz' : deriv riemannZeta ρ ≠ 0)
    (hb : (deriv (deriv riemannZeta) ρ / deriv riemannZeta ρ).re < 0) :
    (∃ Λ > 0, ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ < τ₀ → ∃ t₁ t₂ : ℝ, ρ.im - Λ * τ ≤ t₁ ∧ t₁ < ρ.im ∧ ρ.im < t₂ ∧
      t₂ ≤ ρ.im + Λ * τ ∧ ∫ u in t₁..t₂, riemannZeta (((ρ.re - τ ^ 2 : ℝ) : ℂ) + u * I) = 0) ∧
    (∃ δ > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ t₁ t₂ : ℝ, ρ.im - δ ≤ t₁ → t₁ < t₂ → t₂ ≤ ρ.im + δ →
      ∫ u in t₁..t₂, riemannZeta (((ρ.re + ε : ℝ) : ℂ) + u * I) ≠ 0) := by
  obtain ⟨C, r, hC, hr, hgc, htay⟩ := zeta_model_data_gen h1 hz hz'
  constructor
  · obtain ⟨Λ, hΛ, τ₀, hτ₀, hloop⟩ := loop_left hgc hb hC hr htay
    refine ⟨Λ, hΛ, min τ₀ (min 1 (r / (Λ + 1))), lt_min hτ₀ (lt_min one_pos (by positivity)),
      fun τ hτ hττ₀ => ?_⟩
    have hτ0 : τ < τ₀ := lt_of_lt_of_le hττ₀ (min_le_left _ _)
    have hτ1 : τ ≤ 1 := hττ₀.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hτr : τ * (Λ + 1) ≤ r := by
      have := hττ₀.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      rwa [le_div_iff₀ (by positivity)] at this
    obtain ⟨u₁, u₂, h1', h2, h3, h4, hint⟩ := hloop τ hτ hτ0
    have hs : |(-τ ^ 2 : ℝ)| = τ ^ 2 := by rw [abs_neg, abs_of_nonneg (by positivity)]
    have hz0 := gl_loop_to_zeta hz' hr hτ hτ1 hs hτr h1' h2 h3 h4 hint
    rw [show ρ.re + -τ ^ 2 = ρ.re - τ ^ 2 by ring] at hz0
    exact ⟨ρ.im + u₁, ρ.im + u₂, by linarith, by linarith, by linarith, by linarith, hz0⟩
  · obtain ⟨δ, hδ, ε₀, hε₀, hnone⟩ := loop_right_none hgc hb hC hr htay
    refine ⟨min δ (r / 2), lt_min hδ (by positivity), min ε₀ (r / 2), lt_min hε₀ (by positivity),
      fun ε hε hεε₀ => ?_⟩
    refine gl_none_to_zeta hz' hr (min_le_right _ _) ?_ (fun u₁ u₂ h1' h2 h3 => ?_)
    · rw [abs_of_pos hε]; exact hεε₀.le.trans (min_le_right _ _)
    · exact hnone ε hε (lt_of_lt_of_le hεε₀ (min_le_left _ _)) u₁ u₂
        (le_trans (neg_le_neg (min_le_left _ _)) h1') h2 (h3.trans (min_le_left _ _))

/-- **General local loop law, counter-clockwise case.** At a simple zero `ρ ≠ 1` with bending
`Re (ζ''/ζ')(ρ) > 0`: own loops on the lines `σ = Re ρ + τ²` around height `Im ρ`, and none on `σ = Re ρ - ε`. -/
theorem general_loop_law_ccw {ρ : ℂ} (h1 : ρ ≠ 1) (hz : riemannZeta ρ = 0) (hz' : deriv riemannZeta ρ ≠ 0)
    (hb : 0 < (deriv (deriv riemannZeta) ρ / deriv riemannZeta ρ).re) :
    (∃ Λ > 0, ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ < τ₀ → ∃ t₁ t₂ : ℝ, ρ.im - Λ * τ ≤ t₁ ∧ t₁ < ρ.im ∧ ρ.im < t₂ ∧
      t₂ ≤ ρ.im + Λ * τ ∧ ∫ u in t₁..t₂, riemannZeta (((ρ.re + τ ^ 2 : ℝ) : ℂ) + u * I) = 0) ∧
    (∃ δ > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ t₁ t₂ : ℝ, ρ.im - δ ≤ t₁ → t₁ < t₂ → t₂ ≤ ρ.im + δ →
      ∫ u in t₁..t₂, riemannZeta (((ρ.re - ε : ℝ) : ℂ) + u * I) ≠ 0) := by
  obtain ⟨C, r, hC, hr, hgc, htay⟩ := zeta_model_data_gen h1 hz hz'
  constructor
  · obtain ⟨Λ, hΛ, τ₀, hτ₀, hloop⟩ := loop_right hgc hb hC hr htay
    refine ⟨Λ, hΛ, min τ₀ (min 1 (r / (Λ + 1))), lt_min hτ₀ (lt_min one_pos (by positivity)),
      fun τ hτ hττ₀ => ?_⟩
    have hτ0 : τ < τ₀ := lt_of_lt_of_le hττ₀ (min_le_left _ _)
    have hτ1 : τ ≤ 1 := hττ₀.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hτr : τ * (Λ + 1) ≤ r := by
      have := hττ₀.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      rwa [le_div_iff₀ (by positivity)] at this
    obtain ⟨u₁, u₂, h1', h2, h3, h4, hint⟩ := hloop τ hτ hτ0
    have hs : |(τ ^ 2 : ℝ)| = τ ^ 2 := abs_of_nonneg (by positivity)
    have hz0 := gl_loop_to_zeta hz' hr hτ hτ1 hs hτr h1' h2 h3 h4 hint
    exact ⟨ρ.im + u₁, ρ.im + u₂, by linarith, by linarith, by linarith, by linarith, hz0⟩
  · obtain ⟨δ, hδ, ε₀, hε₀, hnone⟩ := loop_left_none hgc hb hC hr htay
    refine ⟨min δ (r / 2), lt_min hδ (by positivity), min ε₀ (r / 2), lt_min hε₀ (by positivity),
      fun ε hε hεε₀ => ?_⟩
    have key : ∀ t₁ t₂ : ℝ, ρ.im - min δ (r / 2) ≤ t₁ → t₁ < t₂ → t₂ ≤ ρ.im + min δ (r / 2) →
        ∫ u in t₁..t₂, riemannZeta (((ρ.re + -ε : ℝ) : ℂ) + u * I) ≠ 0 := by
      refine gl_none_to_zeta (ρ := ρ) (ε := -ε) hz' hr (min_le_right _ _) ?_ (fun u₁ u₂ h1' h2 h3 => ?_)
      · rw [abs_neg, abs_of_pos hε]; exact hεε₀.le.trans (min_le_right _ _)
      · exact hnone ε hε (lt_of_lt_of_le hεε₀ (min_le_left _ _)) u₁ u₂
          (le_trans (neg_le_neg (min_le_left _ _)) h1') h2 (h3.trans (min_le_left _ _))
    intro t₁ t₂ a1 a2 a3
    have := key t₁ t₂ a1 a2 a3
    rwa [show ρ.re + -ε = ρ.re - ε by ring] at this

/-- **An off-line zero ties its own loop right of the critical line.** If `ρ` is a simple zero with `Re ρ > 1/2`
and bending `Re (ζ''/ζ')(ρ) ≠ 0`, then for every small `τ > 0` there is a line `σ` with `1/2 < σ < 1` and
`|σ - Re ρ| = τ²` whose trail crosses itself around height `Im ρ`, inside `[Im ρ - Λτ, Im ρ + Λτ]`. -/
theorem own_loop_right_of_offline {ρ : ℂ} (hz : riemannZeta ρ = 0) (hre : 1 / 2 < ρ.re)
    (hz' : deriv riemannZeta ρ ≠ 0) (hb : (deriv (deriv riemannZeta) ρ / deriv riemannZeta ρ).re ≠ 0) :
    ∃ Λ > 0, ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ < τ₀ → ∃ σ : ℝ, 1 / 2 < σ ∧ σ < 1 ∧ |σ - ρ.re| = τ ^ 2 ∧
      ∃ t₁ t₂ : ℝ, ρ.im - Λ * τ ≤ t₁ ∧ t₁ < ρ.im ∧ ρ.im < t₂ ∧ t₂ ≤ ρ.im + Λ * τ ∧
        sigmaTrail σ t₁ = sigmaTrail σ t₂ := by
  have hlt1 : ρ.re < 1 := by
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz
  have h1 : ρ ≠ 1 := by intro h; rw [h] at hlt1; simp at hlt1
  -- the gap to the two walls `1/2` and `1`
  obtain ⟨κ, hκ, hκ1, hκ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ < ρ.re - 1 / 2 ∧ κ < 1 - ρ.re :=
    ⟨min (ρ.re - 1 / 2) (1 - ρ.re) / 2,
      by have := lt_min (sub_pos.mpr hre) (sub_pos.mpr hlt1); linarith,
      by linarith [min_le_left (ρ.re - 1 / 2) (1 - ρ.re)], by linarith [min_le_right (ρ.re - 1 / 2) (1 - ρ.re)]⟩
  have hsq : ∀ τ : ℝ, 0 < τ → τ < min 1 κ → τ ^ 2 < κ := fun τ hτ hτκ => by
    have a := lt_of_lt_of_le hτκ (min_le_left _ _)
    have b := lt_of_lt_of_le hτκ (min_le_right _ _)
    nlinarith
  have hcross : ∀ σ t₁ t₂ : ℝ, σ ≠ 1 → ∫ u in t₁..t₂, riemannZeta ((σ : ℂ) + u * I) = 0 →
      sigmaTrail σ t₁ = sigmaTrail σ t₂ := fun σ t₁ t₂ hσ hint =>
    ((trail_eq_iff (continuous_zeta_vertical hσ) t₁ t₂).mpr hint).symm
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · obtain ⟨⟨Λ, hΛ, τ₀, hτ₀, h⟩, -⟩ := general_loop_law_cw h1 hz hz' hneg
    refine ⟨Λ, hΛ, min τ₀ (min 1 κ), lt_min hτ₀ (lt_min one_pos hκ), fun τ hτ hττ₀ => ?_⟩
    have hτκ := hsq τ hτ (lt_of_lt_of_le hττ₀ (min_le_right _ _))
    obtain ⟨t₁, t₂, a1, a2, a3, a4, hint⟩ := h τ hτ (lt_of_lt_of_le hττ₀ (min_le_left _ _))
    refine ⟨ρ.re - τ ^ 2, by linarith, by nlinarith, ?_, t₁, t₂, a1, a2, a3, a4,
      hcross _ _ _ (by nlinarith) hint⟩
    rw [show ρ.re - τ ^ 2 - ρ.re = -τ ^ 2 by ring, abs_neg, abs_of_nonneg (by positivity)]
  · obtain ⟨⟨Λ, hΛ, τ₀, hτ₀, h⟩, -⟩ := general_loop_law_ccw h1 hz hz' hpos
    refine ⟨Λ, hΛ, min τ₀ (min 1 κ), lt_min hτ₀ (lt_min one_pos hκ), fun τ hτ hττ₀ => ?_⟩
    have hτκ := hsq τ hτ (lt_of_lt_of_le hττ₀ (min_le_right _ _))
    obtain ⟨t₁, t₂, a1, a2, a3, a4, hint⟩ := h τ hτ (lt_of_lt_of_le hττ₀ (min_le_left _ _))
    refine ⟨ρ.re + τ ^ 2, by nlinarith, by linarith, ?_, t₁, t₂, a1, a2, a3, a4,
      hcross _ _ _ (by linarith) hint⟩
    rw [show ρ.re + τ ^ 2 - ρ.re = τ ^ 2 by ring, abs_of_nonneg (by positivity)]

end Generations

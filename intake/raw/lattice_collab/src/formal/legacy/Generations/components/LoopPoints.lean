import Mathlib

/-!
# Loop points are the zeros (V68b)

A self-crossing of a σ-trail is a vanishing integral `∫_{t₁}^{t₂} ζ(σ + iu) du = 0` (`trail_eq_iff`). Collect the
vanishing integrals of half-width `d` into one function of `s = σ + im`, the **window integral**

  `windowZeta d s = ∫_{-d}^{d} ζ(s + iv) dv`,  so  `windowZeta d (σ + im) = 0 ⟺ T_σ(m - d) = T_σ(m + d)`.

For fixed `d` it is holomorphic in `s` (it is `-i (Φ(s + id) - Φ(s - id))` for a local primitive `Φ` of ζ), and
`windowZeta d s / (2d) → ζ(s)` uniformly near any point as `d → 0`. So the vanishing integrals of half-width `d` are
the zeros of a holomorphic deformation of ζ, and the minimum-modulus half of Hurwitz's theorem applies.

* `exists_zero_of_near`: a holomorphic `F` within `m/2` of a function that vanishes at the centre of a disc and has
  modulus `≥ m` on its rim has a zero inside the disc.
* `zero_is_loop_point`: at EVERY zero `ρ ≠ 1` of ζ (any order, any bending) and for every small `d`, some trail
  through the `η`-disc around `ρ` has a vanishing integral of half-width exactly `d`.
* `locally_simple_of_ne_zero`: off the zeros the trails are locally simple.
* **`isLoopPoint_iff`**: self-crossings shrink onto `s₀ ≠ 1` iff `ζ(s₀) = 0`.
* **`riemannHypothesis_iff_noOwnLoopsRight`**: RH ⟺ no point of `1/2 < Re s < 1` is a loop point.

No simplicity and no nondegeneracy are assumed. `GeneralLoop.lean` adds on which side the loops sit at simple zeros
with `Re (ζ''/ζ') ≠ 0`.
-/

open Complex Real Set Filter Topology Metric

namespace Generations

/-- **Zero creation** (the minimum-modulus half of Hurwitz). If `F` is holomorphic near the closed disc, `f` vanishes
at the centre, `‖f‖ ≥ m` on the rim and `‖F - f‖ < m/2` on the disc, then `F` has a zero in the open disc. -/
theorem exists_zero_of_near {f F : ℂ → ℂ} {c : ℂ} {r m : ℝ} {U : Set ℂ} (hr : 0 < r) (hm : 0 < m)
    (hcb : closedBall c r ⊆ U) (hF : DifferentiableOn ℂ F U) (hfc : f c = 0)
    (hsph : ∀ z ∈ sphere c r, m ≤ ‖f z‖) (hclose : ∀ z ∈ closedBall c r, ‖F z - f z‖ < m / 2) :
    ∃ z ∈ ball c r, F z = 0 := by
  by_contra hno
  push_neg at hno
  have hsph' : ∀ z ∈ sphere c r, m / 2 < ‖F z‖ := by
    intro z hz
    have h1 := hsph z hz
    have h2 := hclose z (sphere_subset_closedBall hz)
    have h3 := norm_sub_norm_le (f z) (f z - F z)
    rw [sub_sub_cancel, norm_sub_rev] at h3
    linarith
  have hne : ∀ z ∈ closedBall c r, F z ≠ 0 := by
    intro z hz h0
    rcases eq_or_lt_of_le (mem_closedBall.mp hz) with h | h
    · have := hsph' z (mem_sphere.mpr h); rw [h0, norm_zero] at this; linarith
    · exact hno z (mem_ball.mpr h) h0
  have hd : DiffContOnCl ℂ (fun z => (F z)⁻¹) (ball c r) :=
    ⟨(hF.mono (ball_subset_closedBall.trans hcb)).inv fun z hz => hne z (ball_subset_closedBall hz),
      by rw [closure_ball c hr.ne']; exact (hF.continuousOn.mono hcb).inv₀ hne⟩
  have hbd : ∀ z ∈ frontier (ball c r), ‖(F z)⁻¹‖ ≤ 2 / m := by
    intro z hz
    rw [frontier_ball c hr.ne'] at hz
    have h3 := hsph' z hz
    rw [norm_inv]
    exact (inv_le_comm₀ (by linarith) (by positivity)).mpr (by rw [inv_div]; linarith)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hbd
    (subset_closure (mem_ball_self hr))
  have hc := hclose c (mem_closedBall_self hr.le)
  rw [hfc, sub_zero] at hc
  have hpos : 0 < ‖F c‖ := norm_pos_iff.mpr (hne c (mem_closedBall_self hr.le))
  rw [norm_inv, inv_le_comm₀ hpos (by positivity), inv_div] at hmax
  linarith

/-- The window integral of ζ: all vanishing integrals of half-width `d` at once. -/
noncomputable def windowZeta (d : ℝ) (s : ℂ) : ℂ := ∫ v in (-d)..d, riemannZeta (s + v * I)

/-- `windowZeta d (σ + im) = ∫_{m-d}^{m+d} ζ(σ + iu) du`: its zeros are the self-crossings of half-width `d`. -/
lemma windowZeta_eq (d : ℝ) (s : ℂ) :
    windowZeta d s = ∫ u in (s.im - d)..(s.im + d), riemannZeta ((s.re : ℂ) + u * I) := by
  have hsub := intervalIntegral.integral_comp_add_left
    (fun u : ℝ => riemannZeta ((s.re : ℂ) + (u : ℂ) * I)) s.im (a := -d) (b := d)
  simp only at hsub
  rw [show s.im - d = s.im + -d by ring, ← hsub, windowZeta]
  congr 1
  ext v
  congr 1
  apply Complex.ext <;> simp

lemma lp_norm_add_vert (z : ℂ) (v : ℝ) : ‖z + v * I‖ ≤ ‖z‖ + |v| := by
  calc ‖z + v * I‖ ≤ ‖z‖ + ‖(v : ℂ) * I‖ := norm_add_le _ _
    _ = ‖z‖ + |v| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- On a disc avoiding the pole, the window integral is a difference of values of a primitive of ζ. -/
lemma windowZeta_primitive {c : ℂ} {R : ℝ} (h1 : ∀ z ∈ ball c R, z ≠ 1) {Φ : ℂ → ℂ}
    (hΦ : ∀ z ∈ ball c R, HasDerivAt Φ (riemannZeta z) z) {d : ℝ} (hd : 0 ≤ d) {s : ℂ} (hs : ‖s - c‖ + d < R) :
    windowZeta d s = -I * (Φ (s + d * I) - Φ (s - d * I)) := by
  have hmem : ∀ v ∈ uIcc (-d) d, s + v * I ∈ ball c R := by
    intro v hv
    rw [uIcc_of_le (by linarith)] at hv
    have hv' : |v| ≤ d := abs_le.mpr ⟨hv.1, hv.2⟩
    rw [mem_ball, dist_eq_norm, show s + v * I - c = (s - c) + v * I by ring]
    linarith [lp_norm_add_vert (s - c) v]
  have hder : ∀ v ∈ uIcc (-d) d,
      HasDerivAt (fun v : ℝ => Φ (s + v * I)) (riemannZeta (s + v * I) * I) v := by
    intro v hv
    have hpath : HasDerivAt (fun v : ℝ => s + (v : ℂ) * I) I v := by
      simpa using ((hasDerivAt_id v).ofReal_comp.mul_const I).const_add s
    exact (hΦ _ (hmem v hv)).comp v hpath
  have hcont : ContinuousOn (fun v : ℝ => riemannZeta (s + v * I) * I) (uIcc (-d) d) := by
    intro v hv
    have hz := (differentiableAt_riemannZeta (h1 _ (hmem v hv))).continuousAt
    have hp : ContinuousAt (fun v : ℝ => s + (v : ℂ) * I) v := by fun_prop
    exact ((ContinuousAt.comp (g := riemannZeta) (f := fun v : ℝ => s + (v : ℂ) * I) (x := v) hz hp).mul
      continuousAt_const).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
  rw [intervalIntegral.integral_mul_const] at hFTC
  have e : s + ((-d : ℝ) : ℂ) * I = s - d * I := by push_cast; ring
  rw [e] at hFTC
  rw [windowZeta]
  linear_combination (-I) * hFTC + (∫ v in (-d)..d, riemannZeta (s + v * I)) * I_sq

/-- For fixed `d ≥ 0`, the window integral is holomorphic on the disc of radius `R - d`. -/
lemma differentiableOn_windowZeta {c : ℂ} {R : ℝ} (h1 : ∀ z ∈ ball c R, z ≠ 1) {d : ℝ} (hd : 0 ≤ d) :
    DifferentiableOn ℂ (windowZeta d) (ball c (R - d)) := by
  have hζ : DifferentiableOn ℂ riemannZeta (ball c R) := fun z hz =>
    (differentiableAt_riemannZeta (h1 z hz)).differentiableWithinAt
  obtain ⟨Φ, hΦ⟩ := hζ.isExactOn_ball
  have hdI : ‖(d : ℂ) * I‖ = d := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hd]
  have hG : DifferentiableOn ℂ (fun s => -I * (Φ (s + d * I) - Φ (s - d * I))) (ball c (R - d)) := by
    intro s hs
    rw [mem_ball, dist_eq_norm] at hs
    have hp : s + d * I ∈ ball c R := by
      rw [mem_ball, dist_eq_norm, show s + d * I - c = (s - c) + d * I by ring]
      linarith [norm_add_le (s - c) ((d : ℂ) * I)]
    have hm : s - d * I ∈ ball c R := by
      rw [mem_ball, dist_eq_norm, show s - d * I - c = (s - c) - d * I by ring]
      linarith [norm_sub_le (s - c) ((d : ℂ) * I)]
    have a : DifferentiableAt ℂ (fun s => Φ (s + d * I)) s :=
      (hΦ _ hp).differentiableAt.comp s (differentiableAt_id.add_const _)
    have b : DifferentiableAt ℂ (fun s => Φ (s - d * I)) s :=
      (hΦ _ hm).differentiableAt.comp s (differentiableAt_id.sub_const _)
    exact ((a.sub b).const_mul (-I)).differentiableWithinAt
  refine hG.congr fun s hs => windowZeta_primitive h1 hΦ hd ?_
  rw [mem_ball, dist_eq_norm] at hs
  linarith

/-- The window average is close to ζ when ζ varies little along the window. -/
lemma windowZeta_sub_le {s : ℂ} {d ε : ℝ} (hd : 0 < d)
    (hc : ContinuousOn (fun v : ℝ => riemannZeta (s + v * I)) (uIcc (-d) d))
    (h : ∀ v : ℝ, |v| ≤ d → ‖riemannZeta (s + v * I) - riemannZeta s‖ ≤ ε) :
    ‖windowZeta d s / (2 * d) - riemannZeta s‖ ≤ ε := by
  have h2d : (2 * (d : ℂ)) ≠ 0 := by
    have : (2 * d : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hW : ∫ v in (-d)..d, (riemannZeta (s + v * I) - riemannZeta s) =
      windowZeta d s - (2 * (d : ℂ)) * riemannZeta s := by
    rw [intervalIntegral.integral_sub hc.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, Complex.real_smul, windowZeta]
    push_cast
    ring
  have hsplit : windowZeta d s / (2 * d) - riemannZeta s =
      (∫ v in (-d)..d, (riemannZeta (s + v * I) - riemannZeta s)) / (2 * d) := by
    rw [hW, sub_div, mul_div_cancel_left₀ _ h2d]
  have hbound : ‖∫ v in (-d)..d, (riemannZeta (s + v * I) - riemannZeta s)‖ ≤ ε * |d - -d| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv
    rw [uIoc_of_le (by linarith)] at hv
    exact h v (abs_le.mpr ⟨hv.1.le, hv.2⟩)
  have hlen : |d - -d| = 2 * d := by rw [abs_of_pos (by linarith)]; ring
  rw [hlen] at hbound
  rw [hsplit, norm_div, show (2 * (d : ℂ)) = ((2 * d : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  linarith

/-- **Every zero is the root of a curve of vanishing integrals.** At a zero `ρ ≠ 1` of ζ, of any order, for every
`η > 0` and every small `d > 0` the window integral of half-width `d` vanishes at some `s` with `‖s - ρ‖ < η`: the
trail on the line `σ = Re s` crosses itself, `T_σ(Im s - d) = T_σ(Im s + d)`. -/
theorem zero_is_loop_point {ρ : ℂ} (h1 : ρ ≠ 1) (hz : riemannZeta ρ = 0) {η : ℝ} (hη : 0 < η) :
    ∃ d₀ > 0, ∀ d : ℝ, 0 < d → d < d₀ → ∃ s : ℂ, ‖s - ρ‖ < η ∧ windowZeta d s = 0 := by
  have hR₀ : 0 < ‖ρ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  have hball1 : ∀ z ∈ ball ρ ‖ρ - 1‖, z ≠ 1 := by
    intro z hz' h
    rw [h, mem_ball, dist_eq_norm, norm_sub_rev] at hz'
    exact lt_irrefl _ hz'
  -- the zero is isolated
  have hiso : ∀ᶠ z in 𝓝[≠] ρ, riemannZeta z ≠ 0 := by
    rcases (loop_analyticAt_zeta h1).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (analyticOrderAt_eq_top.mpr h) (analyticOrderAt_zeta_ne_top h1)
    · exact h
  obtain ⟨ε₁, hε₁, hε₁ne⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hiso)
  obtain ⟨r, hr0, hrη, hrε, hrR⟩ : ∃ r : ℝ, 0 < r ∧ r < η ∧ r < ε₁ ∧ r ≤ ‖ρ - 1‖ / 4 :=
    ⟨min (min η ε₁) ‖ρ - 1‖ / 4, by positivity,
      by linarith [min_le_left (min η ε₁) ‖ρ - 1‖, min_le_left η ε₁],
      by linarith [min_le_left (min η ε₁) ‖ρ - 1‖, min_le_right η ε₁],
      by linarith [min_le_right (min η ε₁) ‖ρ - 1‖]⟩
  -- ζ does not vanish on the rim; its minimum there is `m > 0`
  have hsph : ∀ z ∈ sphere ρ r, riemannZeta z ≠ 0 := by
    intro z hz'
    have hd : dist z ρ = r := mem_sphere.mp hz'
    refine hε₁ne (by rw [hd]; exact hrε) ?_
    intro h; rw [h, dist_self] at hd; linarith
  have hcontζ : ContinuousOn riemannZeta (closedBall ρ (‖ρ - 1‖ / 2)) := fun z hz' =>
    (differentiableAt_riemannZeta (hball1 z (closedBall_subset_ball (by linarith) hz'))).continuousAt.continuousWithinAt
  obtain ⟨x₁, hx₁, hmin⟩ := (isCompact_sphere ρ r).exists_isMinOn (NormedSpace.sphere_nonempty.mpr hr0.le)
    (hcontζ.mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))).norm
  have hm : 0 < ‖riemannZeta x₁‖ := norm_pos_iff.mpr (hsph x₁ hx₁)
  -- uniform continuity of ζ on the closed disc of radius `‖ρ - 1‖/2`
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall ρ (‖ρ - 1‖ / 2)).uniformContinuousOn_of_continuous hcontζ)
    (‖riemannZeta x₁‖ / 4) (by positivity)
  refine ⟨min δ (‖ρ - 1‖ / 4), lt_min hδ (by positivity), fun d hd hdd => ?_⟩
  have hdδ : d < δ := lt_of_lt_of_le hdd (min_le_left _ _)
  have hdR : d < ‖ρ - 1‖ / 4 := lt_of_lt_of_le hdd (min_le_right _ _)
  have hF : DifferentiableOn ℂ (fun s => windowZeta d s / (2 * d)) (ball ρ (‖ρ - 1‖ - d)) :=
    (differentiableOn_windowZeta hball1 hd.le).div_const _
  have hcb : closedBall ρ r ⊆ ball ρ (‖ρ - 1‖ - d) := closedBall_subset_ball (by linarith)
  have hclose : ∀ z ∈ closedBall ρ r, ‖windowZeta d z / (2 * d) - riemannZeta z‖ < ‖riemannZeta x₁‖ / 2 := by
    intro z hz'
    have hzr : ‖z - ρ‖ ≤ r := by rw [← dist_eq_norm]; exact mem_closedBall.mp hz'
    have hseg : ∀ v : ℝ, |v| ≤ d → z + v * I ∈ closedBall ρ (‖ρ - 1‖ / 2) := by
      intro v hv
      rw [mem_closedBall, dist_eq_norm, show z + v * I - ρ = (z - ρ) + v * I by ring]
      linarith [lp_norm_add_vert (z - ρ) v]
    have hzc : z ∈ closedBall ρ (‖ρ - 1‖ / 2) := by
      rw [mem_closedBall, dist_eq_norm]; linarith
    have hc : ContinuousOn (fun v : ℝ => riemannZeta (z + v * I)) (uIcc (-d) d) := by
      refine hcontζ.comp (by fun_prop) fun v hv => hseg v ?_
      rw [uIcc_of_le (by linarith)] at hv
      exact abs_le.mpr ⟨hv.1, hv.2⟩
    have hle := windowZeta_sub_le hd hc (ε := ‖riemannZeta x₁‖ / 4) (fun v hv => by
      have hdist : dist (z + v * I) z < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
        linarith
      have := hδu (z + v * I) (hseg v hv) z hzc hdist
      rw [dist_eq_norm] at this
      exact this.le)
    linarith
  obtain ⟨s, hs, hs0⟩ := exists_zero_of_near hr0 hm hcb hF hz (fun z hz' => hmin hz') hclose
  refine ⟨s, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm] at hs; linarith
  · rcases div_eq_zero_iff.mp hs0 with h | h
    · exact h
    · exfalso
      have : (2 * d : ℝ) ≠ 0 := by positivity
      exact this (by exact_mod_cast h)

/-- **Off the zeros the trails are locally simple.** If `ζ(s₀) ≠ 0` there is a box of size `η` around `s₀` in which
no trail crosses itself. -/
theorem locally_simple_of_ne_zero {s₀ : ℂ} (h1 : s₀ ≠ 1) (hz : riemannZeta s₀ ≠ 0) :
    ∃ η > 0, ∀ σ t₁ t₂ : ℝ, |σ - s₀.re| < η → s₀.im - η < t₁ → t₁ < t₂ → t₂ < s₀.im + η →
      ∫ u in t₁..t₂, riemannZeta ((σ : ℂ) + u * I) ≠ 0 := by
  have hc := (differentiableAt_riemannZeta h1).continuousAt
  have hz0 : 0 < ‖riemannZeta s₀‖ := norm_pos_iff.mpr hz
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.mp hc (‖riemannZeta s₀‖ / 2) (by positivity)
  have hR : 0 < ‖s₀ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  refine ⟨min δ ‖s₀ - 1‖ / 2, by positivity, fun σ t₁ t₂ hσ h1' hlt h2 => ?_⟩
  have hpt : ∀ u ∈ Icc t₁ t₂, dist ((σ : ℂ) + u * I) s₀ < min δ ‖s₀ - 1‖ := by
    intro u hu
    have hu' : |u - s₀.im| < min δ ‖s₀ - 1‖ / 2 :=
      abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have e : (σ : ℂ) + u * I - s₀ = ((σ - s₀.re : ℝ) : ℂ) + ((u - s₀.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [dist_eq_norm, e]
    linarith [loop_norm_path (σ - s₀.re) (u - s₀.im)]
  have hne1 : ∀ u ∈ Icc t₁ t₂, (σ : ℂ) + u * I ≠ 1 := by
    intro u hu h
    have := hpt u hu
    rw [h, dist_eq_norm, norm_sub_rev] at this
    linarith [min_le_right δ ‖s₀ - 1‖]
  have hcont : ContinuousOn (fun u : ℝ => riemannZeta ((σ : ℂ) + u * I)) (uIcc t₁ t₂) := by
    rw [uIcc_of_le hlt.le]
    intro u hu
    have hp : ContinuousAt (fun u : ℝ => (σ : ℂ) + u * I) u := by fun_prop
    exact (ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ => (σ : ℂ) + u * I) (x := u)
      (differentiableAt_riemannZeta (hne1 u hu)).continuousAt hp).continuousWithinAt
  intro h0
  have hsplit : ∫ u in t₁..t₂, riemannZeta ((σ : ℂ) + u * I) =
      ((t₂ - t₁ : ℝ) : ℂ) * riemannZeta s₀ +
        ∫ u in t₁..t₂, (riemannZeta ((σ : ℂ) + u * I) - riemannZeta s₀) := by
    rw [intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, Complex.real_smul]
    ring
  have hbound : ‖∫ u in t₁..t₂, (riemannZeta ((σ : ℂ) + u * I) - riemannZeta s₀)‖ ≤
      ‖riemannZeta s₀‖ / 2 * |t₂ - t₁| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le hlt.le] at hu
    have := hδc (lt_of_lt_of_le (hpt u ⟨hu.1.le, hu.2⟩) (min_le_left _ _))
    rw [dist_eq_norm] at this
    exact this.le
  rw [h0] at hsplit
  have e : ((t₂ - t₁ : ℝ) : ℂ) * riemannZeta s₀ =
      -∫ u in t₁..t₂, (riemannZeta ((σ : ℂ) + u * I) - riemannZeta s₀) := by
    linear_combination -hsplit
  have hn : ‖((t₂ - t₁ : ℝ) : ℂ) * riemannZeta s₀‖ = (t₂ - t₁) * ‖riemannZeta s₀‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [e, norm_neg] at hn
  rw [abs_of_pos (by linarith : 0 < t₂ - t₁)] at hbound
  nlinarith

/-- `s₀` is a **loop point** if self-crossings of the σ-trails shrink onto it: every box of size `η` around `s₀`
contains a vanishing integral `∫_{t₁}^{t₂} ζ(σ + iu) du = 0`. -/
def IsLoopPoint (s₀ : ℂ) : Prop :=
  ∀ η > 0, ∃ σ t₁ t₂ : ℝ, |σ - s₀.re| < η ∧ s₀.im - η < t₁ ∧ t₁ < t₂ ∧ t₂ < s₀.im + η ∧
    ∫ u in t₁..t₂, riemannZeta ((σ : ℂ) + u * I) = 0

theorem isLoopPoint_of_zero {ρ : ℂ} (h1 : ρ ≠ 1) (hz : riemannZeta ρ = 0) : IsLoopPoint ρ := by
  intro η hη
  obtain ⟨d₀, hd₀, h⟩ := zero_is_loop_point h1 hz (η := η / 2) (by positivity)
  have hd : 0 < min d₀ (η / 2) / 2 := by positivity
  obtain ⟨s, hs, hs0⟩ := h (min d₀ (η / 2) / 2) hd (by linarith [min_le_left d₀ (η / 2)])
  have hdη : min d₀ (η / 2) / 2 < η / 2 := by linarith [min_le_right d₀ (η / 2)]
  have hre : |s.re - ρ.re| < η / 2 := by
    have := Complex.abs_re_le_norm (s - ρ); rw [Complex.sub_re] at this; linarith
  have him : |s.im - ρ.im| < η / 2 := by
    have := Complex.abs_im_le_norm (s - ρ); rw [Complex.sub_im] at this; linarith
  refine ⟨s.re, s.im - min d₀ (η / 2) / 2, s.im + min d₀ (η / 2) / 2, by linarith, ?_, by linarith, ?_, ?_⟩
  · linarith [(abs_lt.mp him).1]
  · linarith [(abs_lt.mp him).2]
  · rw [← windowZeta_eq]; exact hs0

theorem zero_of_isLoopPoint {s₀ : ℂ} (h1 : s₀ ≠ 1) (h : IsLoopPoint s₀) : riemannZeta s₀ = 0 := by
  by_contra hz
  obtain ⟨η, hη, hsimple⟩ := locally_simple_of_ne_zero h1 hz
  obtain ⟨σ, t₁, t₂, a, b, c, d, e⟩ := h η hη
  exact hsimple σ t₁ t₂ a b c d e

/-- **Loop points are exactly the zeros.** -/
theorem isLoopPoint_iff {s₀ : ℂ} (h1 : s₀ ≠ 1) : IsLoopPoint s₀ ↔ riemannZeta s₀ = 0 :=
  ⟨zero_of_isLoopPoint h1, isLoopPoint_of_zero h1⟩

/-- **No own loops right of the critical line**: no point of the strip `1/2 < Re s < 1` is a loop point, i.e. every
such point has a box in which no σ-trail crosses itself. Bridges (crossings over windows of fixed length) are allowed. -/
def NoOwnLoopsRight : Prop := ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → ¬ IsLoopPoint s

/-- **RH ⟺ no own loops right of the critical line.** -/
theorem riemannHypothesis_iff_noOwnLoopsRight : RiemannHypothesis ↔ NoOwnLoopsRight := by
  constructor
  · intro hRH s hs1 hs2 hloop
    have h1 : s ≠ 1 := by intro h; rw [h] at hs2; simp at hs2
    have hz := zero_of_isLoopPoint h1 hloop
    have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      rw [hn] at hs1
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      simp at hs1
      linarith
    have := hRH s hz htriv h1
    linarith
  · intro h ρ hρ htriv h1
    by_contra hre
    obtain ⟨ρ', hz', h1', hgt⟩ := exists_zero_re_gt hρ htriv h1 hre
    exact h ρ' hgt (re_lt_one_of_zero hz') (isLoopPoint_of_zero h1' hz')

end Generations

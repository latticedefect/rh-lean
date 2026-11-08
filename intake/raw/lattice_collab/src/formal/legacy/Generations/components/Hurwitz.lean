import Mathlib

/-!
# Hurwitz's theorem and the prime-trail bridge (V55d)

* `hurwitz_ne_zero`: a locally uniform limit of zero-free holomorphic functions on a connected open set is zero-free,
  unless it vanishes identically. Proved here from isolated zeros and the maximum modulus principle applied to `1/Fₙ`
  (not in Mathlib).
* `rightSlit`: `{Re s > 1/2}` with the real ray `[1, ∞)` removed. It is open and star-shaped about `3/4`, hence connected,
  and it contains every possible zero of ζ with real part `> 1/2` (ζ has no zeros with `Re s ≥ 1`).
* `riemannHypothesis_of_tendstoLocallyUniformlyOn`: if zero-free holomorphic functions converge to ζ locally uniformly on
  `rightSlit`, then the Riemann hypothesis holds.
* `riemannHypothesis_of_primeVelocity_tendsto`: in particular, if the prime-built trail's velocity
  `E_X(s) · exp(c_X(s))` (any entire corrections `c_X`) converges to ζ locally uniformly just right of the critical line,
  then RH. In trail language: a touchdown can only form where the convergence fails, i.e. on the boundary line.
  The converse (RH ⇒ this convergence, for the li correction) is classical and not formalized here.
-/

open Complex Filter Topology Metric Set

namespace Generations

/-- **Hurwitz's theorem (zero-free form).** -/
theorem hurwitz_ne_zero {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) U) (hFne : ∀ n, ∀ z ∈ U, F n z ≠ 0)
    (hlim : TendstoLocallyUniformlyOn F f atTop U) (hf : DifferentiableOn ℂ f U)
    {w : ℂ} (hw : w ∈ U) (hfw : f w ≠ 0) :
    ∀ z ∈ U, f z ≠ 0 := by
  intro z₀ hz₀ hzero
  have hfan : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  rcases (hfan z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero with hev | hev
  · exact hfw (hfan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hz₀ hev hw)
  -- a small circle around `z₀`, inside `U`, on which `f` does not vanish
  obtain ⟨ε, hε, hεne⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set r : ℝ := min ε δ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by rw [hr]; linarith [min_le_left ε δ]
  have hrδ : r < δ := by rw [hr]; linarith [min_le_right ε δ]
  have hcb : closedBall z₀ r ⊆ U := (closedBall_subset_ball hrδ).trans hδU
  have hsphU : sphere z₀ r ⊆ U := sphere_subset_closedBall.trans hcb
  have hfne_sph : ∀ z ∈ sphere z₀ r, f z ≠ 0 := by
    intro z hz
    have hd : dist z z₀ = r := mem_sphere.mp hz
    refine hεne (by rw [hd]; exact hrε) ?_
    intro h; rw [h, dist_self] at hd; linarith
  -- the minimum `m > 0` of `‖f‖` on the circle
  obtain ⟨x₁, hx₁, hmin⟩ := (isCompact_sphere z₀ r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr0.le) (hf.continuousOn.mono hsphU).norm
  set m : ℝ := ‖f x₁‖ with hm
  have hm0 : 0 < m := norm_pos_iff.mpr (hfne_sph x₁ hx₁)
  -- uniform convergence on the closed disc
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim (closedBall z₀ r) hcb
    (isCompact_closedBall z₀ r)
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp hunif) (m / 2) (by positivity)).exists
  -- on the circle `‖Fₙ‖ > m/2`, so `‖1/Fₙ‖ < 2/m` there
  have hbd : ∀ z ∈ frontier (ball z₀ r), ‖(F n z)⁻¹‖ ≤ 2 / m := by
    intro z hz
    rw [frontier_ball z₀ hr0.ne'] at hz
    have h1 : m ≤ ‖f z‖ := hmin hz
    have h2 : dist (f z) (F n z) < m / 2 := hn z (sphere_subset_closedBall hz)
    have h3 : m / 2 < ‖F n z‖ := by
      rw [dist_eq_norm] at h2
      have := norm_sub_norm_le (f z) (f z - F n z)
      simp only [sub_sub_cancel] at this
      linarith
    rw [norm_inv]
    exact (inv_le_comm₀ (by linarith) (by positivity)).mpr (by rw [inv_div]; linarith)
  -- maximum modulus for `1/Fₙ` on the disc
  have hd : DiffContOnCl ℂ (fun z => (F n z)⁻¹) (ball z₀ r) :=
    ((hF n).inv (hFne n)).diffContOnCl_ball hcb
  have hz₀cl : z₀ ∈ closure (ball z₀ r) := subset_closure (mem_ball_self hr0)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hbd hz₀cl
  -- but `Fₙ z₀` is within `m/2` of `f z₀ = 0`
  have hclose : dist (f z₀) (F n z₀) < m / 2 := hn z₀ (mem_closedBall_self hr0.le)
  rw [hzero, dist_zero_left] at hclose
  have hFz₀ : F n z₀ ≠ 0 := hFne n z₀ hz₀
  rw [norm_inv] at hmax
  have : m / 2 ≤ ‖F n z₀‖ := by
    have hpos : 0 < ‖F n z₀‖ := norm_pos_iff.mpr hFz₀
    rw [inv_le_comm₀ hpos (by positivity), inv_div] at hmax
    linarith
  linarith

/-- The real ray `[1, ∞)`. -/
def realRayOne : Set ℂ := {s | s.im = 0 ∧ 1 ≤ s.re}

/-- `{Re s > 1/2}` with the ray `[1, ∞)` removed. -/
def rightSlit : Set ℂ := {s | 1 / 2 < s.re} \ realRayOne

lemma isOpen_rightSlit : IsOpen rightSlit := by
  refine (isOpen_lt continuous_const Complex.continuous_re).sdiff ?_
  exact (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)

lemma starConvex_rightSlit : StarConvex ℝ (3 / 4 : ℂ) rightSlit := by
  intro y hy a b ha hb hab
  obtain ⟨hyre, hyray⟩ := hy
  have hyre' : 1 / 2 < y.re := hyre
  have hre : (a • (3 / 4 : ℂ) + b • y).re = a * (3 / 4) + b * y.re := by simp
  have him : (a • (3 / 4 : ℂ) + b • y).im = b * y.im := by simp
  refine ⟨?_, ?_⟩
  · show 1 / 2 < (a • (3 / 4 : ℂ) + b • y).re
    rw [hre]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; linarith
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hby : b * (1 / 2) ≤ b * y.re := mul_le_mul_of_nonneg_left hyre'.le hb
      linarith
  · rintro ⟨h0, h1⟩
    rw [him] at h0; rw [hre] at h1
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      rw [ha1, hb0] at h1; linarith
    · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hyim : y.im = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h hb0
        · exact h
      have hylt : y.re < 1 := by
        by_contra hge; exact hyray ⟨hyim, not_lt.mp hge⟩
      have hby : b * y.re < b * 1 := mul_lt_mul_of_pos_left hylt hbpos
      linarith

lemma three_quarters_mem_rightSlit : (3 / 4 : ℂ) ∈ rightSlit := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨-, h⟩; norm_num at h

lemma isPreconnected_rightSlit : IsPreconnected rightSlit :=
  (starConvex_rightSlit.isPathConnected three_quarters_mem_rightSlit).isConnected.isPreconnected

lemma two_add_I_mem_rightSlit : (2 + I : ℂ) ∈ rightSlit := by
  refine ⟨by simp; norm_num, ?_⟩
  rintro ⟨h, -⟩; simp at h

lemma differentiableOn_riemannZeta_rightSlit : DifferentiableOn ℂ riemannZeta rightSlit := by
  intro s hs
  refine (differentiableAt_riemannZeta ?_).differentiableWithinAt
  rintro rfl
  exact hs.2 ⟨by simp, by simp⟩

/-- **Bridge.** If zero-free holomorphic functions converge to ζ locally uniformly on `rightSlit`, then RH. -/
theorem riemannHypothesis_of_tendstoLocallyUniformlyOn {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) rightSlit) (hFne : ∀ n, ∀ z ∈ rightSlit, F n z ≠ 0)
    (hlim : TendstoLocallyUniformlyOn F riemannZeta atTop rightSlit) : RiemannHypothesis := by
  intro s hs htriv h1
  by_contra hre
  obtain ⟨ρ, hρ, hρ1, hρre⟩ := exists_zero_re_gt hs htriv h1 hre
  by_cases hge : 1 ≤ ρ.re
  · exact riemannZeta_ne_zero_of_one_le_re hge hρ
  have hρU : ρ ∈ rightSlit := ⟨hρre, fun h => hge h.2⟩
  have hz2 : riemannZeta (2 + I) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
  exact hurwitz_ne_zero isOpen_rightSlit isPreconnected_rightSlit hF hFne hlim
    differentiableOn_riemannZeta_rightSlit two_add_I_mem_rightSlit hz2 ρ hρU hρ

lemma differentiableOn_eulerHalf (X : ℕ) : DifferentiableOn ℂ (eulerHalf X) {s | 0 < s.re} := by
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  have hdef : eulerHalf X =
      fun s : ℂ => ∏ p ∈ (Finset.range (X + 1)).filter Nat.Prime, (1 - (p : ℂ) ^ (-s))⁻¹ := rfl
  rw [hdef]
  apply DifferentiableAt.fun_finset_prod
  intro p hp
  have hpp := (Finset.mem_filter.mp hp).2
  have hpow : DifferentiableAt ℂ (fun s : ℂ => (p : ℂ) ^ (-s)) s :=
    DifferentiableAt.const_cpow (differentiableAt_id.neg) (Or.inl (by exact_mod_cast hpp.ne_zero))
  exact ((differentiableAt_const (1 : ℂ)).sub hpow).inv (one_sub_natCast_cpow_ne_zero hpp hs)

/-- **The prime-trail bridge.** If the prime-built velocity `E_X(s) · exp(c_X(s))` (any entire corrections) converges
to ζ locally uniformly just right of the critical line, then RH. -/
theorem riemannHypothesis_of_primeVelocity_tendsto {c : ℕ → ℂ → ℂ} (hc : ∀ X, Differentiable ℂ (c X))
    (hlim : TendstoLocallyUniformlyOn (fun X s => eulerHalf X s * exp (c X s)) riemannZeta atTop rightSlit) :
    RiemannHypothesis := by
  have hsub : rightSlit ⊆ {s : ℂ | 0 < s.re} := fun s hs => lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hs.1
  refine riemannHypothesis_of_tendstoLocallyUniformlyOn (fun X => ?_) (fun X z hz => ?_) hlim
  · exact ((differentiableOn_eulerHalf X).mono hsub).mul ((hc X).differentiableOn.cexp)
  · exact mul_ne_zero (eulerHalf_ne_zero X (hsub hz)) (exp_ne_zero _)

end Generations

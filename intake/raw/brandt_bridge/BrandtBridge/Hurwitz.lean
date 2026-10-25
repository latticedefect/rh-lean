import Mathlib

/-!
# The forcing condition: Hurwitz's theorem, and RH from zero-free levels (clean port of `OAI.Bridge.Hurwitz`)

**Hurwitz's theorem** (`hurwitz_ne_zero`; not in Mathlib). Let analytic functions with no zeros on a
connected open set converge locally uniformly. Then the limit has no zeros there either, unless it is
identically zero. The proof is by minimum modulus. Near a zero `z₀` of the limit, `|f| ≥ m > 0` on a small
circle. For large `k`, `|F_k| ≥ m/2` on that circle and `|F_k(z₀)| < m/2`. Maximum modulus for the
analytic `1/F_k` contradicts this.

**The forcing condition.** In the OpenAI tree the limit is `LFunction η`, for a Hecke character `η`. Here it is
an arbitrary `L : ℂ → ℂ` analytic on `Re s > ½` with `L 2 ≠ 0` (`ne_zero_of_zeroFree_limit`,
`ne_zero_of_locally_zeroFree_limit`). The zeta version (`riemannHypothesis_of_zeroFree_limit`) takes
Mathlib's `riemannZeta` and `RiemannHypothesis`, and an arbitrary `L` that vanishes wherever `ζ` does (in
the OpenAI tree, `L(η₀, s) = ζ(s)·(…)`). The step `ζ ≠ 0` on `Re s > ½` implies `RiemannHypothesis` is proved
here from the functional equation (`riemannHypothesis_of_zeta_ne_zero`), where the OpenAI tree used its
`DeBruijnLadder`.
-/

namespace BrandtBridge

noncomputable section
open Filter Topology Metric

namespace Bridge.Hurwitz

/-- **Hurwitz's theorem, local form.** It is enough that each compact part of `U` is eventually zero-free for
the `F_k`; zeros that escape to infinity, such as the levels' high zeros, do not count. -/
theorem hurwitz_ne_zero_local {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F k) U)
    (hFne : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, F k z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F f atTop U)
    {z₁ : ℂ} (hz₁ : z₁ ∈ U) (hf₁ : f z₁ ≠ 0) :
    ∀ z ∈ U, f z ≠ 0 := by
  have hfd : DifferentiableOn ℂ f U := hconv.differentiableOn (Eventually.of_forall hF) hU
  have hfa : AnalyticOnNhd ℂ f U := hfd.analyticOnNhd hU
  intro z₀ hz₀ hf₀
  -- the zeros of `f` are isolated at `z₀`
  have hiso : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 := by
    rcases (hfa z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = 0 :=
        (h.filter_mono nhdsWithin_le_nhds).frequently
      exact hf₁ (hfa.eqOn_zero_of_preconnected_of_frequently_eq_zero hUc hz₀ hfreq hz₁)
    · exact h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hiso
  obtain ⟨δ, hδ, hδf⟩ := hiso
  set r := min ε δ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by
    have := min_le_left ε δ; rw [hr]; linarith
  have hrδ : r < δ := by
    have := min_le_right ε δ; rw [hr]; linarith
  have hcb : closedBall z₀ r ⊆ U := (closedBall_subset_ball hrε).trans hball
  -- `f ≠ 0` on the circle, so `|f| ≥ m > 0` there
  have hsph : ∀ z ∈ sphere z₀ r, f z ≠ 0 := by
    intro z hz
    have hd : dist z z₀ = r := mem_sphere.mp hz
    refine hδf (by rw [hd]; exact hrδ) ?_
    intro h
    rw [Set.mem_singleton_iff.mp h, dist_self] at hd
    linarith
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere z₀ r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr0.le)
    ((hfd.mono (sphere_subset_closedBall.trans hcb)).continuousOn.norm)
  set m := ‖f w‖ with hmdef
  have hm : 0 < m := norm_pos_iff.mpr (hsph w hw)
  -- uniform convergence on the closed disc
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv _ hcb
    (isCompact_closedBall z₀ r)
  obtain ⟨k, hk, hne⟩ := ((Metric.tendstoUniformlyOn_iff.mp hunif (m / 2) (by positivity)).and
    (hFne _ hcb (isCompact_closedBall z₀ r))).exists
  have hsk : ∀ z ∈ sphere z₀ r, m / 2 ≤ ‖F k z‖ := by
    intro z hz
    have h1 := hk z (sphere_subset_closedBall hz)
    have hmz : m ≤ ‖f z‖ := hmin hz
    rw [dist_eq_norm] at h1
    linarith [norm_sub_norm_le (f z) (F k z)]
  have hck : ‖F k z₀‖ < m / 2 := by
    have h1 := hk z₀ (mem_closedBall_self hr0.le)
    rwa [hf₀, dist_eq_norm, zero_sub, norm_neg] at h1
  -- maximum modulus for `1/F_k` on the disc
  have hdiff : DiffContOnCl ℂ (fun z => (F k z)⁻¹) (ball z₀ r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z₀ hr0.ne']
    exact ((hF k).mono hcb).inv (fun z hz => hne z hz)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff (C := 2 / m)
    (by
      rw [frontier_ball z₀ hr0.ne']
      intro z hz
      have h1 := hsk z hz
      have hpos : 0 < ‖F k z‖ := by linarith
      rw [norm_inv, inv_le_comm₀ hpos (by positivity), inv_div]
      exact h1)
    (subset_closure (mem_ball_self hr0))
  have hpos0 : 0 < ‖F k z₀‖ := norm_pos_iff.mpr (hne z₀ (mem_closedBall_self hr0.le))
  rw [norm_inv, inv_le_comm₀ hpos0 (by positivity), inv_div] at hmax
  linarith

/-- **Hurwitz's theorem.** A locally uniform limit of zero-free analytic functions on a connected open set
has no zeros there, unless it vanishes identically. -/
theorem hurwitz_ne_zero {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F k) U) (hFne : ∀ k, ∀ z ∈ U, F k z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F f atTop U)
    {z₁ : ℂ} (hz₁ : z₁ ∈ U) (hf₁ : f z₁ ≠ 0) :
    ∀ z ∈ U, f z ≠ 0 := by
  have hfd : DifferentiableOn ℂ f U := hconv.differentiableOn (Eventually.of_forall hF) hU
  have hfa : AnalyticOnNhd ℂ f U := hfd.analyticOnNhd hU
  intro z₀ hz₀ hf₀
  -- the zeros of `f` are isolated at `z₀`
  have hiso : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 := by
    rcases (hfa z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = 0 :=
        (h.filter_mono nhdsWithin_le_nhds).frequently
      exact hf₁ (hfa.eqOn_zero_of_preconnected_of_frequently_eq_zero hUc hz₀ hfreq hz₁)
    · exact h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hiso
  obtain ⟨δ, hδ, hδf⟩ := hiso
  set r := min ε δ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by
    have := min_le_left ε δ; rw [hr]; linarith
  have hrδ : r < δ := by
    have := min_le_right ε δ; rw [hr]; linarith
  have hcb : closedBall z₀ r ⊆ U := (closedBall_subset_ball hrε).trans hball
  -- `f ≠ 0` on the circle, so `|f| ≥ m > 0` there
  have hsph : ∀ z ∈ sphere z₀ r, f z ≠ 0 := by
    intro z hz
    have hd : dist z z₀ = r := mem_sphere.mp hz
    refine hδf (by rw [hd]; exact hrδ) ?_
    intro h
    rw [Set.mem_singleton_iff.mp h, dist_self] at hd
    linarith
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere z₀ r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr0.le)
    ((hfd.mono (sphere_subset_closedBall.trans hcb)).continuousOn.norm)
  set m := ‖f w‖ with hmdef
  have hm : 0 < m := norm_pos_iff.mpr (hsph w hw)
  -- uniform convergence on the closed disc
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv _ hcb
    (isCompact_closedBall z₀ r)
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif (m / 2) (by positivity)).exists
  have hsk : ∀ z ∈ sphere z₀ r, m / 2 ≤ ‖F k z‖ := by
    intro z hz
    have h1 := hk z (sphere_subset_closedBall hz)
    have hmz : m ≤ ‖f z‖ := hmin hz
    rw [dist_eq_norm] at h1
    linarith [norm_sub_norm_le (f z) (F k z)]
  have hck : ‖F k z₀‖ < m / 2 := by
    have h1 := hk z₀ (mem_closedBall_self hr0.le)
    rwa [hf₀, dist_eq_norm, zero_sub, norm_neg] at h1
  -- maximum modulus for `1/F_k` on the disc
  have hdiff : DiffContOnCl ℂ (fun z => (F k z)⁻¹) (ball z₀ r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z₀ hr0.ne']
    exact ((hF k).mono hcb).inv (fun z hz => hFne k z (hcb hz))
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff (C := 2 / m)
    (by
      rw [frontier_ball z₀ hr0.ne']
      intro z hz
      have h1 := hsk z hz
      have hpos : 0 < ‖F k z‖ := by linarith
      rw [norm_inv, inv_le_comm₀ hpos (by positivity), inv_div]
      exact h1)
    (subset_closure (mem_ball_self hr0))
  have hpos0 : 0 < ‖F k z₀‖ := norm_pos_iff.mpr (hFne k z₀ hz₀)
  rw [norm_inv, inv_le_comm₀ hpos0 (by positivity), inv_div] at hmax
  linarith

/-- **The forcing condition, for any `L` analytic on `Re s > ½` with `L 2 ≠ 0`.** Zero-free analytic `F_k` on
`Re s > ½`, converging locally uniformly there to `L`, force `L s ≠ 0` on `Re s > ½`. -/
theorem ne_zero_of_zeroFree_limit (L : ℂ → ℂ) (_hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re})
    (hL2 : L 2 ≠ 0) (F : ℕ → ℂ → ℂ)
    (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hFne : ∀ k, ∀ s : ℂ, 1 / 2 < s.re → F k s ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F L atTop {s : ℂ | 1 / 2 < s.re})
    (s : ℂ) (hs : 1 / 2 < s.re) : L s ≠ 0 :=
  hurwitz_ne_zero (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected hF (fun k z hz => hFne k z hz) hconv
    (z₁ := 2) (by norm_num) hL2 s hs

/-- **The forcing condition, local form.** Levels converging locally uniformly to `L` on `Re s > ½`, with
each compact part of the half-plane eventually zero-free, force `L s ≠ 0` on `Re s > ½`. -/
theorem ne_zero_of_locally_zeroFree_limit (L : ℂ → ℂ) (_hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re})
    (hL2 : L 2 ≠ 0) (F : ℕ → ℂ → ℂ)
    (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hFne : ∀ K ⊆ {s : ℂ | 1 / 2 < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, F k z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F L atTop {s : ℂ | 1 / 2 < s.re})
    (s : ℂ) (hs : 1 / 2 < s.re) : L s ≠ 0 :=
  hurwitz_ne_zero_local (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected hF hFne hconv
    (z₁ := 2) (by norm_num) hL2 s hs

/-- `ζ ≠ 0` on `Re s > ½` gives Mathlib's `RiemannHypothesis`. Proved from the functional equation (the
OpenAI tree reached this through its `DeBruijnLadder`). -/
theorem riemannHypothesis_of_zeta_ne_zero (hzf : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) :
    RiemannHypothesis := by
  intro s hs htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs0 : s ≠ 0 := by
      intro h0; rw [h0, riemannZeta_zero] at hs; norm_num at hs
    have hn : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
      intro n h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hfe := riemannZeta_one_sub (s := 1 - s) hn (by intro h; apply hs0; linear_combination -h)
    rw [sub_sub_cancel] at hfe
    have hre : 1 / 2 < (1 - s).re := by simp; linarith
    have hζ := hzf _ hre
    rw [hfe] at hs
    have hG : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hn
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have h3 : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
      apply (Complex.cpow_ne_zero_iff_of_exponent_ne_zero ?_).mpr
      · exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    have hc : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) = 0 := by
      rcases mul_eq_zero.mp hs with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact absurd h h2
            · exact absurd h h3
          · exact absurd h hG
        · exact h
      · exact absurd h hζ
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsk : s = -2 * (k : ℂ) := by
      have : (Real.pi : ℂ) * (1 - s) = (Real.pi : ℂ) * (2 * k + 1) := by linear_combination 2 * hk
      have := mul_left_cancel₀ hpi this
      linear_combination -this
    have hk0 : (0 : ℤ) ≤ k := by
      have := congrArg Complex.re hsk
      simp at this
      by_contra hkn
      have hk1 : k ≤ -1 := by omega
      have : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      linarith
    rcases hk0.eq_or_lt with h | h
    · apply hs0; rw [hsk, ← h]; simp
    · apply htriv
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk0
      refine ⟨m - 1, ?_⟩
      have hm1 : 1 ≤ m := by omega
      rw [hsk, hm]
      have : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
        rw [Nat.cast_sub hm1]; simp
      rw [this]; push_cast; ring
  · exact hzf s (by linarith) hs

/-- **The forcing condition.** Zero-free analytic `F_k` on `Re s > ½`, converging locally uniformly there to an
`L` that is analytic on `Re s > ½`, nonzero at `2`, and vanishes wherever `ζ` does (in the OpenAI tree,
`L(η₀, s) = ζ(s)·(…)`), give Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_zeroFree_limit (L : ℂ → ℂ) (_hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re})
    (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (F : ℕ → ℂ → ℂ)
    (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hFne : ∀ k, ∀ s : ℂ, 1 / 2 < s.re → F k s ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F L atTop {s : ℂ | 1 / 2 < s.re}) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_zeta_ne_zero
  intro s hs hz
  by_cases h1 : s = 1
  · exact riemannZeta_one_ne_zero (h1 ▸ hz)
  exact ne_zero_of_zeroFree_limit L _hL hL2 F hF hFne hconv s hs (hLζ s hs h1 hz)

end Bridge.Hurwitz

end

end BrandtBridge

#print axioms BrandtBridge.Bridge.Hurwitz.hurwitz_ne_zero
#print axioms BrandtBridge.Bridge.Hurwitz.hurwitz_ne_zero_local
#print axioms BrandtBridge.Bridge.Hurwitz.ne_zero_of_locally_zeroFree_limit
#print axioms BrandtBridge.Bridge.Hurwitz.ne_zero_of_zeroFree_limit
#print axioms BrandtBridge.Bridge.Hurwitz.riemannHypothesis_of_zeta_ne_zero
#print axioms BrandtBridge.Bridge.Hurwitz.riemannHypothesis_of_zeroFree_limit

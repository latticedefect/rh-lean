import OAI.Bridge.CMTower

/-!
# The forcing condition: Hurwitz's theorem, and RH from zero-free levels (2026-10-20)

**Hurwitz's theorem** (`hurwitz_ne_zero`; not in Mathlib). Let analytic functions with no zeros on a
connected open set converge locally uniformly. Then the limit has no zeros there either, unless it is
identically zero. The proof is by minimum modulus. Near a zero `z₀` of the limit, `|f| ≥ m > 0` on a small
circle. For large `k`, `|F_k| ≥ m/2` on that circle and `|F_k(z₀)| < m/2`. Maximum modulus for the
analytic `1/F_k` contradicts this.

**The forcing condition for RH** (`riemannHypothesis_of_zeroFree_limit`). Take OpenAI's Hecke character
`η₀` attached to the trivial Dirichlet character, so `L(η₀, s) = ζ(s)·(…)`. Suppose analytic functions `F_k`
have no zeros on `Re s > ½` and converge locally uniformly there to `L(η₀, ·)`. Then `ζ(s) ≠ 0` on
`Re s > ½`, and Mathlib's `RiemannHypothesis` holds. The limit is not identically zero because
`L(η₀, 2) ≠ 0`.

What the levels must supply, as the two inputs:
1. **Finite-level zero-freeness:** each level's complex-time evolution has no zeros on `Re s > ½`.
2. **Convergence in the strip:** the levels converge to `L(η₀, ·)` locally uniformly on `Re s > ½`.
   (`CMTower.complexTime_tendsto` has pointwise convergence only where the Dirichlet series converge
   absolutely.)
-/

namespace OAI

noncomputable section
open Filter Topology Metric

namespace Bridge.Hurwitz
open SevenEighths SevenEighths.HeckeFamily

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

/-- **The forcing condition, for any character of OpenAI's family.** Zero-free analytic `F_k` on `Re s > ½`,
converging locally uniformly there to `L(η, ·)`, force `L(η, s) ≠ 0` on `Re s > ½`. For the cubic ring
class characters, these are the towers measured in `LARGE_LEVELS_RESULTS.md`. -/
theorem LFunction_ne_zero_of_zeroFree_limit (η : Character) (F : ℕ → ℂ → ℂ)
    (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hFne : ∀ k, ∀ s : ℂ, 1 / 2 < s.re → F k s ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F (LFunction η) atTop {s : ℂ | 1 / 2 < s.re})
    (s : ℂ) (hs : 1 / 2 < s.re) : LFunction η s ≠ 0 :=
  hurwitz_ne_zero (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected hF (fun k z hz => hFne k z hz) hconv
    (z₁ := 2) (by norm_num) (LFunction_ne_zero_of_one_lt_re η (by norm_num)) s hs

/-- **The forcing condition, local form.** Levels converging locally uniformly to `L(η, ·)` on `Re s > ½`, with
each compact part of the half-plane eventually zero-free, force `L(η, s) ≠ 0` on `Re s > ½`. -/
theorem LFunction_ne_zero_of_locally_zeroFree_limit (η : Character) (F : ℕ → ℂ → ℂ)
    (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hFne : ∀ K ⊆ {s : ℂ | 1 / 2 < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, F k z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F (LFunction η) atTop {s : ℂ | 1 / 2 < s.re})
    (s : ℂ) (hs : 1 / 2 < s.re) : LFunction η s ≠ 0 :=
  hurwitz_ne_zero_local (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected hF hFne hconv
    (z₁ := 2) (by norm_num) (LFunction_ne_zero_of_one_lt_re η (by norm_num)) s hs

/-- OpenAI's Hecke character from the trivial Dirichlet character: `L(η₀, s) = ζ(s)·(…)`. -/
abbrev η₀ : Character := HeckeDirichlet.character (1 : DirichletCharacter ℂ 1)

/-- **The forcing condition.** Zero-free analytic `F_k` on `Re s > ½`, converging locally uniformly there to
OpenAI's `L(η₀, ·)`, give Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_zeroFree_limit (F : ℕ → ℂ → ℂ)
    (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hFne : ∀ k, ∀ s : ℂ, 1 / 2 < s.re → F k s ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F (LFunction η₀) atTop {s : ℂ | 1 / 2 < s.re}) :
    RiemannHypothesis := by
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {s : ℂ | 1 / 2 < s.re} := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have h2 : (1 / 2 : ℝ) < (2 : ℂ).re := by norm_num
  have hL := hurwitz_ne_zero hU hUc hF (fun k z hz => hFne k z hz) hconv
    (z₁ := 2) h2 (LFunction_ne_zero_of_one_lt_re η₀ (by norm_num))
  apply CMTower.riemannHypothesis_of_zeta_ne_zero
  intro s hs
  by_cases h1 : s = 1
  · simpa [h1] using riemannZeta_one_ne_zero
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; norm_num at hs
  have hH := hL s hs
  rw [HeckeDirichlet.LFunction_eq_dirichlet_product (1 : DirichletCharacter ℂ 1) hs0 h1] at hH
  have h' := (mul_ne_zero_iff.mp hH).1
  simpa only [DirichletCharacter.LFunction_modOne_eq] using h'

end Bridge.Hurwitz

end

end OAI

#print axioms OAI.Bridge.Hurwitz.hurwitz_ne_zero
#print axioms OAI.Bridge.Hurwitz.hurwitz_ne_zero_local
#print axioms OAI.Bridge.Hurwitz.LFunction_ne_zero_of_locally_zeroFree_limit
#print axioms OAI.Bridge.Hurwitz.LFunction_ne_zero_of_zeroFree_limit
#print axioms OAI.Bridge.Hurwitz.riemannHypothesis_of_zeroFree_limit

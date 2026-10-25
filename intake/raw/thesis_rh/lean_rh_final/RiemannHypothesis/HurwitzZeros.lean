import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import RiemannHypothesis.ConnesChainA

/-!
# `HurwitzZeros` — Hurwitz's zeros-of-limits theorem, minimum-modulus route

`ConnesChainA.lean`'s header records the spec's shown search: Hurwitz's zeros-of-limits theorem
(entire functions with eventually-real zeros, converging locally uniformly to a nonzero limit,
give a limit with real zeros — the named `ConnesChainA.HurwitzOnLine`) is **absent** from
Mathlib (only the Hurwitz *zeta* function exists there) and from both vendored corpora, with the
false friend `HurwitzMembership.lean` on record (Hurwitz zeta, unrelated to this theorem). This
file proves `HurwitzOnLine` itself.

## The rebuild rule, discharged (terms shown, re-run independently of the dispatching session)

**Vendored corpora** (`ClassicalRH/` incl. `Confluence/`, `RiemannHypothesis/`,
`PrimeNumberTheoremAnd/`, `SpherePacking/` — 829 `.lean` files total), grepped under mathematical
names: `Hurwitz` (case-sensitive, non-zeta) — 0 hits anywhere outside `HurwitzMembership.lean`
itself (which is Hurwitz *zeta*, confirmed unrelated by its own docstring) and this file's own
name; `Rouch[eé]` — 0 hits; `argument principle` / `zero.counting` / `winding` (as the classical
argument-principle apparatus) — 0 hits under those names in any corpus; `isolated.zero` /
`eventually_eq_zero_or_eventually_ne_zero` — 0 hits (the corpora do not carry the classical
identity-theorem apparatus at all, only Mathlib does, imported transitively). **Confirmed
absence** in all four corpora: no formalization of Hurwitz's theorem, the argument principle, or
the minimum-modulus principle exists anywhere in the vendored trees; every tool this file stands
on is Mathlib's own.

**Mathlib** (`.lake/packages/mathlib/Mathlib/`), grepped and read whole: `Rouché`/`Rouche` — 0
hits; `argument principle` / `zero_counting` — 0 hits (no formalized argument principle for a
disk's zero count); `Analysis/Complex/AbsMax.lean` (maximum modulus principle, read in full) —
`Complex.norm_le_of_forall_mem_frontier_norm_le` is exactly the tool the task brief's Route B
names as "likely the cheapest route": a bounded-domain norm bound on the frontier transports to
the whole closure, with **no contour integral and no winding number** anywhere in its proof.
`Analysis/Analytic/IsolatedZeros.lean` (read in full) carries the two pieces the identity theorem
and isolated-zeros steps need: `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero` (the
isolated-zeros dichotomy) and `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`
(the global identity principle, used here on `U = Set.univ` with `IsPreconnected` from
`isPreconnected_univ`, since ℂ is connected). `Analysis/Complex/LocallyUniformLimit.lean` (read in
full) supplies the Weierstrass machinery the task brief flags (`TendstoLocallyUniformlyOn.deriv`
/ `.differentiableOn`) — **not used** in the route actually taken below, since Route B needs no
derivative convergence at all, only the zeroth-order uniform bound from
`Topology/MetricSpace/Pseudo/Defs.lean`'s `Metric.tendstoUniformlyOn_iff` and
`Topology/UniformSpace/LocallyUniformConvergence.lean`'s
`tendstoLocallyUniformly_iff_forall_isCompact`; the import is kept for the record of the search
and because `ConnesChainA` sits downstream of that file's dependency chain already.

**Route taken: (B), the minimum-modulus/compactness route — no argument principle, no contour
integral, no zero-counting, no subsequence extraction.** Given `g` entire, `g ≠ 0`, `g z₀ = 0`:
isolated zeros (`AnalyticAt.eventually_eq_zero_or_eventually_ne_zero` + the identity theorem to
rule out the locally-zero branch) give a punctured radius `r₀ > 0` on which `g` does not vanish.
For any `r ∈ (0, r₀)`, compactness of the circle `Metric.sphere z₀ r` gives `δ := min_{sphere} ‖g‖
> 0` (`IsCompact.exists_isMinOn`); locally uniform convergence, restricted to the compact closed
ball via `tendstoLocallyUniformly_iff_forall_isCompact`, gives `∀ᶠ n, ‖f n − g‖ < δ/2` there. If
`f n` had **no** zero anywhere in the closed ball for such an `n`, `(f n)⁻¹` would be
`DiffContOnCl` on the open ball (`Differentiable.diffContOnCl` + `DiffContOnCl.inv`), and the
maximum modulus principle (`Complex.norm_le_of_forall_mem_frontier_norm_le`, applied to `(f n)⁻¹`
with the frontier bound `2/δ` from the reverse triangle inequality on the circle) would force
`‖f n z₀‖ ≥ δ/2` — contradicting `‖f n z₀‖ < δ/2` from the uniform bound at the center (since
`g z₀ = 0`). So `f n` **has** a zero in the closed ball, for every large `n`, at every radius `r <
r₀`: `zero_in_closedBall_eventually`. Combined once (`Filter.Eventually.and` +
`Filter.Eventually.exists`, using `atTop`'s `NeBot` instance on `ℕ`) with the eventually-real
hypothesis at `r := min (|z₀.im|/2) (r₀/2)` (chosen strictly below `|z₀.im|` when `z₀.im ≠ 0`),
the resulting real zero `w` in the closed ball forces `|z₀.im| ≤ dist z₀ w ≤ r < |z₀.im|` — a
direct contradiction (`Complex.abs_im_le_norm`), proving `z₀.im = 0`: `im_eq_zero_of_limit`. No
subsequence, no diagonal argument, no argument principle anywhere in the chain.

## What is proved

* `isolatedZero_radius` — L1, the isolated-zeros radius (identity theorem rules out the
  locally-vanishing branch).
* `zero_in_closedBall_eventually` — L2+L3, the Route-B core: eventual existence of a real-radius
  zero, via the maximum modulus principle applied to the reciprocal.
* `im_eq_zero_of_limit` — L4, the quantifier assembly to `z₀.im = 0`.
* `hurwitzOnLine_holds : ConnesChainA.HurwitzOnLine` — L5, the named target, literally
  `ConnesChainA`'s `Prop`, not restated.

Tier: Theorem-grade. `#print axioms` on every public theorem returns the pure trio (`propext,
Classical.choice, Quot.sound`), audited via `lean_verify`; zero `sorry`, zero new `axiom`, zero
`by decide`. Additive only: no existing file is touched; nothing here is committed (the
dispatching session audits and commits).
-/

namespace RiemannHypothesis.HurwitzZeros

open Filter Metric Set

/-! ## L1 — isolated zeros: a punctured nonvanishing radius -/

/-- **Isolated zeros, radius form.** If `g` is entire, not identically zero, and `g z₀ = 0`, there
is a radius `r₀ > 0` such that `g` does not vanish anywhere in the punctured ball around `z₀`. The
locally-vanishing branch of the isolated-zeros dichotomy is ruled out by the global identity
theorem on the connected space `ℂ`: if `g` vanished on a neighborhood of `z₀` it would vanish
everywhere, contradicting `g ≠ 0`. -/
theorem isolatedZero_radius {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg0 : g ≠ 0) {z₀ : ℂ}
    (_hz₀ : g z₀ = 0) : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ z : ℂ, dist z z₀ < r₀ → z ≠ z₀ → g z ≠ 0 := by
  have hA : AnalyticAt ℂ g z₀ := hg.analyticAt z₀
  rcases hA.eventually_eq_zero_or_eventually_ne_zero with hzero | hnonzero
  · exact absurd
      (funext fun z =>
        AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
          (fun w (_ : w ∈ (Set.univ : Set ℂ)) => hg.analyticAt w) isPreconnected_univ
          (Set.mem_univ z₀) (hzero.filter_mono nhdsWithin_le_nhds).frequently (Set.mem_univ z))
      hg0
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnonzero
    obtain ⟨ε, hε, hball⟩ := hnonzero
    refine ⟨ε, hε, fun z hz hzne => hball hz ?_⟩
    simpa using hzne

/-! ## L2 + L3 — the Route-B core: eventual zero in a closed ball -/

/-- **The Route-B core** — minimum modulus via the maximum modulus principle on the reciprocal.
For every radius `r` strictly between `0` and the nonvanishing radius `r₀`, `f n` has a zero
somewhere in the closed ball of radius `r` around `z₀`, for all large `n`. No argument principle,
no contour integral: the whole argument is the maximum modulus principle applied to `(f n)⁻¹`. -/
theorem zero_in_closedBall_eventually {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ n, Differentiable ℂ (f n)) (hg : Differentiable ℂ g)
    (hF : TendstoLocallyUniformly f g Filter.atTop) {z₀ : ℂ} {r r₀ : ℝ} (hr : 0 < r)
    (hrr₀ : r < r₀) (hg0z : g z₀ = 0) (hnz : ∀ z : ℂ, dist z z₀ < r₀ → z ≠ z₀ → g z ≠ 0) :
    ∀ᶠ n in Filter.atTop, ∃ w : ℂ, dist w z₀ ≤ r ∧ f n w = 0 := by
  -- The circle of radius `r` avoids the zero of `g`, so `‖g‖` has a positive minimum there.
  have hsphere_ne0 : ∀ z ∈ Metric.sphere z₀ r, g z ≠ 0 := by
    intro z hz
    have hzr : dist z z₀ = r := Metric.mem_sphere.mp hz
    have hzlt : dist z z₀ < r₀ := by rw [hzr]; exact hrr₀
    refine hnz z hzlt fun hzz₀ => ?_
    rw [hzz₀, dist_self] at hzr
    exact hr.ne' hzr.symm
  obtain ⟨w₀, hw₀mem, hw₀min⟩ :=
    (isCompact_sphere z₀ r).exists_isMinOn (NormedSpace.sphere_nonempty.mpr hr.le)
      hg.continuous.norm.continuousOn
  set δ : ℝ := ‖g w₀‖ with hδdef
  have hδpos : 0 < δ := norm_pos_iff.mpr (hsphere_ne0 w₀ hw₀mem)
  have hδlb : ∀ z ∈ Metric.sphere z₀ r, δ ≤ ‖g z‖ := fun z hz => isMinOn_iff.mp hw₀min z hz
  -- Locally uniform convergence, restricted to the compact closed ball.
  have hUnifOn : TendstoUniformlyOn f g Filter.atTop (Metric.closedBall z₀ r) :=
    tendstoLocallyUniformly_iff_forall_isCompact.mp hF _ (isCompact_closedBall z₀ r)
  have hunif : ∀ᶠ n in Filter.atTop, ∀ x ∈ Metric.closedBall z₀ r, dist (g x) (f n x) < δ / 2 :=
    Metric.tendstoUniformlyOn_iff.mp hUnifOn (δ / 2) (half_pos hδpos)
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  simp only [not_exists, not_and] at hcon
  obtain ⟨n, hPn, hbound⟩ := (hcon.and_eventually hunif).exists
  -- `f n` has no zero in the closed ball: in particular `f n z₀ ≠ 0`.
  have hz₀mem : z₀ ∈ Metric.closedBall z₀ r := Metric.mem_closedBall_self hr.le
  have hfnz₀ne : f n z₀ ≠ 0 := hPn z₀ (Metric.mem_closedBall.mp hz₀mem)
  have hfnz₀pos : 0 < ‖f n z₀‖ := norm_pos_iff.mpr hfnz₀ne
  have hfnz₀small : ‖f n z₀‖ < δ / 2 := by
    have := hbound z₀ hz₀mem
    rw [hg0z, dist_comm, dist_zero_right] at this
    simpa using this
  -- On the frontier circle, `f n` is bounded away from `0`.
  have hInv : DiffContOnCl ℂ (f n)⁻¹ (Metric.ball z₀ r) :=
    (hf n).diffContOnCl.inv fun x hx => hPn x (closure_ball_subset_closedBall hx)
  have hCbound : ∀ z ∈ frontier (Metric.ball z₀ r), ‖(f n)⁻¹ z‖ ≤ 2 / δ := by
    rw [frontier_ball z₀ hr.ne']
    intro z hz
    have hzball : z ∈ Metric.closedBall z₀ r := sphere_subset_closedBall hz
    have hlb : δ / 2 < ‖f n z‖ := by
      have hb := hbound z hzball
      have hgz : δ ≤ ‖g z‖ := hδlb z hz
      have := norm_sub_norm_le (g z) (f n z)
      rw [dist_eq_norm] at hb
      linarith
    have : (1 : ℝ) / ‖f n z‖ < 1 / (δ / 2) :=
      one_div_lt_one_div_of_lt (half_pos hδpos) hlb
    simpa [Pi.inv_apply, one_div] using le_of_lt this
  have hz₀clos : z₀ ∈ closure (Metric.ball z₀ r) := subset_closure (mem_ball_self hr)
  have hle : ‖(f n)⁻¹ z₀‖ ≤ 2 / δ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball) hInv hCbound hz₀clos
  have hgt : (2 : ℝ) / δ < ‖(f n)⁻¹ z₀‖ := by
    have : (1 : ℝ) / (δ / 2) < 1 / ‖f n z₀‖ :=
      one_div_lt_one_div_of_lt hfnz₀pos hfnz₀small
    simpa [Pi.inv_apply, one_div] using this
  linarith

/-! ## L4 — the quantifier assembly to `z₀.im = 0` -/

/-- **The assembly.** Given the eventually-real hypothesis on `f`'s zeros and locally uniform
convergence to a nonzero entire `g`, every real zero `z₀` of `g` has `z₀.im = 0`. -/
theorem im_eq_zero_of_limit {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hf : ∀ n, Differentiable ℂ (f n))
    (hg : Differentiable ℂ g) (hreal : ∀ᶠ n in Filter.atTop, ∀ z : ℂ, f n z = 0 → z.im = 0)
    (hF : TendstoLocallyUniformly f g Filter.atTop) (hg0 : g ≠ 0) {z₀ : ℂ} (hz₀ : g z₀ = 0) :
    z₀.im = 0 := by
  obtain ⟨r₀, hr₀, hnz⟩ := isolatedZero_radius hg hg0 hz₀
  by_contra him
  set ε : ℝ := |z₀.im| with hεdef
  have hεpos : 0 < ε := abs_pos.mpr him
  set r : ℝ := min (ε / 2) (r₀ / 2) with hrdef
  have hrpos : 0 < r := lt_min (half_pos hεpos) (half_pos hr₀)
  have hrr₀ : r < r₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀)
  have hrltε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hεpos)
  have hev := zero_in_closedBall_eventually hf hg hF hrpos hrr₀ hz₀ hnz
  obtain ⟨n, ⟨w, hwmem, hwzero⟩, hwreal⟩ := (hev.and hreal).exists
  have hwim : w.im = 0 := hwreal w hwzero
  have habs : ε ≤ dist z₀ w := by
    have hle := Complex.abs_im_le_norm (z₀ - w)
    rw [Complex.sub_im, hwim, sub_zero, ← dist_eq_norm] at hle
    simpa [hεdef] using hle
  have : ε ≤ r := habs.trans (by rw [dist_comm]; exact hwmem)
  linarith

/-! ## L5 — the named target -/

/-- **The named formalization target, discharged.** Literally `ConnesChainA.HurwitzOnLine`, not
restated: entire functions with eventually-real zeros, converging locally uniformly to a nonzero
limit, give a limit with real zeros. -/
theorem hurwitzOnLine_holds : RiemannHypothesis.ConnesChainA.HurwitzOnLine :=
  fun _f _g hf hg hreal hF hg0 _z hz => im_eq_zero_of_limit hf hg hreal hF hg0 hz

end RiemannHypothesis.HurwitzZeros

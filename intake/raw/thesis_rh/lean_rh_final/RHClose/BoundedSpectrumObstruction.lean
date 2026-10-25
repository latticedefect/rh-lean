/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.SpectralDoor

/-!
# `RHClose.BoundedSpectrumObstruction` — no spectral door can have bounded spectra

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**Shown search** (all four corpora, mathematical names): `Hurwitz` (non-zeta) — only
`RiemannHypothesis/HurwitzZeros.lean`, which proves the zeros-of-limits theorem and whose own
header records the confirmed absence of Rouché / the argument principle / minimum modulus from
every corpus; `Hadamard` — `RiemannHypothesis/Hadamard.lean` (the ξ product, genus 1);
`infinite` / `Infinite` — `RiemannHypothesis/RealZeros.lean`, `Saturation.lean`,
`RHClose/ThetaZerosLattice.lean`, none about unbounded zero sets; `unbounded` —
`MirrorLimit.lean`, `ArchKernel.lean`, `TowerLimitClosed.lean`, all about growth of other
objects. **No obstruction of this shape exists in any corpus.** Built here. It stands on
`RiemannHypothesis/LeeYangBridge.lean`'s `Xi_line` and `Xi_line_at_I_div_two`, and on Mathlib's
splitting of polynomials over `ℂ`. It needs NO zero of `ζ` and no zero-counting.

## What this says

Every door in `RHClose` (`LeeYangDoor`, `SpectralDoor`, `LaguerrePolya`, `DeBruijnNewman`,
`HankelTower`) has the same open half: a family of real-rooted approximants converging locally
uniformly to `Ξ`. This file proves a **necessary condition on any such family**: its zero sets
cannot be uniformly bounded. Equivalently, in the matrix doors, the approximating matrices cannot
have uniformly bounded spectra.

The mechanism is a two-point comparison, and it uses only the value `Ξ_line(i/2) = ½`:

* every root `r` is real with `|r| ≤ M`, so at the **near** point `w = i/2` each factor is small,
  `‖w − r‖ ≤ |r| + ½ ≤ M + ½`, giving `‖p_N(w)‖ ≤ (M + ½)^N`;
* at the **far** point `z = 3M + 1` each factor is large, `‖z − r‖ ≥ z − M = 2(M + ½)`, giving
  `‖p_N(z)‖ ≥ (2(M + ½))^N`;
* hence `‖c_N p_N(z)‖ ≥ 2^N ‖c_N p_N(w)‖` — the normalisation `c_N` cancels, which is why no
  choice of scaling can rescue the family.

Convergence at `w` pins `‖c_N p_N(w)‖` near `½`, so the left side is forced to `∞`, while
convergence at `z` keeps it bounded. Contradiction.

## What it rules out, and what it demands

It rules out a proposed sequence only after a common bound on its real roots has been proved.
Fixed matrix entries or construction from a fixed finite measure do not imply this hypothesis.
For example, the all-ones moment matrix of a point mass at `1` has eigenvalue `N` in dimension `N`.
For the actual Pólya moment tower, `RHClose/HankelGrowth.lean` proves that its eigenvalues are
unbounded above. The earlier application of this obstruction to that tower is retracted.

The theorem therefore supplies a necessary test for the spectral door, not a blanket rejection
of moment matrices. It gives no root-growth rate. A quoted rate such as `2πN / log N` additionally
assumes the approximant roots track the first `N` zeros of `Ξ`, which is not established here.

-/

namespace RHClose.BoundedSpectrumObstruction

open Polynomial Filter Complex

noncomputable section

/-! ## 1. Multiset product bounds -/

/-- If every element of a multiset of complex numbers has modulus at least `a ≥ 0`, the modulus of
the product is at least `a ^ card`. -/
theorem pow_card_le_norm_prod {a : ℝ} (ha : 0 ≤ a) :
    ∀ s : Multiset ℂ, (∀ r ∈ s, a ≤ ‖r‖) → a ^ Multiset.card s ≤ ‖s.prod‖ := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons x t ih =>
      intro h
      rw [Multiset.prod_cons, Multiset.card_cons, pow_succ, norm_mul]
      have hx : a ≤ ‖x‖ := h x (Multiset.mem_cons_self x t)
      have ht : a ^ Multiset.card t ≤ ‖t.prod‖ :=
        ih fun r hr => h r (Multiset.mem_cons_of_mem hr)
      calc a ^ Multiset.card t * a ≤ ‖t.prod‖ * ‖x‖ :=
            mul_le_mul ht hx ha (le_trans (pow_nonneg ha _) ht)
        _ = ‖x‖ * ‖t.prod‖ := mul_comm _ _

/-- If every element of a multiset of complex numbers has modulus at most `b`, the modulus of the
product is at most `b ^ card`. -/
theorem norm_prod_le_pow_card {b : ℝ} (hb : 0 ≤ b) :
    ∀ s : Multiset ℂ, (∀ r ∈ s, ‖r‖ ≤ b) → ‖s.prod‖ ≤ b ^ Multiset.card s := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons x t ih =>
      intro h
      rw [Multiset.prod_cons, Multiset.card_cons, pow_succ, norm_mul]
      have hx : ‖x‖ ≤ b := h x (Multiset.mem_cons_self x t)
      have ht : ‖t.prod‖ ≤ b ^ Multiset.card t :=
        ih fun r hr => h r (Multiset.mem_cons_of_mem hr)
      calc ‖x‖ * ‖t.prod‖ ≤ b * b ^ Multiset.card t :=
            mul_le_mul hx ht (norm_nonneg _) hb
        _ = b ^ Multiset.card t * b := mul_comm _ _

/-! ## 2. Evaluating a split monic polynomial as a product over its roots -/

/-- A monic complex polynomial evaluates as the product of `z − r` over its root multiset. -/
theorem eval_eq_prod_roots {p : Polynomial ℂ} (hp : p.Monic) (z : ℂ) :
    p.eval z = (p.roots.map fun r => z - r).prod := by
  have h := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
  calc p.eval z = ((p.roots.map fun a => X - C a).prod).eval z := by rw [← h]
    _ = (p.roots.map fun r => z - r).prod := by
        rw [eval_multiset_prod, Multiset.map_map]; simp

/-- For a monic complex polynomial, the number of roots with multiplicity is the degree. -/
theorem card_roots_eq_natDegree (p : Polynomial ℂ) :
    Multiset.card p.roots = p.natDegree :=
  splits_iff_card_roots.mp (IsAlgClosed.splits p)

/-! ## 3. The obstruction -/

/-- **The bounded-spectrum obstruction.** A family of monic complex polynomials of degree `N`,
all of whose roots are real and bounded in modulus by a single `M`, cannot converge locally
uniformly to `Ξ` on the critical line after ANY rescaling `c N`.

The `c N` cancels in the two-point ratio, so this is not a normalisation defect: it is a statement
that the zeros of the approximants must escape to infinity. -/
theorem not_tendstoLocallyUniformly_of_bounded_roots
    (p : ℕ → Polynomial ℂ) (c : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hmonic : ∀ N, (p N).Monic) (hdeg : ∀ N, (p N).natDegree = N)
    (hreal : ∀ N, ∀ r ∈ (p N).roots, r.im = 0)
    (hbdd : ∀ N, ∀ r ∈ (p N).roots, ‖r‖ ≤ M) :
    ¬ TendstoLocallyUniformly (fun N z => c N * (p N).eval z)
        RiemannHypothesis.LeeYangBridge.Xi_line atTop := by
  intro hconv
  set b : ℝ := M + 1 / 2 with hbdef
  have hbpos : 0 < b := by positivity
  set w : ℂ := Complex.I / 2 with hwdef
  set z : ℂ := ((3 * M + 1 : ℝ) : ℂ) with hzdef
  -- near point: every factor is at most `b`
  have hnear : ∀ N, ‖(p N).eval w‖ ≤ b ^ N := by
    intro N
    rw [eval_eq_prod_roots (hmonic N)]
    have := norm_prod_le_pow_card hbpos.le ((p N).roots.map fun r => w - r) ?_
    · rwa [Multiset.card_map, card_roots_eq_natDegree (p N), hdeg N] at this
    · intro y hy
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
      have h1 : ‖w - r‖ ≤ |(w - r).re| + |(w - r).im| := Complex.norm_le_abs_re_add_abs_im _
      have hre : (w - r).re = -r.re := by simp [hwdef]
      have him : (w - r).im = 1 / 2 - r.im := by simp [hwdef]
      rw [hre, him, hreal N r hr, sub_zero] at h1
      have h2 : |r.re| ≤ M := le_trans (Complex.abs_re_le_norm r) (hbdd N r hr)
      calc ‖w - r‖ ≤ |(-r.re : ℝ)| + |(1 / 2 : ℝ)| := h1
        _ = |r.re| + 1 / 2 := by rw [abs_neg]; norm_num
        _ ≤ M + 1 / 2 := by linarith
  -- far point: every factor is at least `2b`
  have hfar : ∀ N, (2 * b) ^ N ≤ ‖(p N).eval z‖ := by
    intro N
    rw [eval_eq_prod_roots (hmonic N)]
    have := pow_card_le_norm_prod (by positivity : (0:ℝ) ≤ 2 * b)
      ((p N).roots.map fun r => z - r) ?_
    · rwa [Multiset.card_map, card_roots_eq_natDegree (p N), hdeg N] at this
    · intro y hy
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
      have h2 : |r.re| ≤ M := le_trans (Complex.abs_re_le_norm r) (hbdd N r hr)
      have h1 : |(z - r).re| ≤ ‖z - r‖ := Complex.abs_re_le_norm _
      have hre : (z - r).re = (3 * M + 1) - r.re := by simp [hzdef]
      have : 2 * b ≤ (3 * M + 1) - r.re := by
        rw [hbdef]; cases abs_le.mp h2; linarith
      calc 2 * b ≤ (3 * M + 1) - r.re := this
        _ ≤ |(3 * M + 1) - r.re| := le_abs_self _
        _ = |(z - r).re| := by rw [hre]
        _ ≤ ‖z - r‖ := h1
  -- the ratio bound: `c N` cancels
  have hratio : ∀ N, 2 ^ N * ‖c N * (p N).eval w‖ ≤ ‖c N * (p N).eval z‖ := by
    intro N
    rw [norm_mul, norm_mul, ← mul_assoc, mul_comm ((2:ℝ) ^ N) ‖c N‖, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc (2:ℝ) ^ N * ‖(p N).eval w‖ ≤ 2 ^ N * b ^ N :=
          mul_le_mul_of_nonneg_left (hnear N) (by positivity)
      _ = (2 * b) ^ N := (mul_pow 2 b N).symm
      _ ≤ ‖(p N).eval z‖ := hfar N
  -- convergence at the two points
  have hconvOn := tendstoLocallyUniformlyOn_univ.mpr hconv
  have hw := hconvOn.tendsto_at (Set.mem_univ w)
  have hz := hconvOn.tendsto_at (Set.mem_univ z)
  rw [RiemannHypothesis.LeeYangBridge.Xi_line_at_I_div_two] at hw
  -- eventually `‖c N * p N w‖ > 1/4`
  have hwev : ∀ᶠ N in atTop, (1 / 4 : ℝ) < ‖c N * (p N).eval w‖ := by
    have : Tendsto (fun N => ‖c N * (p N).eval w‖) atTop (nhds ‖(1 / 2 : ℂ)‖) := hw.norm
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf] at this
    exact this.eventually (eventually_gt_nhds (by norm_num))
  -- eventually `‖c N * p N z‖ < ‖Ξ z‖ + 1`
  have hzev : ∀ᶠ N in atTop,
      ‖c N * (p N).eval z‖ < ‖RiemannHypothesis.LeeYangBridge.Xi_line z‖ + 1 := by
    have : Tendsto (fun N => ‖c N * (p N).eval z‖) atTop
        (nhds ‖RiemannHypothesis.LeeYangBridge.Xi_line z‖) := hz.norm
    exact this.eventually (eventually_lt_nhds (by linarith))
  -- `2^N / 4` eventually exceeds any constant
  have hpow : ∀ᶠ N in atTop,
      ‖RiemannHypothesis.LeeYangBridge.Xi_line z‖ + 1 < (2:ℝ) ^ N * (1 / 4) := by
    have h2 : Tendsto (fun N : ℕ => (2:ℝ) ^ N * (1 / 4)) atTop atTop :=
      Filter.Tendsto.atTop_mul_const (by norm_num)
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    exact h2.eventually_gt_atTop _
  obtain ⟨N, h1, h2, h3⟩ := (hwev.and (hzev.and hpow)).exists
  have hpos : (0:ℝ) < 2 ^ N := pow_pos (by norm_num) N
  have hr := hratio N
  have hstep : (2:ℝ) ^ N * (1 / 4) < 2 ^ N * ‖c N * (p N).eval w‖ :=
    mul_lt_mul_of_pos_left h1 hpos
  linarith

/-! ## 4. The matrix form: the door's hypothesis cannot be met with bounded spectra -/

/-- **No Hermitian door with bounded spectra.** If the approximating matrices are Hermitian and
their eigenvalues are bounded by a single `M`, the door's convergence hypothesis is false. -/
theorem not_hermitian_door_of_bounded_spectrum
    (A : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ) (hA : ∀ N, (A N).IsHermitian)
    (M : ℝ) (hM : 0 ≤ M) (c : ℕ → ℂ)
    (hbdd : ∀ N, ∀ r ∈ ((A N).charpoly.map (algebraMap ℝ ℂ)).roots, ‖r‖ ≤ M) :
    ¬ TendstoLocallyUniformly
        (fun N z => c N * ((A N).charpoly.map (algebraMap ℝ ℂ)).eval z)
        RiemannHypothesis.LeeYangBridge.Xi_line atTop := by
  refine not_tendstoLocallyUniformly_of_bounded_roots _ c M hM ?_ ?_ ?_ hbdd
  · intro N; exact ((A N).charpoly_monic).map _
  · intro N
    rw [((A N).charpoly_monic).natDegree_map, Matrix.charpoly_natDegree_eq_dim]
    simp
  · intro N r hr
    exact SpectralDoor.charpoly_roots_real_of_isHermitian (hA N) r
      ((Polynomial.mem_roots
        (((A N).charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero)).mp hr)

end

end RHClose.BoundedSpectrumObstruction

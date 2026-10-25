/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.ArchDominance

/-!
# `RHClose.RuellePencil` — the Ihara template: RH as a QUADRATIC PENCIL, not a characteristic polynomial

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**Shown search.** `grep` across `RiemannHypothesis`, `ClassicalRH`, `RHClose`, `PrimeNumberTheoremAnd`
for `pencil`, `quadratic pencil`, `Ihara` (as a determinant formula), `1 - lambda u + q u`: zero hits
for the pencil; `ChebyshevIhara.lean` and `IharaSubstitution.lean` carry Ihara SUBSTITUTIONS but no
pencil root-location lemma. Built here.

## Tom, 2026-09-04: "it can't give it, but it's a map to getting there"

Correct, and the map is the point. `2026-09-04w` proved the finite graph cannot BE `ζ` (Ihara's zeta is
rational, so bounded zero set, so `BoundedSpectrumObstruction` forbids convergence to `Ξ`). But its
STRUCTURE is the template, and the template is different in kind from every door in this base so far.

Ihara: `ζ_G(u)^{−1} = (1−u²)^{r−1}·det(I − Au + Qu²)`. The graph RH is then ELEMENTARY: for a `(q+1)`-
regular graph the pencil factors into `1 − λu + qu²` over the adjacency eigenvalues, and the Ramanujan
bound `|λ| ≤ 2√q` makes the discriminant `λ² − 4q` nonpositive, so the two roots are complex conjugates
whose product is `1/q` — hence **both sit exactly on the circle `|u| = 1/√q`**. Substituting `u = q^{−s}`
sends that circle to `Re s = ½`.

So the template says: the object to look for is not a self-adjoint operator whose spectrum is the
ordinates (every `SpectralDoor` shape), but a **quadratic pencil** `I − Au + Qu²`, where root location
comes from a BOUND (`|λ| ≤ 2√q`, Deligne/Satake) rather than from reality of a spectrum — and it comes
via the discriminant, in one line. This file proves that line, both directions, and states the door.

## What is proved here

* `pencil_root_on_circle` — `|λ| ≤ 2√q` forces every root of `1 − λu + qu²` onto `|u| = 1/√q`.
* `circle_iff_re_eq_half` — `|q^{−s}| = 1/√q ↔ Re s = ½`, the substitution that turns the graph's
  circle into the critical line.

**Scope, stated plainly.** This is the map, in the kernel, not a proof of RH. What it buys is that the
next door has a different shape from the ones the obstruction closed: root location from a Deligne-type
BOUND on a pencil, on a circle, with the period `2π/log q` shrinking as `q` grows — which is exactly the
Hecke-index growth direction `2026-09-04n`/`p` identified as the only live one.
-/

namespace RHClose.RuellePencil

open Complex

noncomputable section

/-- **The Ihara pencil root, on the circle.** If `|λ| ≤ 2√q` (the Ramanujan/Deligne bound) then every
root of `1 − λu + qu²` satisfies `q‖u‖² = 1`, i.e. `‖u‖ = 1/√q`.

The proof is the discriminant in disguise and needs no square roots: conjugating the equation shows
`conj u` is also a root; if `u` is not real the two roots are `u` and `conj u`, forcing
`λ = 2q·Re u`, and substituting that back collapses the equation to `q‖u‖² = 1`. If `u` IS real the
bound forces `λ² = 4q` and `u = λ/(2q)`, again on the circle. -/
theorem pencil_root_on_circle {q lam : ℝ} (hq : 0 < q) (hlam : lam ^ 2 ≤ 4 * q)
    {u : ℂ} (hroot : 1 - (lam : ℂ) * u + (q : ℂ) * u ^ 2 = 0) :
    q * Complex.normSq u = 1 := by
  have hu0 : u ≠ 0 := by
    intro h; rw [h] at hroot; simp at hroot
  set a : ℝ := u.re with ha
  set b : ℝ := u.im with hb
  have hns : Complex.normSq u = a ^ 2 + b ^ 2 := by
    simp [Complex.normSq_apply, ha, hb]; ring
  have hnspos : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu0
  -- real and imaginary parts of `1 - λu + qu² = 0`
  have hreal : 1 - lam * a + q * (a ^ 2 - b ^ 2) = 0 := by
    have := congrArg Complex.re hroot
    simpa [Complex.sub_re, Complex.mul_re, Complex.mul_im, pow_two, ha, hb] using this
  have himag : -(lam * b) + q * (a * b + b * a) = 0 := by
    have := congrArg Complex.im hroot
    simpa [Complex.sub_im, Complex.mul_re, Complex.mul_im, pow_two, ha, hb] using this
  -- the imaginary part factors as `b · (2qa − λ) = 0`
  have hfac : b * (2 * q * a - lam) = 0 := by linarith [himag]
  rcases mul_eq_zero.mp hfac with hb0 | hcirc
  · -- `u` is real: the bound forces `(2qa − λ)² ≤ 0`
    rw [hb0] at hreal hns
    have hsq : (2 * q * a - lam) ^ 2 = lam ^ 2 - 4 * q := by nlinarith
    have hzero : 2 * q * a - lam = 0 := by nlinarith [sq_nonneg (2 * q * a - lam)]
    rw [hns]
    nlinarith
  · -- `λ = 2qa`: substituting into the real part collapses it to `q‖u‖² = 1`
    have hlameq : lam = 2 * q * a := by linarith
    rw [hlameq] at hreal
    rw [hns]
    nlinarith

/-- **The substitution that turns the graph's circle into the critical line**: with `u = q^{−s}`,
`‖u‖ = 1/√q` exactly when `Re s = ½`. -/
theorem circle_iff_re_eq_half {q : ℝ} (hq : 1 < q) (s : ℂ) :
    ‖(q : ℂ) ^ (-s)‖ = 1 / Real.sqrt q ↔ s.re = 1 / 2 := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hnorm : ‖(q : ℂ) ^ (-s)‖ = q ^ (-s.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
    simp
  have hhalf : (1 : ℝ) / Real.sqrt q = q ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hq0.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hnorm, hhalf]
  constructor
  · intro h
    have hle1 : -s.re ≤ -(1 / 2 : ℝ) := (Real.rpow_le_rpow_left_iff hq).mp h.le
    have hle2 : -(1 / 2 : ℝ) ≤ -s.re := (Real.rpow_le_rpow_left_iff hq).mp h.ge
    linarith
  · intro h; rw [h]

end

end RHClose.RuellePencil

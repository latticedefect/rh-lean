/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.LevyFloor

/-!
# `RHClose.ArchDominance` — RH with every growing term removed

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

This file is composition only: `WeilForm.weilForm` (definition), `LevyEnergy.arch_eq_levy` (★),
`TheSwing.stability_iff_rh`. No new analysis.

## Why this form

`GroundState.weilForm_eq_ground_state` writes `W_x = 2M₀² + E + C_x − κ(x)‖g‖²` with
`κ(x) = 2S_x − k(0)`. That form carries `S_x = Σ_{n≤x} Λ(n)n^{−½} ~ 2√x`, growing without bound, on
BOTH sides — it appears in `C_x` and again in `κ`, and it cancels identically. Substituting (★),
`arch = k(0)‖g‖² + E(g)`, into the definition of `weilForm` removes it once and for all:

> **`weilForm x g = 2M₀(g)² + E(g) + k(0)‖g‖² − 2·primeComb x g`**

Every term on the right is a fixed functional of the window except `primeComb`, and `k(0)` is the
single constant `ψ(¼) − log π = −5.3721834…`. There is no `√x`. The growth that made the ground-state
coordinates look hopeless — `κ(x) ≈ 4√x` against a `4/√x` floor (`2026-09-04t`) — was an artifact of
writing the same divergent sum on both sides.

## The target, stated with nothing extraneous

RH is exactly: for every window, the archimedean side dominates the prime side,

> `2·Σ_{n≤x} Λ(n) n^{−½} A_g(log n)  ≤  2M₀(g)² + E(g) + k(0)‖g‖²`

i.e. pole square plus Lévy jump energy must beat the prime comb PLUS `5.3721834…·‖g‖²`. Both sides are
`O(‖g‖²)` with no width growth, and by `FlankStep.primeComb_eq_of_isWindow_le` the truncation at `x` is
immaterial for a fixed window — the extra teeth of a wider level see nothing. So this is a single
inequality on compactly supported windows, with no tower, no ladder and no limit.

**This is a reformulation, not a proof.** Its value is that it is the first statement of the joint in
this tree with no divergent quantity in it, and `2026-09-04u`'s `comb_discarding_cap` says any future
bound must keep the `primeComb` term rather than discard it — here it is the only term left to fight.
-/

namespace RHClose.ArchDominance

open RiemannHypothesis RiemannHypothesis.LevyEnergy

noncomputable section

/-- **The Weil form with the divergent comb mass removed.** Immediate from the definition of
`weilForm` and the identity (★) `arch_eq_levy`. -/
theorem weilForm_eq_levy_form {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g
      = 2 * poleMoment g ^ 2 + levyEnergy g + archKernel 0 * (∫ w, g w ^ 2)
        - 2 * primeComb x g := by
  unfold weilForm
  rw [arch_eq_levy x hx g hg]
  ring

/-- **The archimedean side dominates the prime side** — the joint, with no growing term. -/
def ArchDominatesComb : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
    2 * primeComb x g
      ≤ 2 * poleMoment g ^ 2 + levyEnergy g + archKernel 0 * (∫ w, g w ^ 2)

/-- **RH is exactly archimedean dominance.** No tower, no ladder, no limit, no `√x`. -/
theorem rh_iff_archDominatesComb :
    ArchDominatesComb ↔ RiemannHypothesis.RiemannHypothesis := by
  rw [← TheSwing.stability_iff_rh]
  constructor
  · intro h x hx g hg
    rw [weilForm_eq_levy_form hx hg]
    have := h x hx g hg
    linarith
  · intro h x hx g hg
    have := h x hx g hg
    rw [weilForm_eq_levy_form hx hg] at this
    linarith

/-- The same statement in ground-state coordinates, recording that the two forms agree and that the
`2S_x` really does cancel: `energy x g − κ(x)‖g‖²` and
`2M₀² + E + k(0)‖g‖² − 2·primeComb x g` are the same number. -/
theorem groundState_eq_levy_form {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    GroundState.energy x g - GroundState.kappa x * (∫ w, g w ^ 2)
      = 2 * poleMoment g ^ 2 + levyEnergy g + archKernel 0 * (∫ w, g w ^ 2)
        - 2 * primeComb x g := by
  rw [← GroundState.weilForm_eq_energy_sub hx hg, weilForm_eq_levy_form hx hg]

end

end RHClose.ArchDominance

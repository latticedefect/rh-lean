-- VENDORED from intake/raw/plans_2026-11-01/thesis_xi/Reflection.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/Reflection.lean @ new-physics d2df593fa; namespaces renamed): the module laid out at Gate A as Plans.Nov01.Reflection, minus the
-- declarations frozen in ['Def_RH_Thesis_Reflection'], namespaces {'RiemannHypothesis': 'RH.Thesis', 'RHClose': 'RH.Thesis'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit24. Do not edit; regenerate.
import Vendor.Nov01.Xi
import Vendor.Nov01.XiConj
import Definitions.Def_RH_Thesis_Reflection
import Definitions.Def_RH_Thesis_Xi

/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/

/-!
# RH.Thesis.Reflection — RH as a FIXED-POINT statement: the reflection has no free orbits

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**This file stands on:** `RiemannHypothesis/Zeros.lean` (`IsNontrivialZero`, `RiemannHypothesis`),
`RiemannHypothesis/Xi.lean` (`Xi.xi`, `Xi.xi_zero_iff_vendored`), `RiemannHypothesis/XiConj.lean` line 129
(`Xi.xi_conj_vendored : xi (conj s) = conj (xi s)`), Mathlib `completedRiemannZeta₀_one_sub` (the
functional equation, unwrapped exactly as `RHClose/TypedDoorUnsatisfiable.lean` does it).
Searched the three corpora for a fixed-point/orbit formulation of RH (`reflect`, `involut`,
`fixed point`, `orbit`, `1 - conj`): no such statement anywhere — confirmed absence.

## What this is (Tom, 2026-09-04: the Ch8 header, "color is the STABILIZER of `[111]`")

Chapter 8 reads every structure of the framework as *what survives when one direction is fixed*:
colour is `Stab_{G₂}([111])`, the photon is the mode fixed by the `ℤ₃` colour rotation, the
Atkin–Lehner mirror splits the crystal into fixed and swapped. RH has exactly that shape and it
is worth having in the kernel in that form:

* `reflect s = 1 - conj s` is the reflection of `ℂ` in the critical line. It is an involution
  (`reflect_involutive_vendored`) whose fixed set is exactly `Re s = ½` (`reflect_fixed_iff_vendored`).
* The nontrivial zero set is INVARIANT under it (`isNontrivialZero_reflect_vendored`) — this is
  unconditional, and it is the conjugation symmetry and the functional equation composed.
* **RH is exactly the statement that this involution acts with no free orbits on the zero set**
  (`rh_iff_reflect_fixed_vendored`): every zero is a fixed point rather than half of a mirror pair.

So RH is not an inequality about the location of zeros; it is a statement that a proved
involution on a discrete set is pointwise trivial. Bounds cannot see orbit structure — which is
the structural reason (ledger rr, ddd, 2026-09-04a) every route that concludes with slack ends
one step short, and why the identity-protected channel (Ch8 §8.1.4b: the photon exact under 160
perturbations, the Ramanujan band broken in 156) is the side to work from.

**This is a reformulation, not a close.** It changes the shape of the target; it proves nothing
new about where the zeros are.
-/

namespace RH.Thesis.Reflection

open Complex
open scoped ComplexConjugate




theorem reflect_involutive_vendored (s : ℂ) : reflect (reflect s) = s := by
  unfold reflect
  simp only [map_sub, map_one, Complex.conj_conj]
  ring

/-- The fixed set of the reflection is exactly the critical line. -/
theorem reflect_fixed_iff_vendored (s : ℂ) : reflect s = s ↔ s.re = 1 / 2 := by
  unfold reflect
  constructor
  · intro h
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at this
    linarith
  · intro h
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
    · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im]; ring

/-- The functional equation of `ξ`, unwrapped from Mathlib's `completedRiemannZeta₀_one_sub`
(the same derivation as `RHClose/TypedDoorUnsatisfiable.lean`'s). -/
theorem xi_one_sub_vendored (s : ℂ) : RH.Thesis.Xi.xi (1 - s) = RH.Thesis.Xi.xi s := by
  unfold RH.Thesis.Xi.xi
  rw [completedRiemannZeta₀_one_sub]
  ring

/-- **The zero set is invariant under the reflection** — unconditional: the conjugation symmetry
of `ξ` (`Xi.xi_conj_vendored`) composed with the functional equation (`xi_one_sub_vendored`). -/
theorem isNontrivialZero_reflect_vendored {s : ℂ} (hs : RH.Thesis.IsNontrivialZero s) :
    RH.Thesis.IsNontrivialZero (reflect s) := by
  have hxi : RH.Thesis.Xi.xi s = 0 := (RH.Thesis.Xi.xi_zero_iff_vendored s).mpr hs
  have hxr : RH.Thesis.Xi.xi (reflect s) = 0 := by
    unfold reflect
    have hconj := RH.Thesis.Xi.xi_conj_vendored (1 - s)
    have h1 : conj (1 - s) = 1 - conj s := by simp only [map_sub, map_one]
    rw [h1] at hconj
    rw [hconj, xi_one_sub_vendored, hxi, map_zero]
  refine (RH.Thesis.Xi.xi_zero_iff_vendored (reflect s)).mp hxr

/-- **RH is a fixed-point statement.** The Riemann Hypothesis holds if and only if the
reflection `s ↦ 1 - conj s` — a proved involution of the nontrivial zero set — has no free
orbits there: every zero is fixed, none is half of a mirror pair. -/
theorem rh_iff_reflect_fixed_vendored :
    RH.Thesis.RiemannHypothesis ↔
      ∀ s : ℂ, RH.Thesis.IsNontrivialZero s → reflect s = s := by
  constructor
  · intro h s hs
    exact (reflect_fixed_iff_vendored s).mpr (h s hs)
  · intro h s hs
    exact (reflect_fixed_iff_vendored s).mp (h s hs)

end RH.Thesis.Reflection

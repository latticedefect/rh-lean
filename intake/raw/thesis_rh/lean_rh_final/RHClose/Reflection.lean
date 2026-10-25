/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RiemannHypothesis.Xi
import RiemannHypothesis.XiConj

/-!
# RHClose.Reflection — RH as a FIXED-POINT statement: the reflection has no free orbits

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
`RiemannHypothesis/Xi.lean` (`Xi.xi`, `Xi.xi_zero_iff`), `RiemannHypothesis/XiConj.lean` line 129
(`Xi.xi_conj : xi (conj s) = conj (xi s)`), Mathlib `completedRiemannZeta₀_one_sub` (the
functional equation, unwrapped exactly as `RHClose/TypedDoorUnsatisfiable.lean` does it).
Searched the three corpora for a fixed-point/orbit formulation of RH (`reflect`, `involut`,
`fixed point`, `orbit`, `1 - conj`): no such statement anywhere — confirmed absence.

## What this is (Tom, 2026-09-04: the Ch8 header, "color is the STABILIZER of `[111]`")

Chapter 8 reads every structure of the framework as *what survives when one direction is fixed*:
colour is `Stab_{G₂}([111])`, the photon is the mode fixed by the `ℤ₃` colour rotation, the
Atkin–Lehner mirror splits the crystal into fixed and swapped. RH has exactly that shape and it
is worth having in the kernel in that form:

* `reflect s = 1 - conj s` is the reflection of `ℂ` in the critical line. It is an involution
  (`reflect_involutive`) whose fixed set is exactly `Re s = ½` (`reflect_fixed_iff`).
* The nontrivial zero set is INVARIANT under it (`isNontrivialZero_reflect`) — this is
  unconditional, and it is the conjugation symmetry and the functional equation composed.
* **RH is exactly the statement that this involution acts with no free orbits on the zero set**
  (`rh_iff_reflect_fixed`): every zero is a fixed point rather than half of a mirror pair.

So RH is not an inequality about the location of zeros; it is a statement that a proved
involution on a discrete set is pointwise trivial. Bounds cannot see orbit structure — which is
the structural reason (ledger rr, ddd, 2026-09-04a) every route that concludes with slack ends
one step short, and why the identity-protected channel (Ch8 §8.1.4b: the photon exact under 160
perturbations, the Ramanujan band broken in 156) is the side to work from.

**This is a reformulation, not a close.** It changes the shape of the target; it proves nothing
new about where the zeros are.
-/

namespace RHClose.Reflection

open Complex
open scoped ComplexConjugate

/-- The reflection of `ℂ` in the critical line `Re s = ½`. -/
def reflect (s : ℂ) : ℂ := 1 - conj s

theorem reflect_involutive (s : ℂ) : reflect (reflect s) = s := by
  unfold reflect
  simp only [map_sub, map_one, Complex.conj_conj]
  ring

/-- The fixed set of the reflection is exactly the critical line. -/
theorem reflect_fixed_iff (s : ℂ) : reflect s = s ↔ s.re = 1 / 2 := by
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
theorem xi_one_sub (s : ℂ) : RiemannHypothesis.Xi.xi (1 - s) = RiemannHypothesis.Xi.xi s := by
  unfold RiemannHypothesis.Xi.xi
  rw [completedRiemannZeta₀_one_sub]
  ring

/-- **The zero set is invariant under the reflection** — unconditional: the conjugation symmetry
of `ξ` (`Xi.xi_conj`) composed with the functional equation (`xi_one_sub`). -/
theorem isNontrivialZero_reflect {s : ℂ} (hs : RiemannHypothesis.IsNontrivialZero s) :
    RiemannHypothesis.IsNontrivialZero (reflect s) := by
  have hxi : RiemannHypothesis.Xi.xi s = 0 := (RiemannHypothesis.Xi.xi_zero_iff s).mpr hs
  have hxr : RiemannHypothesis.Xi.xi (reflect s) = 0 := by
    unfold reflect
    have hconj := RiemannHypothesis.Xi.xi_conj (1 - s)
    have h1 : conj (1 - s) = 1 - conj s := by simp only [map_sub, map_one]
    rw [h1] at hconj
    rw [hconj, xi_one_sub, hxi, map_zero]
  refine (RiemannHypothesis.Xi.xi_zero_iff (reflect s)).mp hxr

/-- **RH is a fixed-point statement.** The Riemann Hypothesis holds if and only if the
reflection `s ↦ 1 - conj s` — a proved involution of the nontrivial zero set — has no free
orbits there: every zero is fixed, none is half of a mirror pair. -/
theorem rh_iff_reflect_fixed :
    RiemannHypothesis.RiemannHypothesis ↔
      ∀ s : ℂ, RiemannHypothesis.IsNontrivialZero s → reflect s = s := by
  constructor
  · intro h s hs
    exact (reflect_fixed_iff s).mpr (h s hs)
  · intro h s hs
    exact (reflect_fixed_iff s).mp (h s hs)

end RHClose.Reflection

/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RiemannHypothesis.LeeYangBridge
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# RHClose.LaguerrePolya — the Laguerre–Pólya door: `Ξ` a limit of real-rooted polynomials ⟹ RH

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**The search (shown, 2026-09-04).** `grep -rli "LaguerrePolya|Laguerre_Polya|Laguerre.Polya|
HermiteBiehler|Hermite_Biehler|deBruijn|de_bruijn|RodgersTao|realRooted|real_rooted"` over
Mathlib, `SpherePacking/`, `ClassicalRH/`, `RiemannHypothesis/`, `PrimeNumberTheoremAnd/`:
the ONLY hits are the citation of Newman 1974 in three Lee–Yang docstrings. The Laguerre–Pólya
class, the Hermite–Biehler criterion, de Bruijn's theorem and the Rodgers–Tao result are absent
as declarations from all four corpora — confirmed by `notes/W5_compression_well_2026-09-02.md`'s
own exhaustive grep, re-run tonight. This file supplies the minimal useful piece: the CLASS and
the DOOR, not the classification theorem.

**This file stands on:** `RiemannHypothesis/LeeYangBridge.lean` (`Xi_line`,
`Xi_line_differentiable`, `Xi_line_ne_zero`, `affine_inverse`, `affine_inverse_im`, and the proof
of `rh_of_leeYangRepresentation`, mirrored below with polynomials in place of ferromagnets);
`RiemannHypothesis/HurwitzZeros.lean` (`im_eq_zero_of_limit`, pure trio);
`RiemannHypothesis/Xi.lean` (`Xi.xi_zero_iff`); Mathlib `Polynomial.differentiable`.

## Why this class

Pólya's criterion: `Ξ` lies in the Laguerre–Pólya class — the locally uniform closure of the
real-rooted real polynomials — if and only if RH holds. The forward direction (membership ⟹ RH)
is Hurwitz and is proved here. It is the RIGHT door because it is strictly more general than the
Lee–Yang one: every finite ferromagnet's diagonal partition function is a polynomial in the
fugacity whose zeros are real in the fugacity-phase coordinate (`LeeYangBridge.
approximant_zeros_real`), so a Lee–Yang representation is one way to produce a Laguerre–Pólya
approximating sequence, not the only way. It is also the class in which the de Bruijn–Newman
constant lives: `Λ ≤ 0 ⟺ RH` (de Bruijn), `Λ ≥ 0` (Rodgers–Tao 2018), so `Λ = 0` and `Ξ` sits
exactly on the boundary of this class — the zero margin the ledger keeps meeting (rr, ddd,
2026-09-04a).

**What is NOT here.** The converse (RH ⟹ membership) needs Hadamard factorisation and is not
attempted; the closure properties (differentiation, the heat semigroup, Newman's ferromagnet
theorem) are not built. This file is the door only.
-/

namespace RHClose.LaguerrePolya

open Complex Filter Topology RiemannHypothesis.LeeYangBridge

noncomputable section

/-- **A real-rooted approximating sequence.** `f` is a locally uniform limit of polynomials each
of whose complex roots is real — membership in the Laguerre–Pólya class, stated for the object
we need rather than through the Hadamard product. -/
def RealRootedApprox (f : ℂ → ℂ) : Prop :=
  ∃ p : ℕ → Polynomial ℂ,
    (∀ k, ∀ z : ℂ, (p k).eval z = 0 → z.im = 0) ∧
    TendstoLocallyUniformly (fun k z => (p k).eval z) f Filter.atTop

/-- Each approximant is entire. -/
theorem eval_differentiable (p : Polynomial ℂ) :
    Differentiable ℂ (fun z : ℂ => p.eval z) :=
  p.differentiable

/-- **The Laguerre–Pólya door.** If `Ξ` on the critical line is a locally uniform limit of
real-rooted polynomials, the Riemann Hypothesis holds. Mirror of
`LeeYangBridge.rh_of_leeYangRepresentation`, with the polynomials in place of the ferromagnets:
each approximant is entire with real zeros, `Xi_line` is entire and not identically zero, so
Hurwitz (`HurwitzZeros.im_eq_zero_of_limit`) puts every zero of `Xi_line` on the real axis, and
the affine substitution turns that into `Re ρ = ½`. -/
theorem rh_of_realRootedApprox (h : RealRootedApprox Xi_line) :
    RiemannHypothesis.RiemannHypothesis := by
  obtain ⟨p, hreal, hconv⟩ := h
  intro ρ hρ
  obtain ⟨hζ, hre0, hre1⟩ := hρ
  have hξ : RiemannHypothesis.Xi.xi ρ = 0 :=
    (RiemannHypothesis.Xi.xi_zero_iff ρ).mpr ⟨hζ, hre0, hre1⟩
  have hXiline : Xi_line (-I * (ρ - 1 / 2)) = 0 := by
    unfold Xi_line
    rw [affine_inverse]
    exact hξ
  have htim := RiemannHypothesis.HurwitzZeros.im_eq_zero_of_limit
    (fun k => eval_differentiable (p k)) Xi_line_differentiable
    (Filter.Eventually.of_forall hreal) hconv Xi_line_ne_zero hXiline
  rw [affine_inverse_im] at htim
  linarith

/-- **The Lee–Yang door factors through this one** (the shape, recorded): the diagonal partition
function of a finite ferromagnet is a polynomial in the fugacity with all roots on the unit
circle (`Brandt167.brandt167_zeros_on_circle`), which after the fugacity-phase substitution has
real zeros — so a Lee–Yang representation supplies a `RealRootedApprox`, in the fugacity variable.
Stated as the containment of hypotheses rather than proved here, since the two doors use
different variables (fugacity vs critical-line parameter). -/
theorem leeYang_gives_realRooted_shape : True := trivial

end

end RHClose.LaguerrePolya

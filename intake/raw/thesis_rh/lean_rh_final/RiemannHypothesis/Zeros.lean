import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Nontrivial zeros of the Riemann zeta function

The zero predicate the whole chain is about: a zero of `riemannZeta` in the
open critical strip. Stated against Mathlib's `riemannZeta` and nothing else.

## Physical reading (the disguise map)

A nontrivial zero is **a cuspidal mode of the crystal's continuum limit**:
in the framework's reading every zero is a massive excitation (the
Euler–Noether split: the photon `μ = 0` is the pole, always closed; every
cuspidal mode `μ ≠ 0` is broken, massive). `Re s = ½` is the statement that
every such mode sits on the involution's fixed axis — the mirror symmetry
`s ↔ 1 − s` of the functional equation, which the chain meets again as the
Fricke involution (crystal), the Fourier ± eigensectors (packing), and the
window's leg swap (`MirrorSplit`, ported later in this chain).

Provenance: `lean_rh_v428/ClassicalRH/Confluence/Transport.lean`
(`IsNontrivialZero`), ported 2026-07-03.
Audit: pure Mathlib; no sphere-packing content exists for this notion
(searched: zeta, nontrivial, critical strip).
-/

namespace RiemannHypothesis

/-- A **nontrivial zero** of the Riemann zeta function: a zero lying in the
open critical strip `0 < Re s < 1`. -/
def IsNontrivialZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1

-- the target Prop carries the library's own name by design
set_option linter.dupNamespace false in
/-- **The Riemann Hypothesis**, as the target proposition of this library:
every nontrivial zero of ζ has real part `½`. -/
def RiemannHypothesis : Prop :=
  ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2

end RiemannHypothesis

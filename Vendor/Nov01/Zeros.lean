-- VENDORED from intake/raw/plans_2026-11-01/thesis_xi/Zeros.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Zeros.lean @ new-physics d2df593fa; namespaces renamed): the module laid out at Gate A as Plans.Nov01.Zeros, minus the
-- declarations frozen in ['Def_RH_Thesis_Zeros'], namespaces {'RiemannHypothesis': 'RH.Thesis', 'RHClose': 'RH.Thesis'} applied, node theorems renamed `_vendored`.
-- Laid-out lines 26-40 dropped and imported instead from ['Definitions.Def_RH_Thesis_Zeros']: both declarations of the module (IsNontrivialZero, RiemannHypothesis) are frozen in Definitions/Def_RH_Thesis_Zeros (unit 11, from this same thesis file under the same rename RiemannHypothesis -> RH.Thesis); the namespace block holding them, with its `set_option linter.dupNamespace false in` line, is dropped and the frozen bundle imported
-- Generator: scripts/pipeline/vendor.py unit24. Do not edit; regenerate.
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Definitions.Def_RH_Thesis_Zeros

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

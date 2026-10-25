import RHClose.GroundEnergySequence
import RHClose.PolyaSpectralGap

/-!
# `RHClose.LivePathBridge` — the four live coordinate systems, welded in the kernel

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**The search actually run for this file (terms shown).** `SpherePacking/`, `ClassicalRH/`,
`RiemannHypothesis/`, `PrimeNumberTheoremAnd/` and vendored Mathlib, under mathematical names:
`Rayleigh`/`rayleigh` (hits only `RiemannHypothesis/SpectralBridge.lean`,
`RiemannHypothesis/KappaNoncollapsing.lean`, and the Born–Krein / narrow-window witness files
— no corpus file), `groundEnergy` / `ground state` (`RiemannHypothesis/PolyaKernel.lean`,
`PolyaTransform.lean`, `PolyaKernelSchwartz.lean`, `KappaNoncollapsing.lean`,
`Oscillator.lean`, `RouteBridges.lean` — in-tree only), `SpectralGap` and
`PoincareInequality` (0 hits in `SpherePacking/`), `sInf`/`csInf`/`Antitone` in
`SpherePacking/` (hits are the Golay/Witt coding-theory files,
`DimGenCongLevels/FiniteDimensional.lean`, `SlashActionAuxil.lean`, and
`ModularForms/FG/Inequalities.lean` — none an infimum-of-Rayleigh-quotients reduction, in
agreement with `KappaNoncollapsing.lean`'s own standing audit that the corpus carries no
eigenvalue min–max theory at all). The four statements proved below, and the name
`LivePathBridge`, return **0 hits anywhere in the tree** before this file — confirmed new.

**This file introduces NO new mathematics.** Every step is already a theorem of this tree; the
only content is that the composition is now kernel-checked instead of asserted in prose.
Ingredients:

* `RHClose.PolyaSpectralGap.sharpGap_iff_rh` — `SharpGap ↔ RH`.
* `RHClose.PolyaWeightedIdentity.polyaGap_iff_rh` — `PolyaGap ↔ RH`.
* `RiemannHypothesis.TheSwing.stability_iff_rh` — `StabilityHypothesis ↔ RH` (the price).
* `RiemannHypothesis.KappaNoncollapsing.stabilityHypothesis_iff_groundEnergy_nonneg` —
  `StabilityHypothesis ↔ ∀ x > 1, 0 ≤ groundEnergy x`.
* `RHClose.GroundEnergySequence.rh_iff_gseq_nonneg` — `RH ↔ ∀ n, 0 ≤ gseq n`.
* `RHClose.GroundEnergySequence.rh_iff_limit_nonneg` — `RH ↔ 0 ≤ L` for a limit `L` of `gseq`.

**RH is the hub, and that is deliberate.** Each theorem below is a `.trans` of two existing
equivalences through `RiemannHypothesis.RiemannHypothesis`. No direct analytic bridge between
the Rayleigh coordinate (`groundEnergy x = sInf {weilForm x g / mass g}`, over *every* window
`g` at level `x`) and the Pólya coordinate (`polyaWeightedEnergy` against `(1/8)·variance`) is
attempted here, and none should be read into these statements: the tree's bridge
`PolyaWeightedIdentity.weilForm_polya_mul_nonneg_iff_gap` relates the two only on windows of
the shape `Φ · f`, and treating it as a bridge on the full window class would be a false step.
What the compositions do buy is that the Pólya spectral gap, the `∀ x : ℝ` Rayleigh
nonnegativity, the nonnegativity of the single antitone sequence `gseq`, and the sign of its
limit are now interchangeable *in the kernel*, so no future file can silently substitute one
for another in the wrong direction.

## The method note (ledger `RHClose/PROOF-PATH.md` §4) — prose, NOT a theorem

The §4 reading is `[READ]`, single numerical runs, **not** kernel-checked, and nothing below
depends on it. At `sage/297`'s minimiser, reading `sage/255`'s stored split, the archimedean
budget `pole + arch` stays within `0.036` of `|k(0)| = 5.3722` across `1.05 ≤ x ≤ 5` while
`λ_min` falls from `1.6` to `10⁻¹³`: **the fight is between `O(1)` numbers with a margin
closing from `10⁻²` to `10⁻¹³`.** No bound of the size this tree can produce resolves that, so
whatever closes it must be an **identity or an exact cancellation, not an estimate** —
consistent with `PairGram.lean`'s own history, where every clean landing was a form/square
statement and every failure an absolute bound. The corpus carries a worked argument of exactly
the required shape: `SpherePacking/ModularForms/FG/Inequalities.lean` proves its two linear
inequalities with no estimate anywhere — `FmodG_antitone` / `FmodG_strictAnti` give
antitonicity of `F/G` on the imaginary axis (through the Wronskian positivity `L₁₀ > 0` and the
general `antiSerreDerPos`), and the cusp limit is computed *exactly* as `18/π²`; monotonicity
plus an exact boundary value pins both signs. **We hold the antitone half** —
`KappaNoncollapsing.groundEnergy_antitone`, and its sequence form
`GroundEnergySequence.gseq_antitone` feeding `rh_iff_limit_nonneg`, which is exactly hypothesis
`hL` of `sharpGap_iff_limit_nonneg` and `groundEnergy_limit_nonneg_iff_polyaGap` below. **The
exact limit value is what is missing**, and none of the theorems below supplies it: they say
only that whatever that limit is, its sign is simultaneously RH, the Pólya gap, and the sharp
gap.

## Tier

Theorem-grade: every declaration below is pure trio (`propext`, `Classical.choice`,
`Quot.sound`), no `sorry`, no new `axiom`, no `native_decide`. Additive only — no existing file
is touched.
-/

namespace RHClose.LivePathBridge

open RHClose.GroundEnergySequence RHClose.PolyaSpectralGap RHClose.PolyaWeightedIdentity
open RiemannHypothesis.KappaNoncollapsing

/-- **The sharp Pólya gap is the Rayleigh coordinate.** `SharpGap` holds exactly when the
ground-state energy of the Weil form is nonnegative at every width `x > 1`. Composition:
`sharpGap_iff_rh`, then `TheSwing.stability_iff_rh` backwards, then
`stabilityHypothesis_iff_groundEnergy_nonneg`. No analytic content is added — in particular
this is *not* a pointwise bridge between the Pólya functionals and the Rayleigh quotient. -/
theorem sharpGap_iff_groundEnergy_nonneg :
    SharpGap ↔ ∀ x : ℝ, 1 < x → 0 ≤ groundEnergy x :=
  sharpGap_iff_rh.trans
    (RiemannHypothesis.TheSwing.stability_iff_rh.symm.trans
      stabilityHypothesis_iff_groundEnergy_nonneg)

/-- **The sharp Pólya gap is the sign of ONE antitone sequence.** `SharpGap` holds exactly when
`gseq n = groundEnergy (n + 2)` is nonnegative at every index. The `∀ x : ℝ` quantifier is
already collapsed onto `ℕ` by `GroundEnergySequence.rh_iff_gseq_nonneg` (antitonicity: a lower
width can never be the first to fail); this file only welds that to the Pólya side. -/
theorem sharpGap_iff_gseq_nonneg : SharpGap ↔ ∀ n : ℕ, 0 ≤ gseq n :=
  sharpGap_iff_rh.trans rh_iff_gseq_nonneg

/-- **The sharp Pólya gap is the sign of ONE REAL NUMBER.** If the (antitone) ground-energy
sequence converges to `L`, then `SharpGap` holds exactly when `0 ≤ L`. The hypothesis `hL` is
the half this tree does *not* hold: `gseq_antitone` is proved, the exact value of `L` is not. -/
theorem sharpGap_iff_limit_nonneg {L : ℝ}
    (hL : Filter.Tendsto gseq Filter.atTop (nhds L)) :
    SharpGap ↔ 0 ≤ L :=
  sharpGap_iff_rh.trans (rh_iff_limit_nonneg hL)

/-- **The limit's sign is exactly the Pólya gap.** For any limit `L` of the ground-energy
sequence, `0 ≤ L` if and only if `PolyaGap` holds. Composition: `rh_iff_limit_nonneg` backwards
into RH, then `polyaGap_iff_rh` backwards out of it. -/
theorem groundEnergy_limit_nonneg_iff_polyaGap {L : ℝ}
    (hL : Filter.Tendsto gseq Filter.atTop (nhds L)) :
    0 ≤ L ↔ PolyaGap :=
  (rh_iff_limit_nonneg hL).symm.trans polyaGap_iff_rh.symm

#print axioms RHClose.LivePathBridge.sharpGap_iff_groundEnergy_nonneg
#print axioms RHClose.LivePathBridge.sharpGap_iff_gseq_nonneg
#print axioms RHClose.LivePathBridge.sharpGap_iff_limit_nonneg
#print axioms RHClose.LivePathBridge.groundEnergy_limit_nonneg_iff_polyaGap

end RHClose.LivePathBridge

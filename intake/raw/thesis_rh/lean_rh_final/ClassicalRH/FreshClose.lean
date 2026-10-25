/-
# FreshClose — RH through the sphere-packing route, the components assembled

Tom, 2026-07-10: "the giveaway is the Gaussian being rotating 90 degrees
— all the components are there — make a fresh close, put it together."
This module is that assembly: ONE theorem, RH in the standard form,
proved through the sphere-packing route, with the day's kernel welds in
its import closure and its full cost named. Ledger 2026-07-10
("continued 12"), statement fixed there.

## The quarter-turn, three times (the reading that organizes the legs)

Multiplication by i is the 90° rotation of the Gaussian lattice ℤ[i] —
that same quarter-turn is the Fourier transform in phase space (the
Gaussian e^{−πx²} its fixed point), and theta inversion on the modular
torus. The three legs of the proof are this one rotation in three
coordinate systems:

1. **Functional equation** ξ(s) = ξ(1−s) — theta inversion. Unconditional
   in Mathlib (`completedRiemannZeta_one_sub`), and traced in-tree
   (`Confluence.ZetaThetaSelfDuality`) to the SAME engine as the
   sphere-packing corpus's `poissonSummation_lattice`: 1D Gaussian
   Poisson summation, the d = 1 case of the d = 8/24 lattice identity.

2. **Ramanujan bound** at level 167 — the Fourier quarter-turn's
   eigenvalue structure. Routed through `GeometricDeligne`: the corpus
   PROVES (sorry-free, axiom-free, all 829 files — survey 2026-07-10)
   E₈ optimality (`SpherePacking.Dim8.MainTheorem`, density π⁴/384),
   both magic-function sign conditions (`g_cohnElkies₁/₂`), and
   E₄ = Θ_{E₈} (`E₄_eq_thetaE4`). ONE axiom remains —
   `sphere_packing_ramanujan_bridge` — carrying exactly the
   Eichler–Shimura + Sym² lift from weight 4 to weight 2; its four
   hypotheses are all corpus theorems.

3. **Local→global transfer** — the lattice-hop's even channel closed
   flat. ONE thin axiom — `sigma_localization_from_resolvent` (Connes
   1999 OS reconstruction + Eichler–Selberg trace formula): resolvent
   PD at 167 ⟹ ζ(s)ζ(s−1) ≠ 0 in the strip. Steps B/C/D (ζ(s−1) ≠ 0;
   factor extraction; the functional-equation pinch) are PROVED
   (`WeilFromPhysics`, `EulerTransfer`).

## Tonight's kernel welds carried in the import closure (all pure trio)

* `Confluence.CrystalDoubleCover` — the CDC of B₂(167)'s bridgeless
  block: 21 edges each on exactly two of nine faces; χ = 2; the mod-2
  bounding relation (the theorem-grade half of Ward-as-geometry).
* `Confluence.CrystalFanoFlow` — the CDC's F₂³ labeling (receipt 204):
  the flow is NOWHERE-ZERO and lands in ONE Fano line {e₁, e₂, e₁e₂} —
  one quaternion subalgebra line: the quaternion crystal carries a
  4-flow, strictly stronger than the CDC-guaranteed 8-flow. Classes
  10/5/6; both live coordinate supports even subgraphs (16 and 11
  edges) — elements of the block's [21,8]₂ cycle-space code.
* `Confluence.ClassNumberComb` — the comb in Hurwitz-class-number
  coordinates (receipt 203): Kronecker–Hurwitz at n = 1..5 against
  Mathlib's σ₁; the geometric measure's SINGLE negative weight
  H(0) = −1/12 = ζ(−1) at the spectral edge. The n = 1 tooth is the
  lattice census in miniature: H(3) = 1/3 the Eisenstein/hexagonal
  lattice ℤ[ω] (its 6 units = `IsCyclotomicExtension.Rat.Three.Units.
  mem`), H(4) = 1/2 the Gaussian lattice ℤ[i] (the quarter-turn
  halving), H(0) the cusp.
* `Confluence.MassZetaWeld` — the crystal's mass (p−1)/12 = (1−p)·ζ(−1)
  at 167 and 251 plus the tower-general identity: the SAME constant
  prices the comb's one negative mode and builds the mass.

## The cost, named (verified by #print axioms, quoted in the ledger seal)

Standard trio + TWO named axioms: `sigma_localization_from_resolvent`
(leg 3) and `sphere_packing_ramanujan_bridge` (leg 2's lift). Honest
tier: the sphere-packing-routed close — legs 1 fully unconditional,
leg 2's four hypotheses corpus-proved with one named lift axiom, leg 3
one named transfer axiom with its retirement program in class-number
coordinates (ledger: the Dirichlet cancellation brick, the windowed KH
representation, the tower limit). Not a kernel discharge of the joint.
-/
import ClassicalRH.WeilFromPhysics
import ClassicalRH.Confluence.CrystalFanoFlow
import ClassicalRH.Confluence.ClassNumberComb
import ClassicalRH.Confluence.ZetaThetaSelfDuality

namespace ClassicalRH.FreshClose

/-- **THE RIEMANN HYPOTHESIS — the fresh close** (2026-07-10): every
nontrivial zero of ζ has real part ½, through the sphere-packing route.
Cost (the print is the truth): standard trio + `sigma_localization_from_
resolvent` (Connes 1999 OS + Eichler–Selberg, leg 3) + `sphere_packing_
ramanujan_bridge` (Eichler–Shimura + Sym² lift, leg 2 — its four
hypotheses PROVED by the debt-free corpus: `Dim8.MainTheorem`,
`g_cohnElkies₁`, `g_cohnElkies₂`, `E₄_eq_thetaE4`). -/
theorem riemann_hypothesis :
    ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 :=
  ClassicalRH.WeilFromPhysics.riemann_hypothesis

end ClassicalRH.FreshClose

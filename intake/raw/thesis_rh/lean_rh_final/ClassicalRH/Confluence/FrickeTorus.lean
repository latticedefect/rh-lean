import ClassicalRH.Confluence.FrickeDressing
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# `FrickeTorus` — the quaternary theta engine's lattice quotient is a compact torus

## SEARCH SPHERE PACKING FIRST (verbatim project rule)

Before building: this stands on `Mathlib.Algebra.Module.ZLattice.Basic`'s
`IsZLattice.isCompact_range_of_periodic` (line 789) — the SAME lemma
`ClassicalRH.PeriodicPackingTorus.compactSpace_quotient_lattice` (2026-07-07,
this session) already used for the E8 sphere-packing lattice. This file does
NOT re-derive that lemma; it re-applies the identical proof shape to a
different family of lattices — the ones `QuaternaryTheta`/`FrickeDressing`'s
own theorems are stated over.

## Context

2026-07-07 (`proof.md`, "the J-space involution IS the Fricke involution IS
the jitterbug"): Tom asked to connect the Fricke-involution material
(`FrickeWitness.lean`'s 15 kernel-checked self-similitude certificates,
`FrickeDressing.lean`'s `IsSelfSimilitudeGram` and theta transformation law)
to a genuine compact torus, mirroring `PeriodicPackingTorus.lean`'s
compactness result for the E8 sphere-packing lattice — the "J-space" framing
(Connes-Consani's `Jac = Pic/ℝ₊ˣ`, a lattice-quotient torus) applied to the
level-167 side.

## Honest scope

`QuaternaryTheta.lean`'s theorems (`thetaSeries4_transform_S`,
`FrickeDressing`'s `thetaSeries4_transform_fricke_pre`) work over an
ABSTRACT `L : Submodule ℤ ℝ⁴` with `[DiscreteTopology L] [IsZLattice ℝ L]` —
they do NOT construct explicit lattices realizing the 15 Gram matrices
`G0, ..., G14` from `FrickeWitness.lean` as actual submodules of `ℝ⁴`. That
Gram-matrix-to-explicit-lattice step (e.g. via a Cholesky-type basis) is
NOT done anywhere in this tree and is NOT attempted here — flagged plainly
so this file is not mistaken for "the 15 ideal-class tori, built." What IS
proved here is the generic compactness fact for ANY lattice satisfying
exactly the hypotheses the theta engine already requires, so that the moment
(if ever) the 15 Gram forms are realized as explicit `Submodule ℤ ℝ⁴`
lattices, this theorem applies to each of them with zero further work.
-/

namespace ClassicalRH.Confluence.FrickeTorus

/-- **The quaternary theta engine's lattice quotient is a compact torus.**
For any `L : Submodule ℤ (EuclideanSpace ℝ (Fin 4))` satisfying exactly the
hypotheses `QuaternaryTheta.thetaSeries4_transform_S` and
`FrickeDressing.thetaSeries4_transform_fricke_pre` already require
(`DiscreteTopology L`, `IsZLattice ℝ L`), the quotient `ℝ⁴/L` is a compact
space — the torus this lattice builds, the level-167 analogue of
`PeriodicPackingTorus.compactSpace_quotient_lattice` for the E8 lattice. -/
theorem compactSpace_quotient_theta_lattice
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 4)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    CompactSpace (EuclideanSpace ℝ (Fin 4) ⧸ L.toAddSubgroup) := by
  rw [← isCompact_univ_iff,
    ← (QuotientAddGroup.mk'_surjective L.toAddSubgroup).range_eq]
  refine IsZLattice.isCompact_range_of_periodic L
    (QuotientAddGroup.mk' L.toAddSubgroup) QuotientAddGroup.continuous_mk ?_
  intro z w hw
  have h0 : (QuotientAddGroup.mk' L.toAddSubgroup) w = 0 :=
    (QuotientAddGroup.eq_zero_iff w).mpr hw
  rw [map_add, h0, add_zero]

/-- **The dual lattice's quotient is compact too.** Same fact, applied to
`SchwartzMap.dualLattice` — the lattice the Fricke transformation law
(`thetaSeries4_transform_fricke_pre`) actually transforms INTO, so both
sides of the Fricke involution have a torus. -/
theorem compactSpace_quotient_dualLattice
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 4)))
    [DiscreteTopology (SchwartzMap.dualLattice (d := 4) L)]
    [IsZLattice ℝ (SchwartzMap.dualLattice (d := 4) L)] :
    CompactSpace (EuclideanSpace ℝ (Fin 4) ⧸
      (SchwartzMap.dualLattice (d := 4) L).toAddSubgroup) :=
  compactSpace_quotient_theta_lattice _

end ClassicalRH.Confluence.FrickeTorus

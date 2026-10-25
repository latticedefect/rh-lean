import SpherePacking.Basic.SpherePacking
import SpherePacking.Dim8.E8.Packing
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# `PeriodicPackingTorus` — the periodic packing's lattice quotient is a compact torus

## SEARCH SPHERE PACKING FIRST (verbatim project rule)

The vendored Sphere-Packing-Lean corpus (and Mathlib under it) almost always
already contains or has REDUCED what you are about to build. Before any
build, derivation, or agent dispatch: (1) search the corpus under
MATHEMATICAL names (not project jargon — the nomenclature differs); (2) name
the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. This file's target
theorem STANDS ON:
- `SpherePacking.Basic.SpherePacking.PeriodicSpherePacking` (structure with
  a `lattice : Submodule ℤ (EuclideanSpace ℝ (Fin d))` field,
  `IsZLattice ℝ lattice`, `DiscreteTopology lattice`,
  `AddAction S.lattice S.centers` — read in full 2026-07-07).
- `Mathlib.Algebra.Module.ZLattice.Basic`'s
  `IsZLattice.isCompact_range_of_periodic` (line 789): if `f : E → F` is
  continuous and periodic with respect to a `ℤ`-lattice `L` (i.e.
  `f (z + w) = f z` for `w ∈ L`), then `Set.range f` is compact.
- `SpherePacking.Dim8.E8.Packing`'s `E8Packing : PeriodicSpherePacking 8`,
  with `lattice := E8Lattice` and an already-computed `fundamentalDomain`
  of volume 1 (`Packing.lean:163,172`).

## Context

2026-07-07 (`proof.md`): Tom asked whether the E8/sphere-packing side has
its own "Jacobian" analogous to Connes-Consani's `Jac(Spec ℤ̄) =
Pic(Spec ℤ̄)/ℝ₊ˣ` (arXiv:2602.15941/2606.06604, both read in full) — a
lattice-quotient construction. A classical Jacobian `ℂ^g/Λ` is, by
definition, compact: the defining property that makes a lattice quotient
"Jacobian-like" rather than just an unbounded vector space is compactness.

## Target theorem (STATED, proof left as `sorry` for dispatch)

For any `PeriodicSpherePacking S` in dimension `d`, the quotient of the
ambient `EuclideanSpace ℝ (Fin d)` by `S.lattice` (as an additive subgroup)
is a compact topological group — i.e. a genuine `d`-torus, built from
EXACTLY the same lattice that makes `S` a periodic packing. Specialized to
`E8Packing`, this is the torus `ℝ⁸/E8Lattice`.

## Honest scope

This does NOT prove the quotient is a Jacobian in any technical
(polarized-abelian-variety, or even complex-structure) sense — only that it
has the one property (compactness) that is common to every Jacobian and
that turns "quotient by a lattice" from a vector-space-sized object into a
finite-volume torus. Whether `ℝ⁸/E8Lattice` carries any further structure
(complex structure via `ℝ⁸≅ℂ⁴`, polarization, endomorphisms from E8's
unimodularity) is NOT addressed here and is not claimed.
-/

namespace ClassicalRH.PeriodicPackingTorus

open scoped Pointwise

/-- **The periodic packing's lattice quotient is compact.** For any
`PeriodicSpherePacking S` in dimension `d`, the ambient space modulo
`S.lattice` (as an additive subgroup) is a compact space — the torus that
`S`'s own lattice builds, the direct sphere-packing-side analogue of a
Jacobian being a compact lattice quotient `ℂ^g/Λ`. -/
theorem compactSpace_quotient_lattice {d : ℕ} (S : PeriodicSpherePacking d) :
    CompactSpace (EuclideanSpace ℝ (Fin d) ⧸ S.lattice.toAddSubgroup) := by
  -- The quotient map `mk' : ℝ^d → ℝ^d / S.lattice` is a continuous surjection that is
  -- periodic wrt `S.lattice`, so `IsZLattice.isCompact_range_of_periodic` makes its range
  -- compact; its range is all of the quotient, hence the quotient is a `CompactSpace`.
  rw [← isCompact_univ_iff,
    ← (QuotientAddGroup.mk'_surjective S.lattice.toAddSubgroup).range_eq]
  refine IsZLattice.isCompact_range_of_periodic S.lattice
    (QuotientAddGroup.mk' S.lattice.toAddSubgroup) QuotientAddGroup.continuous_mk ?_
  intro z w hw
  -- `w ∈ S.lattice` is definitionally `w ∈ S.lattice.toAddSubgroup` (`Submodule.coe_toAddSubgroup`
  -- is `rfl`), so it lands in the kernel of the quotient map and maps to `0`.
  have h0 : (QuotientAddGroup.mk' S.lattice.toAddSubgroup) w = 0 :=
    (QuotientAddGroup.eq_zero_iff w).mpr hw
  rw [map_add, h0, add_zero]

/-- **Specialized to `E8Packing`**: the torus `ℝ⁸ / E8Lattice` is compact. -/
theorem compactSpace_quotient_e8Lattice :
    CompactSpace (EuclideanSpace ℝ (Fin 8) ⧸ (E8Lattice : Submodule ℤ _).toAddSubgroup) :=
  compactSpace_quotient_lattice E8Packing

end ClassicalRH.PeriodicPackingTorus

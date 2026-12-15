-- PORT: from the math.inc Sphere-Packing-Lean corpus, thesis copy `intake/raw/thesis_rh/lean_rh_final/SpherePacking/Dim24/LeechLattice/Defs.lean`
-- (Lean v4.28.0 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-14: "copy it from sphere packing".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Basic.PeriodicPacking.Auxiliary  -- PORT: was `public import SpherePacking.Basic.PeriodicPacking.Aux`; the file is `Auxiliary.lean` here (`Aux` is a reserved file name, Lean refuses it as a module name)
import Vendor.Whole.Dec14.LeechLattice.SP.Basic.PeriodicPacking.Theorem22  -- PORT: was `public import SpherePacking.Basic.PeriodicPacking.Theorem22`
import Vendor.Whole.Dec14.LeechLattice.SP.Basic.PeriodicPacking.DensityFormula  -- PORT: was `public import SpherePacking.Basic.PeriodicPacking.DensityFormula`
import Vendor.Whole.Dec14.LeechLattice.SP.Basic.PeriodicPacking.PeriodicConstant  -- PORT: was `public import SpherePacking.Basic.PeriodicPacking.PeriodicConstant`
import Vendor.Whole.Dec14.LeechLattice.SP.Basic.PeriodicPacking.BoundaryControl  -- PORT: was `public import SpherePacking.Basic.PeriodicPacking.BoundaryControl`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with Mathlib or the tree)


/-!
# Leech lattice definition

This file defines the Leech lattice in `ℝ²⁴` from an explicit integer generator matrix
(in row convention) together with a scaling by `1 / √8`.

Paper context: `dim_24.tex` (CKMRV), Theorem 1.1 and surrounding discussion.

## Main definitions
* `leechGeneratorMatrixInt`
* `leechGeneratorRowsUnscaled`
* `leechGeneratorRows`
* `LeechLattice`
-/


local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

namespace SpherePacking.Dim24

/-- Integer generator matrix for the Leech lattice (row convention).

The Leech lattice is defined as the `ℤ`-span of the scaled rows of this matrix.

Faithfulness note:
The paper uses the Leech lattice normalized to be unimodular with minimal norm `2`. In this
development this is achieved by scaling the rows by `1 / √8` (see `leechGeneratorRows`) and is
characterized by results such as `leech_fundamentalDomain_volume` and `leech_norm_lower_bound`.
-/
def leechGeneratorMatrixInt : Matrix (Fin 24) (Fin 24) ℤ :=  -- PORT: dropped `@[expose]` `public` (module visibility)
  ![
    ![8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0],
    ![2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0],
    ![2, 0, 0, 2, 2, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0],
    ![2, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0],
    ![0, 2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0],
    ![-3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  ]

/-- Rows of `leechGeneratorMatrixInt`, interpreted as vectors in `ℝ²⁴`. -/
noncomputable def leechGeneratorRowsUnscaled (i : Fin 24) : ℝ²⁴ :=  -- PORT: dropped `@[expose]` `public` (module visibility)
  WithLp.toLp 2 fun j : Fin 24 => (leechGeneratorMatrixInt i j : ℝ)

/-- Scaled generator rows defining the Leech lattice (normalization factor `1 / √8`). -/
noncomputable def leechGeneratorRows (i : Fin 24) : ℝ²⁴ :=  -- PORT: dropped `@[expose]` `public` (module visibility)
  ((Real.sqrt 8)⁻¹ : ℝ) • leechGeneratorRowsUnscaled i

/-- The Leech lattice in `ℝ²⁴`, defined as the `ℤ`-span of the scaled generator rows. -/
noncomputable def LeechLattice : Submodule ℤ ℝ²⁴ :=  -- PORT: dropped `@[expose]` `public` (module visibility)
  Submodule.span ℤ (Set.range leechGeneratorRows)

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line

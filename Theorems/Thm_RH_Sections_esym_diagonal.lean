-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-15/wilson cycles: GrassmannLoops) :: RH.Sections.esym_diagonal
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean; laid out at the pin as module Plans.Nov15.GrassmannLoops = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_esym_diagonal
import Definitions.Def_U63_NewtonBridge
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Sections

noncomputable section
open Matrix Finset Polynomial
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The terms of the Grassmann determinant by degree.** For a diagonal matrix the `k`-th elementary symmetric
function `esym` (read off `det(1 − X M)`) is the sum over the `k`-element subsets of the products of the entries. -/
@[blueprint "thm:rh-sections-esym-diagonal"]
theorem esym_diagonal (d : ι → R) (k : ℕ) :
    RH.WalkCounts.esym (diagonal d) k = ∑ t ∈ powersetCard k (univ : Finset ι), ∏ i ∈ t, d i := by p2m_exact_reverting @P2MW.S_RH_Sections_esym_diagonal.solution

end

end RH.Sections

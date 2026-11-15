-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-15/wilson cycles: GrassmannLoops) :: RH.Sections.charpolyRev_diagonal
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean; laid out at the pin as module Plans.Nov15.GrassmannLoops = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_charpolyRev_diagonal
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Sections

noncomputable section
open Matrix Finset Polynomial
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a diagonal matrix, `det(1 − X M) = ∏_i (1 − d_i X)`. -/
@[blueprint "thm:rh-sections-charpolyrev-diagonal"]
theorem charpolyRev_diagonal (d : ι → R) :
    (diagonal d).charpolyRev = ∏ i, (1 - (X : R[X]) * C (d i)) := by p2m_exact_reverting @P2MW.S_RH_Sections_charpolyRev_diagonal.solution

end

end RH.Sections

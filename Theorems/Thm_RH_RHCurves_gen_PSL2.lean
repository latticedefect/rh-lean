-- GENERATED statement from intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean@a2aecd06 (whole file; commit a2aecd06, orders of the finite (2,3,n) quotient groups (kernel data)) :: RH.Plans.RHCurves.gen_PSL2
-- (intake copy intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean; laid out at the pin as module Plans.Nov02.TriangleGroups = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RHCurves_gen_PSL2
import Definitions.Def_RH_Triangle_TriangleGroups
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Quotient
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Order.Notation

namespace RH.RHCurves

section
open Matrix Finset

/-- If S and T generate SL₂(ZMod n), then their images generate PSL₂(ZMod n). -/
@[blueprint "thm:rh-rhcurves-gen-psl2"]
theorem gen_PSL2 (n : ℕ) (h : Subgroup.closure {S n, T n} = ⊤) :
    Subgroup.closure {(QuotientGroup.mk (S n) : PSL2 n), QuotientGroup.mk (T n)} = ⊤ := by p2m_exact_reverting @P2MW.S_RH_RHCurves_gen_PSL2.solution

end

end RH.RHCurves

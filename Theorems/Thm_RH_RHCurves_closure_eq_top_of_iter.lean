-- GENERATED statement from intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean@a2aecd06 (whole file; commit a2aecd06, orders of the finite (2,3,n) quotient groups (kernel data)) :: RH.Plans.RHCurves.closure_eq_top_of_iter
-- (intake copy intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean; laid out at the pin as module Plans.Nov02.TriangleGroups = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RHCurves_closure_eq_top_of_iter
import Definitions.Def_RH_Triangle_TriangleGroups
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Notation

namespace RH.RHCurves

section
open Matrix Finset
variable {G : Type*} [Group G] [DecidableEq G]

/-- In a finite group, if the seen-set after k breadth-first steps from 1 is the whole group, then a and b generate it. -/
@[blueprint "thm:rh-rhcurves-closure-eq-top-of-iter"]
theorem closure_eq_top_of_iter [Fintype G] (a b : G) (k : ℕ)
    (h : ((step a b)^[k] ({1}, {1})).1 = Finset.univ) : Subgroup.closure ({a, b} : Set G) = ⊤ := by p2m_exact_reverting @P2MW.S_RH_RHCurves_closure_eq_top_of_iter.solution

end

end RH.RHCurves

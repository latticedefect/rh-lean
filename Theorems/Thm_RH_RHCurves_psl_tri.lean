-- GENERATED statement from intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean@a2aecd06 (whole file; commit a2aecd06, orders of the finite (2,3,n) quotient groups (kernel data)) :: RH.Plans.RHCurves.psl_tri
-- (intake copy intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean; laid out at the pin as module Plans.Nov02.TriangleGroups = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RHCurves_psl_tri
import Definitions.Def_RH_Triangle_TriangleGroups
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Quotient
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace RH.RHCurves

section
open Matrix Finset

/-- If S², (ST)³ and Tⁿ are central in SL₂(ZMod n) and no T^m with 0 < m < n is central, then in PSL₂(ZMod n) the image of S squares to 1, the image of ST cubes to 1, and the image of T has order n. -/
@[blueprint "thm:rh-rhcurves-psl-tri"]
theorem psl_tri (n : ℕ) [NeZero n]
    (hS : ∀ g : SL2 n, g * S n ^ 2 = S n ^ 2 * g)
    (hST : ∀ g : SL2 n, g * (S n * T n) ^ 3 = (S n * T n) ^ 3 * g)
    (hTn : ∀ g : SL2 n, g * T n ^ n = T n ^ n * g)
    (hTm : ∀ m < n, 0 < m → ¬ ∀ g : SL2 n, g * T n ^ m = T n ^ m * g) :
    (QuotientGroup.mk (S n) : PSL2 n) ^ 2 = 1 ∧
    ((QuotientGroup.mk (S n) : PSL2 n) * QuotientGroup.mk (T n)) ^ 3 = 1 ∧
    orderOf (QuotientGroup.mk (T n) : PSL2 n) = n := by p2m_exact_reverting @P2MW.S_RH_RHCurves_psl_tri.solution

end

end RH.RHCurves

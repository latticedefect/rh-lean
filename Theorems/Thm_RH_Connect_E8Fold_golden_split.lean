-- GENERATED statement from intake/raw/plans_2026-11-01/e8fold/E8Fold.lean@3fa75e06 (whole file; commit 3fa75e06, E8 fold (canonical for gR_golden, goldE8_trace, coxE8_isometry, cartanE8_symm, c6_pow_five)) :: RH.Connect.E8Fold.golden_split
-- (intake copy intake/raw/plans_2026-11-01/e8fold/E8Fold.lean; laid out at the pin as module Plans.Nov01.E8Fold = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Fold_golden_split
import Definitions.Def_RH_Lattice_E8Fold
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Disjoint

namespace RH.Connect.E8Fold

section
open Matrix
open Module LinearMap

/-- The eigenspaces of G for $1/\varphi$ and $-\varphi$ each have dimension 4 and are complementary. -/
@[blueprint "thm:rh-connect-e8fold-golden-split"]
theorem golden_split :
    Module.finrank ℝ (Module.End.eigenspace fG (Real.goldenRatio⁻¹)) = 4 ∧
    Module.finrank ℝ (Module.End.eigenspace fG (-Real.goldenRatio)) = 4 ∧
    IsCompl (Module.End.eigenspace fG (Real.goldenRatio⁻¹)) (Module.End.eigenspace fG (-Real.goldenRatio)) := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Fold_golden_split.solution

end

end RH.Connect.E8Fold

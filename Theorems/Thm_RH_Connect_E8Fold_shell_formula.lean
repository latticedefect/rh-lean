-- GENERATED statement from intake/raw/plans_2026-11-01/e8fold/E8Fold.lean@3fa75e06 (whole file; commit 3fa75e06, E8 fold (canonical for gR_golden, goldE8_trace, coxE8_isometry, cartanE8_symm, c6_pow_five)) :: RH.Connect.E8Fold.shell_formula
-- (intake copy intake/raw/plans_2026-11-01/e8fold/E8Fold.lean; laid out at the pin as module Plans.Nov01.E8Fold = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Fold_shell_formula
import Definitions.Def_RH_Lattice_E8Fold
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Fold

section
open Matrix
open Module LinearMap

/-- For a root v, the projected squared length is $1+\tfrac{1+\langle v,Gv\rangle}5\sqrt5$. -/
@[blueprint "thm:rh-connect-e8fold-shell-formula"]
theorem shell_formula (v : V) (hv : ip v v = 2) :
    Bf (proj (Real.sqrt 5) (vR v)) (proj (Real.sqrt 5) (vR v)) =
      1 + (1 + (ip v (goldE8 *ᵥ v) : ℝ)) / 5 * Real.sqrt 5 := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Fold_shell_formula.solution

end

end RH.Connect.E8Fold

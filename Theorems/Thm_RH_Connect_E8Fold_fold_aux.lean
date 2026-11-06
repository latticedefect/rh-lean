-- GENERATED statement from intake/raw/plans_2026-11-01/e8fold/E8Fold.lean@3fa75e06 (whole file; commit 3fa75e06, E8 fold (canonical for gR_golden, goldE8_trace, coxE8_isometry, cartanE8_symm, c6_pow_five)) :: RH.Connect.E8Fold.fold_aux
-- (intake copy intake/raw/plans_2026-11-01/e8fold/E8Fold.lean; laid out at the pin as module Plans.Nov01.E8Fold = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Fold_fold_aux
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Fold

section
open Matrix
open Module LinearMap

/-- For $x^2=1-x$ and $t^2=5$, the element $(\tfrac12+\tfrac t{10})+\tfrac t5x$ is a projector. -/
@[blueprint "thm:rh-connect-e8fold-fold-aux"]
theorem fold_aux {A : Type*} [Ring A] [Algebra ℝ A] (x : A) (hx : x * x = 1 - x) (t : ℝ) (ht : t * t = 5) :
    let E := (1 / 2 + t / 10 : ℝ) • (1 : A) + (t / 5 : ℝ) • x
    E * E = E ∧ x * E = ((t - 1) / 2 : ℝ) • E := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Fold_fold_aux.solution

end

end RH.Connect.E8Fold

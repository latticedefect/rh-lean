-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/WLevel.lean@29e4718a (whole file; commit 29e4718a, weight-k cascade levels, the E8 and D16 rungs, and the Hecke-weight negatives) :: RH.WLevel.wRung_rank_bound
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/WLevel.lean; laid out at the pin as module Plans.Nov05.WLevel = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WLevel_wRung_rank_bound
import Definitions.Def_RH_Tower_WLevel
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

/-- In a WCascade, if a finite-dimensional rung k has m windows visible at x whose combinations are all positive for the Weil form, then m + 1 is at most the dimension of that rung. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — a weight-k level of dimension n sees at most n-1 windows whose combinations are all Weil-positive (at most 9 for the E8 level). -/
@[blueprint "thm:rh-wlevel-wrung-rank-bound"]
theorem wRung_rank_bound (C : WCascade) (k : ℕ) [FiniteDimensional ℝ (C.L k).V] {x : ℝ} (hx : 1 < x) {m : ℕ}
    (g : Fin m → ℝ → ℝ) (hg : ∀ i, g i ∈ C.vis k x)
    (hpd : ∀ v : Fin m → ℝ, v ≠ 0 → 0 < weilForm x (∑ i, v i • g i)) :
    m + 1 ≤ Module.finrank ℝ (C.L k).V := by p2m_exact_reverting @P2MW.S_RH_WLevel_wRung_rank_bound.solution

end

end RH.WLevel

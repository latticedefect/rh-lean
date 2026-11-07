-- GENERATED statement from intake/raw/plans_2026-11-03/attack_curves/Rankin.lean@28098772 (whole file; commit 28098772, Rankin closure and weil_rh_of_hodge (RH for curves from a Hodge hypothesis)) :: RH.AttackCurves.ihara_closure_of_trace_bound
-- (intake copy intake/raw/plans_2026-11-03/attack_curves/Rankin.lean; laid out at the pin as module Plans.Nov03.Rankin = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_AttackCurves_ihara_closure_of_trace_bound
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace RH.AttackCurves

section

/-- If the complex numbers α_i satisfy α(σ i)·α(i) = q with q > 0 and every power sum has norm at most C·q^(n/2) for n ≥ 1, then ‖α i‖ = √q for every i. -/
@[blueprint "thm:rh-attackcurves-ihara-closure-of-trace-bound"]
theorem ihara_closure_of_trace_bound {ι : Type*} [Fintype ι] (α : ι → ℂ) (σ : ι → ι) (q C : ℝ)
    (hq : 0 < q) (hσ : ∀ i, α (σ i) * α i = q)
    (h : ∀ n : ℕ, 1 ≤ n → ‖∑ i, α i ^ n‖ ≤ C * (Real.sqrt q) ^ n) :
    ∀ i, ‖α i‖ = Real.sqrt q := by p2m_exact_reverting @P2MW.S_RH_AttackCurves_ihara_closure_of_trace_bound.solution

end

end RH.AttackCurves

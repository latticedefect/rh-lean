-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Full.lean@3fa75e06 (whole file; commit 3fa75e06, the edge step of the n-spin induction) :: ClassicalRH.LeeYang.Full.uncoupled_base
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Full.lean; laid out at the pin as module Plans.Nov01.Ruelle.Full = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Full_uncoupled_base
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.Full

noncomputable section
open Complex

/-- **The uncoupled base case**: ∏(1+zᵢ) is nonvanishing for all n. -/
@[blueprint "thm:rh-ruelle-full-uncoupled-base"]
theorem uncoupled_base (n : ℕ) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ < 1) :
    Finset.univ.prod (fun i => 1 + z i) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Full_uncoupled_base.solution

end

end RH.Ruelle.Full

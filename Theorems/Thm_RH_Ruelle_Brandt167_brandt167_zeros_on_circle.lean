-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Brandt167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang on the Brandt 167 graph) :: ClassicalRH.LeeYang.Brandt167.brandt167_zeros_on_circle
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Brandt167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Brandt167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Brandt167_brandt167_zeros_on_circle
import Definitions.Def_RH_Ruelle_Brandt167
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.Brandt167

noncomputable section
open Complex

/-- For `β > 0`, every zero `z` of the one-variable Ising partition function `isingZ_diag 15 J167 β` with Brandt coupling `J167` has `‖z‖ = 1`. -/
@[blueprint "thm:rh-ruelle-brandt167-brandt167-zeros-on-circle"]
theorem brandt167_zeros_on_circle (β : ℝ) (hβ : 0 < β) :
    ∀ z : ℂ, isingZ_diag 15 J167 β z = 0 → ‖z‖ = 1 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Brandt167_brandt167_zeros_on_circle.solution

end

end RH.Ruelle.Brandt167

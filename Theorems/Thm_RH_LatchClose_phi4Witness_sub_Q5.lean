-- GENERATED statement from intake/raw/plans_2026-11-20/level_join/LatchClose.lean@48449bde7 (whole file; commit 48449bde7, plans 2026-11-20/level join: LatchClose) :: RH.LatchClose.phi4Witness_sub_Q5
-- (intake copy intake/raw/plans_2026-11-20/level_join/LatchClose.lean; laid out at the pin as module Plans.Nov20.LatchClose = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LatchClose_phi4Witness_sub_Q5
import Definitions.Def_U64_LatchClose
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis RH.BrandtLatch RH.BoundGivesHeat RH.CoinDoor
open scoped InnerProductSpace

/-- The φ⁴ witness minus its Born–Krein term is the lower-bound form. -/
@[blueprint "thm:rh-latchclose-phi4witness-sub-q5"]
theorem phi4Witness_sub_Q5 (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) :
    phi4Witness bl x g - Q5 bl x g = phi4Lower bl x g := by p2m_exact_reverting @P2MW.S_RH_LatchClose_phi4Witness_sub_Q5.solution

end

end RH.LatchClose

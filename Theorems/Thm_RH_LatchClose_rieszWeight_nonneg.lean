-- GENERATED statement from intake/raw/plans_2026-11-20/level_join/LatchClose.lean@48449bde7 (whole file; commit 48449bde7, plans 2026-11-20/level join: LatchClose) :: RH.LatchClose.rieszWeight_nonneg
-- (intake copy intake/raw/plans_2026-11-20/level_join/LatchClose.lean; laid out at the pin as module Plans.Nov20.LatchClose = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LatchClose_rieszWeight_nonneg
import Definitions.Def_U64_LatchClose
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis RH.BrandtLatch RH.BoundGivesHeat RH.CoinDoor
open scoped InnerProductSpace

/-- The Riesz weight is nonnegative at each prime `p ≤ X`. -/
@[blueprint "thm:rh-latchclose-rieszweight-nonneg"]
theorem rieszWeight_nonneg {X : ℝ} {p : ℕ} (hp : p ∈ primesUpTo X) : 0 ≤ rieszWeight X p := by p2m_exact_reverting @P2MW.S_RH_LatchClose_rieszWeight_nonneg.solution

end

end RH.LatchClose

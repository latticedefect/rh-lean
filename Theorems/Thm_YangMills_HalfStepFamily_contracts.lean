-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.HalfStepFamily.contracts
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_HalfStepFamily_contracts
import Definitions.Def_U64_LatticeClasses
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs

namespace YangMills.HalfStepFamily

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **With the bound, one averaged half-step contracts the square norm by `4q/(q + 1)²` off the constants.** -/
@[blueprint "thm:yangmills-halfstepfamily-contracts"]
theorem contracts (h : F.Ramanujan) : F.walk.Contracts F.kappa := by p2m_exact_reverting @P2MW.S_YangMills_HalfStepFamily_contracts.solution

end

end YangMills.HalfStepFamily

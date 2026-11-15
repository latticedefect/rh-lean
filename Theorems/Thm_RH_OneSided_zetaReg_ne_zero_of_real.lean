-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/OneSidedDoor.lean@253d45b5 (lines 8-247; commit 253d45b5, the abstract one-sided step for zetaReg) :: RH.OneSided.zetaReg_ne_zero_of_real
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/OneSidedDoor.lean; laid out at the pin as module Plans.Nov15.OneSidedDoor = config preamble + lines 8-247 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_zetaReg_ne_zero_of_real
import Definitions.Def_RH_DoorsMisc_OriginalMellinRH
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open RH.Collab.Mellin

/-- `zetaReg` does not vanish at real points right of `½`. -/
@[blueprint "thm:rh-onesided-zetareg-ne-zero-of-real"]
lemma zetaReg_ne_zero_of_real {t : ℝ} (ht : 1 / 2 < t) : zetaReg (t : ℂ) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_OneSided_zetaReg_ne_zero_of_real.solution

end

end RH.OneSided

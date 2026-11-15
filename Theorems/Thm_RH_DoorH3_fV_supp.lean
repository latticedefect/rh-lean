-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Fourier) :: RH.DoorH3.fV_supp
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean; laid out at the pin as module Plans.Nov12.Fourier = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_fV_supp
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Interval.Set.Defs

namespace RH.DoorH3

noncomputable section
open MeasureTheory Complex RH.ConnesVS RH.ConnesVSQuad
open scoped ComplexConjugate

@[blueprint "thm:rh-doorh3-fv-supp"]
lemma fV_supp {L : ℝ} {N : ℕ} (v : Idx N → ℝ) : ∀ x, x ∉ Set.Icc 0 L → fV L v x = 0 := by p2m_exact_reverting @P2MW.S_RH_DoorH3_fV_supp.solution

end

end RH.DoorH3

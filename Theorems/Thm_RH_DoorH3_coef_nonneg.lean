-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Fourier) :: RH.DoorH3.coef_nonneg
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean; laid out at the pin as module Plans.Nov12.Fourier = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_coef_nonneg
import Definitions.Def_U63_Fourier
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.DoorH3

noncomputable section
open MeasureTheory Complex RH.ConnesVS
open scoped ComplexConjugate

@[blueprint "thm:rh-doorh3-coef-nonneg"]
lemma coef_nonneg (L : ℝ) {N : ℕ} (v : Idx N → ℝ) (k : ℤ) : 0 ≤ coef L v k := by p2m_exact_reverting @P2MW.S_RH_DoorH3_coef_nonneg.solution

end

end RH.DoorH3

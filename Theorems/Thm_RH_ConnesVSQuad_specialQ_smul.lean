-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.specialQ_smul
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_specialQ_smul
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- `SpecialQ` is stable under multiplying the kernel by a real constant. -/
@[blueprint "thm:rh-connesvsquad-specialq-smul"]
theorem specialQ_smul (c : ℝ) {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (h : RH.ConnesVS.SpecialQ q a b) :
    RH.ConnesVS.SpecialQ (fun m n => c * q m n) (fun n => c * a n) (fun n => c * b n) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_specialQ_smul.solution

end

end RH.ConnesVSQuad

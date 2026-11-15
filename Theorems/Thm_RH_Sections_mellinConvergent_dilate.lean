-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.mellinConvergent_dilate
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_mellinConvergent_dilate
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat

/-- A dilate of a function with a convergent Mellin transform at `s` has one.
Proof path: the generators of the sections have Mellin transforms on the critical strip. -/
@[blueprint "thm:rh-sections-mellinconvergent-dilate"]
lemma mellinConvergent_dilate {f : ℝ → ℝ} {s : ℂ} (x : ℝ)
    (hf : MellinConvergent (fun u => ((f u : ℝ) : ℂ)) s) :
    MellinConvergent (fun u => ((dilate x f u : ℝ) : ℂ)) s := by p2m_exact_reverting @P2MW.S_RH_Sections_mellinConvergent_dilate.solution

end

end RH.Sections
